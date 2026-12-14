import Target
import Mathlib

open SimpleGraph

private def graphCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 3

private def graphMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

private def graphPerfectMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  graphMatching G M ∧ ∀ v : Fin n, ∃ e ∈ M, v ∈ e

private def graphExactlyHamiltonianCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ p.toSubgraph.spanningCoe = G

private theorem exactCycle_iff_connected_twoRegular {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphExactlyHamiltonianCycle G ↔
      G.Connected ∧ ∀ v : Fin n, (G.neighborSet v).ncard = 2 := by
  classical
  constructor
  · rintro ⟨v,p,hp,hgraph⟩
    refine ⟨hp.connected,fun w => ?_⟩
    rw [← hgraph]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)
  · rintro ⟨connected,degree⟩
    let v : Fin n := Classical.choice connected.nonempty
    let c := G.connectedComponentMk v
    have hv : v ∈ c.supp := by simp [c]
    have cyc : G.IsCycles := fun {_} _ => degree _
    have hn : (G.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide)
    obtain ⟨p,hp,hverts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
    have allVerts (w : Fin n) : w ∈ p.toSubgraph.verts := by
      rw [hverts,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
      exact connected _ _
    refine ⟨v,p,(SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support).mpr
      ⟨hp,fun w => p.mem_verts_toSubgraph.mp (allVerts w)⟩,?_⟩
    ext a b
    change p.toSubgraph.Adj a b ↔ G.Adj a b
    exact hp.adj_toSubgraph_iff_of_isCycles cyc (allVerts a) b

private def removedNeighborSet {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n)))
    (v : Fin n) : Set (Fin n) := {w | G.Adj v w ∧ s(v,w) ∈ M}

private theorem neighbor_split {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n)))
    (v : Fin n) :
    ((G.deleteEdges (↑M : Set (Sym2 (Fin n)))).neighborSet v).ncard
      + (removedNeighborSet G M v).ncard = (G.neighborSet v).ncard := by
  classical
  let H := G.deleteEdges (↑M : Set (Sym2 (Fin n)))
  have hdisj : Disjoint (H.neighborSet v) (removedNeighborSet G M v) := by
    rw [Set.disjoint_left]
    intro w hkeep hremoved
    exact ((SimpleGraph.deleteEdges_adj.mp hkeep).2 hremoved.2)
  have hcover : H.neighborSet v ∪ removedNeighborSet G M v = G.neighborSet v := by
    ext w
    simp only [Set.mem_union,mem_neighborSet,H,deleteEdges_adj,removedNeighborSet,Set.mem_ofPred_eq]
    by_cases hm : s(v,w) ∈ M <;> simp [hm]
  rw [←Set.ncard_union_eq hdisj,hcover]

private theorem exactOne_removedNeighbor_iff_perfect {n : ℕ}
    (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n)))
    (hsub : (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet) :
    (∀ v : Fin n, (removedNeighborSet G M v).ncard = 1) ↔ graphPerfectMatching G M := by
  classical
  have represent (v : Fin n) (e : Sym2 (Fin n)) (hv : v ∈ e) : ∃ w, e = s(v,w) := by
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨b,rfl⟩
      · exact ⟨a,Sym2.eq_swap⟩
  constructor
  · intro h
    refine ⟨⟨hsub,?_⟩,?_⟩
    · intro e he f hf v hve hvf
      obtain ⟨w,rfl⟩ := represent v e hve
      obtain ⟨x,rfl⟩ := represent v f hvf
      obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp (h v)
      have hw : w ∈ removedNeighborSet G M v := ⟨(SimpleGraph.mem_edgeSet (G := G)).mp (hsub he),he⟩
      have hx : x ∈ removedNeighborSet G M v := ⟨(SimpleGraph.mem_edgeSet (G := G)).mp (hsub hf),hf⟩
      rw [hz,Set.mem_singleton_iff] at hw hx
      subst w
      subst x
      rfl
    · intro v
      obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp (h v)
      have hmem : w ∈ removedNeighborSet G M v := by simp [hw]
      exact ⟨s(v,w),hmem.2,by simp⟩
  · intro ⟨matching,covered⟩ v
    obtain ⟨e,he,hve⟩ := covered v
    obtain ⟨w,rfl⟩ := represent v e hve
    apply Set.ncard_eq_one.mpr
    refine ⟨w,?_⟩
    ext x
    change (G.Adj v x ∧ s(v,x) ∈ M) ↔ x = w
    constructor
    · intro hx
      have heq : s(v,x) = s(v,w) := matching.2 _ hx.2 _ he v (by simp) (by simp)
      rcases Sym2.eq_iff.mp heq with hsame | hswap
      · exact hsame.2
      · exact hswap.2.trans hswap.1
    · rintro rfl
      exact ⟨(SimpleGraph.mem_edgeSet (G := G)).mp (hsub he),he⟩

private theorem cubic_hamiltonian_complement {n : ℕ}
    (G : SimpleGraph (Fin n)) (hcubic : graphCubic G)
    (M : Finset (Sym2 (Fin n))) (hsub : (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet) :
    graphExactlyHamiltonianCycle (G.deleteEdges (↑M : Set (Sym2 (Fin n)))) ↔
      graphPerfectMatching G M ∧ (G.deleteEdges (↑M : Set (Sym2 (Fin n)))).Connected := by
  rw [exactCycle_iff_connected_twoRegular,← exactOne_removedNeighbor_iff_perfect G M hsub,and_comm]
  apply and_congr_left'
  constructor <;> intro h v <;> have hsplit := neighbor_split G M v <;>
    have hval := hcubic v <;> have hv := h v <;> omega

private theorem spanningCycle_iff_exact {n : ℕ} (G : SimpleGraph (Fin n)) :
    spanningCycle G ↔ graphExactlyHamiltonianCycle G := by
  classical
  unfold spanningCycle graphExactlyHamiltonianCycle
  constructor
  · rintro ⟨v,p,hp,hedges⟩
    refine ⟨v,p,hp,?_⟩
    apply SimpleGraph.edgeSet_injective
    rw [Subgraph.edgeSet_spanningCoe]
    exact Set.Subset.antisymm p.toSubgraph.edgeSet_subset (fun _ he =>
      p.mem_edges_toSubgraph.mpr (hedges _ he))
  · rintro ⟨v,p,hp,heq⟩
    exact ⟨v,p,hp,fun e he => p.mem_edges_toSubgraph.mp
      (by rwa [← Subgraph.edgeSet_spanningCoe,heq])⟩

private theorem perfectEdgeMatching_iff_finset {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) (hsub : (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet) :
    perfectEdgeMatching (M : Set (Sym2 (Fin n))) ↔ graphPerfectMatching G M := by
  constructor
  · intro h
    refine ⟨⟨hsub,?_⟩,?_⟩
    · intro e he f hf v hev hfv
      obtain ⟨u,_,huniq⟩ := h v
      exact (huniq _ ⟨he,hev⟩).trans (huniq _ ⟨hf,hfv⟩).symm
    · intro v
      obtain ⟨u,hu,_⟩ := h v
      exact ⟨u,hu.1,hu.2⟩
  · rintro ⟨hmatch,hcover⟩ v
    obtain ⟨e,he,hev⟩ := hcover v
    exact ⟨e,⟨he,hev⟩,fun f hf => hmatch.2 f hf.1 e he v hf.2 hev⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G _ hc M hsub
  let m := M.toFinset
  have hm : (↑m : Set (Sym2 (Fin n))) = M := Set.coe_toFinset _
  have hm_sub : (↑m : Set (Sym2 (Fin n))) ⊆ G.edgeSet := hm.symm ▸ hsub
  rw [← hm, spanningCycle_iff_exact, perfectEdgeMatching_iff_finset G m hm_sub]
  exact cubic_hamiltonian_complement G hc m hm_sub
