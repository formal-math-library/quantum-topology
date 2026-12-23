/-
Fundamental cycles cut along a Heegaard surface, and cycles bounding in discs.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue
import Canon.Lemmas.FloerAnalysis.BDC.SplittingGlue
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Fundamental cycles cut along a Heegaard surface

A closed oriented three-manifold with a Heegaard splitting has a fundamental cycle that is the sum
of a chain in one piece and a chain in the other.

## Main results

* `HeegaardFloer.exists_isFundamentalCycle_split`: such a cycle.
* `HeegaardFloer.exists_boundary_eq_of_discs`: a cycle in disjoint contractible sets bounds in them.
-/

open AlgebraicTopology Set Topology SingularSimplex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HeegaardFloer

/-- A chain small for two sets is a sum of chains in them. -/
theorem exists_add_of_isSmallFor {X : Type} [TopologicalSpace X] {W B : Set X} {n : ℕ}
    {c : singularChain X n} (hc : IsSmallFor W B c) :
    ∃ a ∈ singularChainsIn X W n, ∃ b ∈ singularChainsIn X B n, c = a + b := by
  classical
  refine ⟨c.filter fun τ => ∀ t, toMap τ t ∈ W, (mem_singularChainsIn_iff _).2 fun τ hτ => ?_,
    c.filter fun τ => ¬∀ t, toMap τ t ∈ W, (mem_singularChainsIn_iff _).2 fun τ hτ => ?_,
    (Finsupp.filter_add_filter_not _ _).symm⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact hτ.2
  · rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact (hc τ hτ.1).resolve_left hτ.2

/-- **A fundamental cycle cut along the Heegaard surface.** -/
theorem exists_isFundamentalCycle_split {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    ∃ m₁ m₂ : singularChain M 3, m₁ ∈ singularChainsIn M H₁ 3 ∧ m₂ ∈ singularChainsIn M H₂ 3 ∧
      Manifold.IsFundamentalCycle o (m₁ + m₂) := by
  obtain ⟨U, D, hU, hHU, hD0, hD1, -, hD2⟩ := FloerAnalysis.BDC.exists_deformation_fst h
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o finrank_euclideanSpace_fin
  have hμ0 : singularChainBoundary M 3 μ = 0 := hμ.boundary_eq_zero
  obtain ⟨μ', hμ'0, hs, w, hw⟩ := exists_isSmallFor (W := U) (A := H₁ᶜ) hU
    h.isClosed_fst.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ H₁)).imp (fun hx => hHU hx) id) hμ0
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_isSmallFor hs
  have hcov : H₁ᶜ ⊆ H₂ := fun x hx => (h.union_eq_univ.symm.subset (mem_univ x)).resolve_left hx
  let j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨u, rfl⟩ : ∃ u : singularChain U 3, singularChainPush 3 j u = a := ha
  have hj : homotopySlice D 0 = j := ContinuousMap.ext hD0
  have hD := singularChainBoundary_prismOperator_succ D 2 u
  rw [hj] at hD
  -- the boundary of the first part lies in the second piece
  have hu : singularChainBoundary U 3 u ∈ singularChainsIn U {x | (x : M) ∈ H₂} 2 := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := j) Subtype.val_injective
      (singularChainsIn_mono (S := H₂ ∩ U) ?_ 2 ?_)
    · rintro x ⟨hx, hxU⟩
      exact ⟨⟨x, hxU⟩, hx, rfl⟩
    · have h1 := singularChainBoundary_singularChainPush 3 j u
      rw [map_add, add_eq_zero_iff_eq_neg, h1] at hμ'0
      refine mem_singularChainsIn_inter (hμ'0 ▸ neg_mem ?_)
        (singularChainPush_mem_singularChainsIn_of_forall 2 j (fun x => x.2) _)
      exact singularChainBoundary_mem_singularChainsIn (n := 3) (singularChainsIn_mono hcov 3 hb)
  refine ⟨singularChainPush 3 (homotopySlice D 1) u,
    b - prismOperator D 2 (singularChainBoundary U 3 u),
    singularChainPush_mem_singularChainsIn_of_forall 3 _ hD1 u,
    sub_mem (singularChainsIn_mono hcov 3 hb)
      (prismOperator_mem_singularChainsIn D 2 (fun x hx t => hD2 t x hx) hu), ?_⟩
  have h1 := hμ.add_singularChainBoundary (prismOperator D 3 u - w) rfl
  convert h1 using 1
  rw [map_sub, hw, hD]
  abel

/-- **Cycles in discs.**  A cycle carried by finitely many disjoint closed contractible sets bounds
in them. -/
theorem exists_boundary_eq_of_discs {X : Type} [TopologicalSpace X] {ι : Type*} {D : ι → Set X}
    (hcl : ∀ i, IsClosed (D i)) (hc : ∀ i, ContractibleSpace (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι) {k : ℕ} :
    ∀ {z : singularChain X (k + 1)}, z ∈ singularChainsIn X (⋃ i ∈ s, D i) (k + 1) →
      singularChainBoundary X (k + 1) z = 0 →
      ∃ w ∈ singularChainsIn X (⋃ i ∈ s, D i) (k + 2), singularChainBoundary X (k + 2) w = z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z hz _
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz hz).symm
  | insert i s hi ih =>
    intro z hz hz0
    rw [Finset.set_biUnion_insert] at hz ⊢
    have hs : IsClosed (⋃ j ∈ s, D j) := s.finite_toSet.isClosed_biUnion fun j _ => hcl j
    have hdis : Disjoint (D i) (⋃ j ∈ s, D j) := disjoint_iUnion₂_right.2 fun j hj =>
      hd fun h => hi (h ▸ hj)
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed (hcl i) hs
      hdis hz
    rw [map_add] at hz0
    have ha0 : singularChainBoundary X (k + 1) a = 0 := by
      refine eq_zero_of_mem_singularChainsIn_of_disjoint hdis
        (singularChainBoundary_mem_singularChainsIn ha) ?_
      rw [eq_neg_of_add_eq_zero_left hz0]
      exact neg_mem (singularChainBoundary_mem_singularChainsIn hb)
    rw [ha0, zero_add] at hz0
    have := hc i
    obtain ⟨u, hu, hua⟩ := exists_boundary_eq_of_contractibleSpace ha ha0
    obtain ⟨v, hv, hvb⟩ := ih hb hz0
    exact ⟨u + v, add_mem (singularChainsIn_mono subset_union_left _ hu)
      (singularChainsIn_mono subset_union_right _ hv), by rw [map_add, hua, hvb]⟩

end HeegaardFloer
