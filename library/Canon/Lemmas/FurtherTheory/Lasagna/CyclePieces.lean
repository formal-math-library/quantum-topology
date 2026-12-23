/-
The part of a fundamental cycle of a closed manifold in a union of components.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# Pieces of fundamental cycles

Let a closed oriented manifold be the union of two disjoint closed sets, and let the first one be
covered by disjoint copies of a closed oriented manifold.  Then the part of a fundamental cycle in
that set is homologous there to the sum of the fundamental cycles of the copies.

## Main result

* `Manifold.IsFundamentalCycle.exists_boundary_eq_sum_push_sub`: the statement above.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 Y] [BoundarylessManifold I Y]
  {T : Type} [TopologicalSpace T] [ChartedSpace H T] [IsManifold I 1 T] [BoundarylessManifold I T]

omit [FiniteDimensional ℝ E] in
/-- The boundary of a fundamental cycle of a manifold without boundary vanishes. -/
theorem IsFundamentalCycle.singularChainBoundary_eq_zero {o : Orientation I T} {n : ℕ}
    {z : singularChain T n} (hz : IsFundamentalCycle o z) : singularChainBoundary T n z = 0 := by
  have h := hz.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I) (M := T)] at h
  exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty _) h h

/-- The part of a fundamental cycle of a closed manifold in a set covered by copies of a closed
manifold is homologous there to the sum of the fundamental cycles of the copies. -/
theorem IsFundamentalCycle.exists_boundary_eq_sum_push_sub {oY : Orientation I Y}
    {oT : Orientation I T} {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hcov : A ∪ B = univ) {ι : Type*} [Fintype ι] {n : ℕ} {μ : singularChain T (n + 1)}
    (hμ : IsFundamentalCycle oT μ) {κ : ι → C(T, Y)}
    (hκ : ∀ i t, MDifferentiableAt I I (κ i) t ∧ oT.PreservesAt oY (κ i) t)
    (hinj : ∀ i j s t, κ i s = κ j t → i = j ∧ s = t) (hr : ⋃ i, range (κ i) = A)
    {a b : singularChain Y (n + 1)} (ha : a ∈ singularChainsIn Y A (n + 1))
    (hb : b ∈ singularChainsIn Y B (n + 1)) (hab : IsFundamentalCycle oY (a + b)) :
    ∃ e ∈ singularChainsIn Y A (n + 2),
      singularChainBoundary Y (n + 2) e = ∑ i, singularChainPush (n + 1) (κ i) μ - a := by
  classical
  have hn := hab.1
  have hmem : ∀ i, singularChainPush (n + 1) (κ i) μ ∈ singularChainsIn Y (range (κ i)) (n + 1) :=
    fun i => singularChainPush_mem_singularChainsIn (S := univ) _ (κ i)
      (fun t _ => mem_range_self t) (by simp [mem_singularChainsIn_iff])
  have hsub : ∀ i, range (κ i) ⊆ A := fun i =>
    hr ▸ subset_iUnion (fun i => range (κ i)) i
  have hℓ : ∑ i, singularChainPush (n + 1) (κ i) μ ∈ singularChainsIn Y A (n + 1) :=
    Submodule.sum_mem _ fun i _ => singularChainsIn_mono (hsub i) _ (hmem i)
  have hℓ0 : singularChainBoundary Y (n + 1) (∑ i, singularChainPush (n + 1) (κ i) μ) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [singularChainBoundary_singularChainPush, hμ.singularChainBoundary_eq_zero]
    exact map_zero _
  have ha0 : singularChainBoundary Y (n + 1) a = 0 := by
    have h := hab.singularChainBoundary_eq_zero
    rw [map_add] at h
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hAB
      (singularChainBoundary_mem_singularChainsIn (n := n + 1) ha) ?_
    rw [eq_neg_of_add_eq_zero_left h]
    exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn (n := n + 1) hb)
  have hint : ∀ y : Y, I.IsInteriorPoint y := fun y => BoundarylessManifold.isInteriorPoint
  have hloc : ∀ y ∈ (univ : Set Y),
      HomologousRel {y}ᶜ (∑ i, singularChainPush (n + 1) (κ i) μ - a) 0 := fun y _ => by
    by_cases hy : y ∈ A
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hr.symm ▸ hy)
      have h1 := ((isFundamentalCycle_iff.1 hμ).2.2 t BoundarylessManifold.isInteriorPoint).push hn
        (κ i) BoundarylessManifold.isInteriorPoint (hint _) (hκ i t).1 (hκ i t).2
        fun s hs => (hinj i i s t hs).2
      have h2 := (isFundamentalCycle_iff.1 hab).2.2 _ (hint (κ i t))
      have h3 : HomologousRel {κ i t}ᶜ (∑ j, singularChainPush (n + 1) (κ j) μ)
          (singularChainPush (n + 1) (κ i) μ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h4 : ∑ j ∈ Finset.univ.erase i, singularChainPush (n + 1) (κ j) μ ∈
            singularChainsIn Y {κ i t}ᶜ (n + 1) := Submodule.sum_mem _ fun j hj =>
          singularChainsIn_mono (by
            rintro _ ⟨s, rfl⟩ h
            exact (Finset.mem_erase.1 hj).1 (hinj j i s t h).1) _ (hmem j)
        simpa using (HomologousRel.refl {κ i t}ᶜ (singularChainPush (n + 1) (κ i) μ)).add
          (HomologousRel.of_mem h4)
      have h5 : HomologousRel {κ i t}ᶜ (a + b) a := by
        have h6 : b ∈ singularChainsIn Y {κ i t}ᶜ (n + 1) := singularChainsIn_mono (by
          rintro x hx rfl
          exact disjoint_left.1 hAB hy hx) _ hb
        simpa using (HomologousRel.refl {κ i t}ᶜ a).add (HomologousRel.of_mem h6)
      have h7 := (h3.trans (h1.homologousRel hn (hint _) h2)).trans h5
      have h8 := h7.add (HomologousRel.refl {κ i t}ᶜ (-a))
      simpa only [← sub_eq_add_neg, sub_self] using h8
    · exact HomologousRel.of_mem (singularChainsIn_mono (by
        rintro x hx rfl
        exact hy hx) _ (Submodule.sub_mem _ hℓ ha))
  obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isInteriorPoint hn isCompact_univ
    fun y _ => hint y).2 _ (by
      rw [map_sub, hℓ0, ha0, sub_zero]
      exact zero_mem _) hloc
  have hu0 : u = 0 := by
    rw [compl_univ] at hu
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty _) hu hu
  obtain ⟨e, he, f, hf, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed hA hB hAB
    (c := w) (by
      rw [hcov]
      simp [mem_singularChainsIn_iff])
  rw [hu0, sub_zero, zero_sub, map_add] at hw
  refine ⟨-e, Submodule.neg_mem _ he, ?_⟩
  have h9 : singularChainBoundary Y (n + 2) f = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hAB ?_
      (singularChainBoundary_mem_singularChainsIn (n := n + 2) hf)
    rw [eq_sub_of_add_eq' hw]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.sub_mem _ hℓ ha))
      (singularChainBoundary_mem_singularChainsIn (n := n + 2) he)
  rw [map_neg, ← neg_eq_iff_eq_neg.2 hw, h9, add_zero]

end Manifold

end
