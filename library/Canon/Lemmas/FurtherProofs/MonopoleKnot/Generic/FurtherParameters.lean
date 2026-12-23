/-
Seiberg-Witten equations which are regular for generic values of further parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Transverse

/-!
# Generic values of further parameters

Let Seiberg-Witten equations and conditions depend on some parameters and on further ones.  For
generic values of the further parameters the monopoles at which the problem is regular if all
parameters vary are regular if only the others vary, as far as the dimension is at most one.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_isGδ_surjective`
-/

open scoped Manifold ContDiff
open Function Module

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ X Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {κ : Type*} [Finite κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {P : S.Family (Λ × X)}
  {C : Λ × X → (M → PairSpace) → Φ}

/-- **Generic values of further parameters** `x`: the problem for the fixed value `x` is regular at
solutions at which it is regular if `x` varies, too. -/
theorem HasRegularEnds.exists_isGδ_surjective (hE : finrank ℝ E = 4) (hP : P.HasRegularEnds W C) :
    ∃ G : Set X, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∀ z : Λ × (M → PairSpace),
      (P.problem C).IsSolution ((z.1, x), z.2) → (∃ a, z.2 ∈ withLimits W.toEnd a) →
        (∃ L, (P.problem C).IsLinearization ((z.1, x), z.2) L ∧ Surjective L) →
          ∀ L, ((P.problem C).comp fun l => (l, x)).IsLinearization z L → L.IsFredholm →
            L.toLinearMap.index ≤ 1 → Surjective L := by
  have := FiniteDimensional.complete ℝ X
  obtain ⟨G, hG, hGd, h⟩ := hP.exists_isGδ_of_index_le (k := 1) hE (isOfClass_two hP.isCondition)
    (q := .snd ℝ Λ X) .snd
  refine ⟨G, hG, hGd, fun x hx z hz hza ⟨L', hL', hs⟩ L hL hF hi y => ?_⟩
  have h1 := hL'.comp (Λ' := Λ) (f := fun l => (l, x)) (l' := z.1) (π := .inl ℝ Λ X)
    fun m => Prod.ext rfl (add_zero x).symm
  obtain rfl : L = L' ∘L (ContinuousLinearMap.inl ℝ Λ X).prodMap (.id ℝ S.pairs.jets) := hL.eq h1
  have h2 : finrank ℝ (ContinuousLinearMap.snd ℝ Λ X).ker = finrank ℝ Λ := by
    rw [← LinearMap.finrank_range_of_inj (LinearMap.inl_injective (R := ℝ) (M := Λ) (M₂ := X)),
      LinearMap.range_inl]
    rfl
  have h3 := (PropertyP.isFredholm_of_comp_inr (isFredholm_comp_inr hF)).2
  obtain ⟨⟨l, r⟩, hr, J, hJ⟩ := h ((z.1, x), z.2) hx hz hza L' hL' hs (h2 ▸ h3.symm.trans_le hi) y
  obtain rfl : r = 0 := hr
  exact ⟨(l, J), hJ⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
