import Canon.Geometry.Manifold.RegularValueOn
import Canon.Lemmas.HomotopyGroup.BoxLoopRegular
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Regular pairs and regular values

For a self-map `q` of `ℝ^k` and a subset `A` of `ℝ^k`, the pair `(A, q)` is regular in the sense of
`BoxLoop.IsRegular` exactly when the origin is a regular value of `q` throughout `A`.

## Main results

* `Published3.Links.boxLoop_isRegular_iff`
* `Published3.Links.isRegularValueOn_iff_boxLoop_isRegular`
-/

open scoped Manifold

namespace Published3.Links

variable {k : ℕ} {A : Set (Fin k → ℝ)} {q : (Fin k → ℝ) → Fin k → ℝ}

/-- The pair `(A, q)` is regular if and only if `0` is a regular value of `q` throughout `A`. -/
theorem boxLoop_isRegular_iff :
    BoxLoop.IsRegular A q ↔
      Manifold.IsRegularValueOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) q 0 A := by
  refine forall₂_congr fun z _ => imp_congr_right fun _ => ?_
  have key : ∀ D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ), D.det ≠ 0 ↔ Function.Surjective D := fun D => by
    rw [ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_range_eq_top, LinearMap.range_eq_top]
    rfl
  rw [mdifferentiableAt_iff_differentiableAt, mfderiv_eq_fderiv]
  constructor
  · rintro ⟨D, hD, hdet⟩
    exact ⟨hD.differentiableAt, by rw [hD.fderiv]; exact (key D).1 hdet⟩
  · rintro ⟨hd, hs⟩
    exact ⟨_, hd.hasFDerivAt, (key _).2 hs⟩

/-- A point `y` is a regular value of `q` throughout `A` if and only if the pair `(A, q - y)` is
regular. -/
theorem isRegularValueOn_iff_boxLoop_isRegular (y : Fin k → ℝ) :
    Manifold.IsRegularValueOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) q y A ↔
      BoxLoop.IsRegular A fun z => q z - y := by
  rw [boxLoop_isRegular_iff]
  refine forall₂_congr fun z _ => ?_
  have h : DifferentiableAt ℝ q z ↔ DifferentiableAt ℝ (fun z => q z - y) z :=
    ⟨fun h => h.sub_const y, fun h => by simpa using h.add_const y⟩
  rw [sub_eq_zero, mdifferentiableAt_iff_differentiableAt, mdifferentiableAt_iff_differentiableAt,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_sub_const, h]
  exact Iff.rfl

end Published3.Links
