/-
Inverses of smooth functions with values in the invertible elements of a complete algebra.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Inverses of smooth functions with invertible values

For elements of a monoid with zero `Ring.inverse` reverses products of invertible elements and is
an involution on them.  In a complete normed algebra the pointwise inverse of a smooth function
with invertible values is smooth.
-/

open scoped Manifold ContDiff

namespace Published2

/-- The inverse of a product of two invertible elements is the product of the inverses in the
opposite order. -/
theorem ringInverse_mul_of_isUnit {R : Type*} [MonoidWithZero R] {a b : R} (ha : IsUnit a)
    (hb : IsUnit b) : Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul]

/-- The inverse of the inverse of an invertible element is the element. -/
theorem ringInverse_ringInverse_of_isUnit {R : Type*} [MonoidWithZero R] {a : R} (ha : IsUnit a) :
    Ring.inverse (Ring.inverse a) = a := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The pointwise inverse of a smooth function with invertible values is smooth. -/
theorem contMDiff_ringInverse {g : M → 𝔸} (hg : ContMDiff I 𝓘(ℝ, 𝔸) ∞ g)
    (hu : ∀ x, IsUnit (g x)) : ContMDiff I 𝓘(ℝ, 𝔸) ∞ fun x => Ring.inverse (g x) := fun x => by
  obtain ⟨u, hu⟩ := hu x
  have h : ContDiffAt ℝ ∞ Ring.inverse (g x) := hu ▸ contDiffAt_ringInverse ℝ u
  exact h.comp_contMDiffAt (hg x)

end Published2
