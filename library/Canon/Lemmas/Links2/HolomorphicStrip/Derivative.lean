/-
Derivatives within the closed strip.
-/
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Derivatives within the closed strip

On the strip `[0, 1] × ℝ` the derivative within the strip of a map that is differentiable in the
plane is its derivative.
-/

open Set

open scoped Manifold

namespace Published2.HolomorphicStrip

/-- On the closed strip derivatives within the strip are unique. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- At a point of the closed strip the derivative within the strip of a differentiable map is its
derivative. -/
theorem mfderivWithin_strip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {p : ℝ × ℝ} {f' : ℝ × ℝ →L[ℝ] F} (h : HasFDerivAt f f' p)
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) f (Icc (0 : ℝ) 1 ×ˢ univ) p = f' := by
  rw [mfderivWithin_eq_fderivWithin]
  exact h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p hp)

end Published2.HolomorphicStrip
