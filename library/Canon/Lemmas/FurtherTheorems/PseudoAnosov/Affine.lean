/-
Maps between flat covers which are linear in natural coordinates.
-/
import Canon.Lemmas.Surface.FlatCover.Basic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Maps which are linear in natural coordinates

* `FurtherTheorems.PseudoAnosov.IsAffineAt`: near a point a map multiplies the real and the imaginary
  part of the natural coordinates by constants, up to signs.

This file contains a helper definition only.
-/

open Complex Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- Near the point `x` the map `h` multiplies the real part of the natural coordinates by `a` and
the imaginary part by `b`, up to signs, from the structure `D'` to the structure `D`. -/
def IsAffineAt (D D' : FlatCover G X) (a b : ℝ) (h : X → X) (x : X) : Prop :=
  ∃ r > 0, ∃ (f F : ℂ → X) (σ : ℤˣ), IsNatural D'.charts f (Ioo (-r) r ×ℂ Ioo (-r) r) ∧ f 0 = x ∧
    IsNatural D.charts F (Ioo (-(a * r)) (a * r) ×ℂ Ioo (-(b * r)) (b * r)) ∧
    ∀ s ∈ Ioo (-r) r, ∀ t ∈ Ioo (-r) r,
      h (f (s + t * I)) = F ((a * s : ℝ) + ((σ : ℤ) * (b * t) : ℝ) * I)

end FurtherTheorems.PseudoAnosov
