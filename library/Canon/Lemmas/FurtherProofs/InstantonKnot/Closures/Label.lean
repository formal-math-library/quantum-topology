/-
Knots beside a surface.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Knots beside a surface

When a 3-manifold is cut along a surface and glued again, the closed curve that labels it is changed
by a knot in a collar of the surface.

## Main definitions

* `InstantonKnot.IsLabel P e η`: knots in the product of the surface with an interval.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.InstantonKnot

/-- The map `η` is a knot in the product of the surface `S` with the interval from `1/4` to `3/4`.
It is off the lines over the points of `P` and transverse to the fibre over `1` of the map `e` to
the circle. -/
structure IsLabel {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (P : Set S) (e : S → ℂ) (η : Circle → S × ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 1) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ η
  injective : Function.Injective η
  mfderiv_ne_zero : ∀ t : ℝ,
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun s => η (Circle.exp s)) t (1 : ℝ) ≠ 0
  fst_notMem : ∀ z, (η z).1 ∉ P
  snd_mem : ∀ z, (η z).2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  deriv_ne_zero : ∀ t : ℝ, e (η (Circle.exp t)).1 = 1 →
    deriv (fun s : ℝ => (e (η (Circle.exp s)).1).im) t ≠ 0

end FurtherProofs.InstantonKnot
