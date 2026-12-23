/-
The core circle of the solid torus.
-/
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Topology.Isotopy
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The core of the solid torus

`Canon.SolidTorus` is the closed solid torus `S¹ × D²`, with core circle `S¹ × {0}`.  The official
`SolidTorus` is the open solid torus `S¹ × ℝ²`, and its core is a framed link whose middle circle
is `S¹ × {(1/4, 0)}`.  The closed solid torus lies in the open one as the product of `S¹` with the
unit disc, and a translation of the plane carries the first core onto the second.

## Main results

* `Published3.Links.exists_isotopicB_solidTorus_core`: the two parametrised core circles differ by
  a homeomorphism of the open solid torus that is isotopic to the identity.
-/

open scoped unitInterval

noncomputable section

namespace Published3.Links

/-- The closed solid torus `S¹ × D²` as a subspace of the open solid torus `S¹ × ℝ²`. -/
def solidTorusInclusion : C(Canon.SolidTorus, SolidTorus) :=
  ⟨fun p => (p.1, (p.2 : ℂ).re, (p.2 : ℂ).im), by fun_prop⟩

/-- The translation of the open solid torus `S¹ × ℝ²` by a vector of the plane. -/
def solidTorusShift (v : ℝ × ℝ) : SolidTorus ≃ₜ SolidTorus :=
  (Homeomorph.refl Circle).prodCongr (Homeomorph.addRight v)

/-- The translations of the open solid torus are isotopic to the identity. -/
theorem isotopicB_solidTorusShift (v : ℝ × ℝ) :
    (Homeomorph.refl SolidTorus).IsotopicB (solidTorusShift v) := by
  refine ⟨⟨⟨⟨fun p : I × SolidTorus => (p.2.1, p.2.2 + (p.1 : ℝ) • v), by fun_prop⟩, fun x => ?_,
    fun x => ?_⟩, fun t => (solidTorusShift ((t : ℝ) • v)).isHomeomorph⟩⟩
  · simp
  · exact Prod.ext rfl (congrArg (x.2 + ·) (one_smul ℝ v))

/-- The core circle `S¹ × {0}` of the closed solid torus, moved by a translation of the disc
factor, is the middle circle of the official core, point by point. -/
theorem solidTorusShift_core (z : Circle) :
    solidTorusShift (1 / 4, 0) (solidTorusInclusion (Canon.SolidTorus.core z)) =
      SolidTorus.core.core () z := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (0 : ℝ) + 1 / 4 = 1 / 2 - 1 / 4
    norm_num
  · change (0 : ℝ) + 0 = (1 / 2 - 1 / 2) / 4
    norm_num

/-- The core circle of the closed solid torus and the core circle of the official framed core agree
up to isotopy: a homeomorphism of the open solid torus that is isotopic to the identity carries the
first to the second, parametrisation included. -/
theorem exists_isotopicB_solidTorus_core :
    ∃ h : SolidTorus ≃ₜ SolidTorus, (Homeomorph.refl SolidTorus).IsotopicB h ∧
      ∀ z, h (solidTorusInclusion (Canon.SolidTorus.core z)) = SolidTorus.core.core () z :=
  ⟨solidTorusShift (1 / 4, 0), isotopicB_solidTorusShift _, solidTorusShift_core⟩

end Published3.Links
