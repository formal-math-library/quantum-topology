/-
The 3-torus as a 2-cell between surfaces without points.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoClosed

/-!
# The 3-torus between surfaces without points

The smallest class of bordisms with corners which is not the class of a cylinder: a closed
3-manifold, from the surface without points to itself.

## Main definitions

* `FurtherTheory.noSurface`: the cylinder over the empty manifold.
* `FurtherTheory.torusClass`: the class of the 3-torus.

## Main results

* `FurtherTheory.torusClass_ne`: the 3-torus is not the cylinder over `noSurface`.
* `FurtherTheory.isGluing_noSurface`: the surface without points, glued to itself, is itself.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold

noncomputable section

namespace FurtherTheory

/-- The surface without points, a bordism from the empty manifold to itself. -/
abbrev noSurface : BordismB (empty 1) (empty 1) :=
  cylinder (empty 1)

instance : IsEmpty noSurface.carrier :=
  isEmpty_cylinder_carrier _

instance : IsEmpty (TwoBordism.cylinder noSurface).carrier :=
  inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × noSurface.carrier))

/-- The class of the 3-torus, as a bordism from the surface without points to itself. -/
def torusClass : TwoBordism.Class noSurface noSurface :=
  .mk (.ofClosed _ _ SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation)

/-- The 3-torus has points, and the cylinder over the surface without points has none. -/
theorem torusClass_ne : torusClass ≠ .id _ := fun h =>
  let ⟨e, _⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h
  isEmptyElim (e (Classical.arbitrary SolidTorus.ThreeTorus))

/-- The surface without points is glued from itself and itself. -/
theorem isGluing_noSurface :
    IsGluing noSurface noSurface noSurface (fun p => p) fun p => p :=
  IsGluing.mk continuous_id continuous_id Function.injective_id Function.injective_id
    (Set.eq_univ_of_forall fun p => isEmptyElim p) (fun p => isEmptyElim p)
    (fun p => isEmptyElim p) (fun p => isEmptyElim p) (fun p => isEmptyElim p)
    (fun p => isEmptyElim p) (fun y => isEmptyElim y) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩

end FurtherTheory
