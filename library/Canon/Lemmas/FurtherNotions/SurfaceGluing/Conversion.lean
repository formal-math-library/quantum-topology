/-
The two forms of surfaces that are cut along circles, once and twice.
-/
import Canon.DefectTQFT.FRS.SurfaceCut
import Canon.FurtherNotions.SurfaceGluing.CutTwice

/-!
# The two forms of surfaces that are cut along circles

The surfaces cut along circles, and those cut twice, are those of `FurtherTheory.FRSGluing`, field by
field.

## Main definitions

* `FurtherNotions.SurfaceGluing.CutAlongCircles.equivSurfaceCut`: surfaces cut along circles.
* `DefectTQFT.FRS.CapPairs.toTwiceCut`, `DefectTQFT.FRS.CapPairs.ofTwiceCut`: surfaces cut twice.
-/

open CategoryTheory DGGPR
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing (SurfaceCut TwiceCut)

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

/-- A surface cut along circles, in the other form. -/
def FurtherNotions.SurfaceGluing.CutAlongCircles.equivSurfaceCut :
    CutAlongCircles E f ε U Γ ≃ SurfaceCut E f ε U Γ where
  toFun K := { K with }
  invFun K := { K with }
  left_inv _ := rfl
  right_inv _ := rfl

open FurtherNotions.SurfaceGluing.CutAlongCircles

namespace DefectTQFT.FRS.CapPairs

/-- A surface cut twice, in the form with the circles and the spheres as parameters. -/
def toTwiceCut (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S) :
    TwiceCut E P.circle ε U U' S P.spheres :=
  { P with
    first := equivSurfaceCut P.first
    second := equivSurfaceCut P.second }

/-- A surface cut twice, in the form with the circles and the spheres as fields. -/
def ofTwiceCut (T : TwiceCut E f ε U U' S H) : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S :=
  { T with
    circle := f
    spheres := H
    first := equivSurfaceCut.symm T.first
    second := equivSurfaceCut.symm T.second }

/-- Nothing is lost. -/
theorem toTwiceCut_ofTwiceCut (T : TwiceCut E f ε U U' S H) : (ofTwiceCut T).toTwiceCut = T :=
  rfl

/-- Nothing is lost. -/
theorem ofTwiceCut_toTwiceCut (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S) :
    ofTwiceCut P.toTwiceCut = P :=
  rfl

end DefectTQFT.FRS.CapPairs

end
