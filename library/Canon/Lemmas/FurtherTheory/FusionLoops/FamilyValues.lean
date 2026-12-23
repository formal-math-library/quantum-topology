import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Values of families of points

For a simplicial set `P` of parameters, a family of points of `S` has a value at every vertex of
`P`, and every point gives a constant family.

* `FurtherTheory.FusionLoops.valueAt p S`: the value at the vertex `p`.
* `FurtherTheory.FusionLoops.constantFamily P S`: the constant families.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.FusionLoops

variable {P : SSet.{u}}

/-- The value at a vertex of a family of points of `S` with parameters in `P`. -/
def valueAt (p : P _⦋0⦌) (S : SSet.{u}) : (ihom P).obj S ⟶ S :=
  lift (SSet.const p) (𝟙 _) ≫ (ihom.ev P).app S

/-- The constant families with parameters in `P`. -/
def constantFamily (P S : SSet.{u}) : S ⟶ (ihom P).obj S :=
  MonoidalClosed.curry (snd P S)

/-- The value at a vertex of the family that a map names. -/
theorem comp_valueAt {T S : SSet.{u}} (f : T ⟶ (ihom P).obj S) (p : P _⦋0⦌) :
    f ≫ valueAt p S = lift (SSet.const p) (𝟙 T) ≫ MonoidalClosed.uncurry f := by
  rw [valueAt, MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Maps send the value of a family to the value of its image. -/
theorem map_valueAt {S S' : SSet.{u}} (f : S ⟶ S') (p : P _⦋0⦌) :
    (ihom P).map f ≫ valueAt p S' = valueAt p S ≫ f := by
  rw [comp_valueAt, MonoidalClosed.uncurry_eq, valueAt, Category.assoc]
  simp

/-- A constant family has its point as every value. -/
theorem constantFamily_valueAt (p : P _⦋0⦌) (S : SSet.{u}) :
    constantFamily P S ≫ valueAt p S = 𝟙 S := by
  rw [comp_valueAt, constantFamily, MonoidalClosed.uncurry_curry, lift_snd]

end FurtherTheory.FusionLoops
