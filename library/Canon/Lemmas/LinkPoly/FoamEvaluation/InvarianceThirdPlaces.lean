/-
The places of two triangles among five crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube

/-!
# The places of two triangles among five crossings

The corners of a cube are the choices at three crossings, and the cubes of the two sides of a third
move stand at the lowest three and at the second to the fourth of five crossings.

* `GlFoam.BraidCorner.maskEquiv`: corners are the choices at three crossings.
* `GlFoam.lowerThree`, `GlFoam.upperThree`: the places of the two cubes among five crossings.
-/

namespace GlFoam

/-- Corners are the choices at three crossings. -/
noncomputable def BraidCorner.maskEquiv : BraidCorner ≃ (Fin 3 → Fin 2) :=
  Equiv.ofBijective BraidCorner.mask ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y => by revert x y; decide, rfl⟩)

/-- The places of the lower triangle among the five local crossings. -/
def lowerThree : Fin 3 ↪ Fin 5 :=
  Fin.castLEEmb (by decide)

/-- The places of the upper triangle among the five local crossings. -/
def upperThree : Fin 3 ↪ Fin 5 :=
  ⟨fun i => ![1, 2, 3] i, by decide⟩

/-- The lower places are in order. -/
theorem strictMono_lowerThree : StrictMono lowerThree :=
  fun _ _ h => h

/-- The upper places are in order. -/
theorem strictMono_upperThree : StrictMono upperThree := by
  unfold StrictMono
  decide

end GlFoam
