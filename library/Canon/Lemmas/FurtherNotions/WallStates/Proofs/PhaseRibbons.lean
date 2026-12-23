/-
The states of a sphere with two walls and the phases between them.
-/
import Canon.Lemmas.DefectTQFT.Walls.PhaseRibbons
import Canon.Lemmas.FurtherNotions.WallStates.Proofs.SphereStates

/-!
# The phases change no state of a sphere with two walls

The state space of a sphere with defects is the image of the cylinder over it, in which the walls
and the phases are drawn as ribbons.  The ribbons of the phases contract.

See more: Koppen, Mulevičius, Runkel and Schweigert, *Domain walls between 3d phases of
Reshetikhin–Turaev TQFTs*, Section 2.

## Main results

* `FurtherNotions.WallStates.coe_sphereStates_eq_range_withPhases`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe v u

namespace FurtherNotions.WallStates

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) [PivotalCategoryB C] {A B : C} [FrobeniusObj A]
  [FrobeniusObj B] {F G : WallLabel A B}

/-- **The states of a sphere with two walls and two phases.**  They are the values of the morphisms
from the line `X` to the line `Y` with the walls `F` and `G` and the phases `A` and `B` drawn around
them as ribbons, if `Y` is a bimodule over `(A, B)`. -/
theorem coe_sphereStates_eq_range_withPhases (hA : IsDeltaSeparableSymmetric A)
    (hB : IsDeltaSeparableSymmetric B) {X Y : Bimod F.mon G.mon}
    (hY : WallLabel.isBimoduleOver F G Y) :
    (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X)) =
      Set.range fun f => (WallLabel.withPhases X Y f).eval θ := by
  rw [coe_sphereStates, ← WallLabel.range_eval_withWalls θ]
  exact congrArg Set.range (funext fun f =>
    (WallLabel.eval_withPhases hA.comul_mul hB.comul_mul hY θ f).symm)

end FurtherNotions.WallStates
