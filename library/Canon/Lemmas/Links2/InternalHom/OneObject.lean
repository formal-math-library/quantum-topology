/-
Duals and internal Homs in the one-object category of a commutative group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.Lemmas.TensorCat.SingleObjAction
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The one-object category of a commutative group

The object of the category `SingleObj G` of a commutative group `G` is dual to itself in as many
ways as there are elements of `G`, and the category has internal Homs over itself.

* `Published2.OneObject.selfPairing g`: the duality with coevaluation `g` and evaluation `g⁻¹`.
* `Published2.OneObject.leftRigid g`: the left duals chosen by it.
* `Published2.OneObject.hasInternalHom`: the internal Homs exist.
-/

namespace Published2.OneObject

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe u

attribute [local instance] SingleObj.commMonoidalCategory

variable {G : Type u} [CommGroup G]

/-- The duality of the object with itself that has the coevaluation `g` and the evaluation `g⁻¹`. -/
abbrev selfPairing (g : G) : ExactPairing (SingleObj.star G) (SingleObj.star G) where
  coevaluation' := g
  evaluation' := g⁻¹
  coevaluation_evaluation' := by
    change g⁻¹ * 1 * g = 1 * 1
    simp
  evaluation_coevaluation' := by
    change g⁻¹ * 1 * g = 1 * 1
    simp

/-- The choice of left duals by the duality with the coevaluation `g`. -/
abbrev leftRigid (g : G) : LeftRigidCategory (SingleObj G) where
  leftDual _ :=
    { leftDual := SingleObj.star G
      exact := selfPairing g }

/-- The category has internal Homs over itself. -/
theorem hasInternalHom : HasInternalHom (SingleObj G) (SingleObj G) :=
  ⟨fun _ => (Adjunction.id.ofNatIsoLeft (Iso.refl _)).isLeftAdjoint⟩

end Published2.OneObject
