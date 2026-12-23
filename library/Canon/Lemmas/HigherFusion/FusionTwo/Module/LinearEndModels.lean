import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.Bicategory.LinearisationLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChaoticEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearisedEndo
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod

/-!
# Linear module endofunctors that do not commute

Over the field with two elements the translations of the linearised permutations of three letters
are linear module endofunctors with nonzero 2-cells, which commute only as the permutations do. In
the chaotic bicategory of the skew sum, whose hom spaces are zero, every function on 1-cells is a
linear module endofunctor, and components of transformations show the order of their factors.

## Main definitions

* `HigherFusion.LinearEndModels.shift σ`: right translation by the permutation `σ`.
* `HigherFusion.LinearEndModels.skewEnd φ x`, `HigherFusion.LinearEndModels.skewHom y`: the
  endofunctor with `φ` on 1-cells, and the transformation with component `y`.
-/

namespace HigherFusion.LinearEndModels

open CategoryTheory Bicategory LinearisedEndo ChaoticEndo

/-- Two is prime. -/
theorem fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The only unit of the field with two elements is `1`. -/
theorem subsingleton_units_two : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩

attribute [local instance] fact_prime_two subsingleton_units_two

/-- The permutations of three letters. -/
abbrev S₃ := Equiv.Perm (Fin 3)

/-- The regular module of the linearised permutations of three letters. -/
abbrev permModule := ModuleTwoCategory.regular
  (Linearisation.monoidalBicategory (ZMod 2) (Discrete S₃))

/-- Right translation by a permutation. -/
def shift (σ : S₃) : LinearModuleEnd (ZMod 2) permModule :=
  ⟨translate (ZMod 2) ⟨σ⟩, isLinear_translate (ZMod 2) _⟩

/-- The spaces of 2-cells of the skew sum are points. -/
@[reducible] def skewPreadditive (a b : Skew) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)

attribute [local instance] skewPreadditive

/-- The spaces of 2-cells of the skew sum are zero. -/
@[reducible] def skewLinear (a b : Skew) : Linear ℚ (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module ℚ PUnit)

attribute [local instance] skewLinear

/-- The endofunctor of the skew sum with `φ` on 1-cells and `χ = x`. -/
def skewEnd (φ : ℕ → ℕ) (x : ℕ) : LinearModuleEnd ℚ ChaoticEndo.module :=
  ⟨endo φ x, ⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩⟩

/-- The transformation with component `y`. -/
def skewHom {φ φ' : ℕ → ℕ} {x x' : ℕ} (y : ℕ) : skewEnd φ x ⟶ skewEnd φ' x' :=
  InducedBicategory.mkHom (ChaoticEndo.trans y)

end HigherFusion.LinearEndModels
