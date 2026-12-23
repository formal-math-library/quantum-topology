/-
The values of the twist of an extension with a lift.
-/
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The twisted extension on homogeneous objects

* `FurtherTheory.CrossedTwist.associator_cocycleTwist`, `tensor_cocycleTwist`,
  `composition_cocycleTwist`, `braiding_cocycleTwist`: the associativity constraint is multiplied
  by the cocycle, the structures of the translations by their scalars, and the braiding is kept.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (E : LiftedExtension L) {ω : G → G → G → kˣ} (hω : IsNormalizedMulCocycle₃ ω)
  {g h l : G} {X Y Z : E.extension.total.carrier}

/-- The associativity constraint of the twist is multiplied by the cocycle. -/
theorem associator_cocycleTwist (hX : E.extension.total.crossed.grading.component g X)
    (hY : E.extension.total.crossed.grading.component h Y)
    (hZ : E.extension.total.crossed.grading.component l Z) :
    @Eq ((X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
      (MonoidalCategoryStruct.associator (C := (E.cocycleTwist ω hω).extension.total.carrier)
        X Y Z).hom
      (show (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) from (ω g h l : k) • (α_ X Y Z).hom) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  exact Grading.twistAssociator_hom_of_mem E.extension.total.crossed.grading ω hX hY hZ

/-- The twist keeps the crossed braiding. -/
theorem braiding_cocycleTwist (hX : E.extension.total.crossed.grading.component g X) :
    ((E.cocycleTwist ω hω).extension.total.crossed.braiding g X hX Y).hom =
      (E.extension.total.crossed.braiding g X hX Y).hom :=
  rfl

/-- The tensor structures of the translations of the twist are multiplied by their scalar. -/
theorem tensor_cocycleTwist (a : G) (hY : E.extension.total.crossed.grading.component h Y)
    (hZ : E.extension.total.crossed.grading.component l Z) :
    μ ((E.cocycleTwist ω hω).extension.total.crossed.action.F a) Y Z =
      (BraidedGCrossed.translationTensorScalar ω a h l : k) •
        μ (E.extension.total.crossed.action.F a) Y Z := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  exact tensorIso_of_mem E.extension.total.crossed a hY hZ

/-- The compositions of the translations of the twist are multiplied by the inverse scalar. -/
theorem composition_cocycleTwist (a b : G)
    (hZ : E.extension.total.crossed.grading.component l Z) :
    ((E.cocycleTwist ω hω).extension.total.crossed.action.γ a b).hom.app Z =
      (((BraidedGCrossed.translationCompScalar ω a b l)⁻¹ : kˣ) : k) •
        (E.extension.total.crossed.action.γ a b).hom.app Z := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  exact compositionIso_hom_of_mem E.extension.total.crossed a b hZ

end FurtherTheory.CrossedTwist

end
