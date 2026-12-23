/-
A strict model of a modular category.
-/
import Canon.Lemmas.Checks.StrictMonoidal
import Canon.Lemmas.DefectTQFT.RT.SpareModel
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedRibbons

/-!
# Strict models of modular categories

A modular category is equivalent to a small one whose associators and unitors are equalities of
objects and in which only the unit is a factor of the unit.  Its objects are words, and the dual of
a word is the empty word or a single letter.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_strict_modular_model`: the strict model.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The associators and unitors of a strict monoidal category are equalities of objects. -/
theorem isStrict_of_isStrictMonoidal (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [IsStrictMonoidal V] : KirbyPlug.IsStrict V where
  exists_associator_eq X Y Z :=
    ⟨IsStrictMonoidal.tensor_assoc X Y Z, Iso.ext (IsStrictMonoidal.associator_eq X Y Z)⟩
  exists_leftUnitor_eq X :=
    ⟨IsStrictMonoidal.unit_tensor X, Iso.ext (IsStrictMonoidal.unitor_unit_tensor_eq X)⟩
  exists_rightUnitor_eq X :=
    ⟨IsStrictMonoidal.tensor_unit X, Iso.ext (IsStrictMonoidal.unitor_tensor_unit_eq X)⟩

/-- The duals in a strict monoidal category can be chosen so that the unit is prime. -/
theorem exists_rigid_hasPrimeUnit {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [KirbyPlug.IsStrict V] (hprime : ∀ X Y : V, X ⊗ Y = 𝟙_ V → X = 𝟙_ V ∧ Y = 𝟙_ V)
    (hdual : ∀ X : V, ∃ Y : V, Y ≠ 𝟙_ V ∧ Nonempty (ExactPairing X Y))
    (hleft : Nonempty (LeftRigidCategory V)) :
    ∃ _ : RigidCategory V, KirbyValue.HasPrimeUnit V := by
  have h (X : V) : ∃ d : HasRightDual X, (d.rightDual = 𝟙_ V ↔ X = 𝟙_ V) ∧ (X = 𝟙_ V →
      Arrow.mk (η_ X Xᘁ) = Arrow.mk (𝟙 (𝟙_ V)) ∧ Arrow.mk (ε_ X Xᘁ) = Arrow.mk (𝟙 (𝟙_ V))) := by
    by_cases hX : X = 𝟙_ V
    · subst hX
      obtain ⟨h, e⟩ := KirbyPlug.IsStrict.exists_rightUnitor_eq (𝟙_ V)
      exact ⟨⟨𝟙_ V⟩, iff_of_true rfl rfl, fun _ =>
        ⟨(Arrow.mk_eq_mk_iff (ρ_ (𝟙_ V)).inv _).2 ⟨rfl, h, by simp [e]⟩,
          (Arrow.mk_eq_mk_iff (ρ_ (𝟙_ V)).hom _).2 ⟨h, rfl, by simp [e]⟩⟩⟩
    · obtain ⟨Y, hY, ⟨e⟩⟩ := hdual X
      exact ⟨⟨Y⟩, iff_of_false hY hX, fun h => absurd h hX⟩
  choose d hd harr using h
  obtain ⟨l⟩ := hleft
  let r : RigidCategory V := { l with rightDual := d }
  exact ⟨r, {
    eq_unit_of_tensor_eq := hprime _ _
    dual_eq_unit_iff := hd _
    arrow_coevaluation := fun h => (harr _ h).1
    arrow_evaluation := fun h => (harr _ h).2 }⟩

/-- **A modular category has a small strict model** in which only the unit is a factor of the unit,
and every object has a copy there other than the unit. -/
theorem exists_strict_modular_model {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) :
    ∃ (V : Type (v + 1)) (_ : Category.{v} V) (_ : Preadditive V) (_ : Linear k V)
      (_ : MonoidalCategory V) (_ : MonoidalPreadditive V) (_ : MonoidalLinear k V)
      (_ : BraidedCategory V) (_ : RigidCategory V) (θV : 𝟭 V ≅ 𝟭 V) (F : V ⥤ C)
      (_ : F.Braided), F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
        PreservesTwist F θV θ ∧ IsModular k θV ∧ KirbyPlug.IsStrict V ∧ KirbyValue.HasPrimeUnit V ∧
          ∀ X : C, ∃ A : V, A ≠ 𝟙_ V ∧ Nonempty (F.obj A ≅ X) := by
  obtain ⟨K, _, _, _, _, _, _, _, _, _, F, _, _, _, _, -⟩ := exists_spare_modular_model hθ
  obtain ⟨V, G, _, _, _, _, _, hprime, hcopy⟩ :=
    Checks.StrictMonoidal.exists_linear_isStrictMonoidal_of_prime (.mk K : LinearMonoidalCat k)
  have := isStrict_of_isStrictMonoidal V
  let _ : BraidedCategory V := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  obtain ⟨_, _⟩ := exists_rigid_hasPrimeUnit hprime (fun X => by
    obtain ⟨Y, hY, h⟩ := hcopy (G.obj X)ᘁ
    have : ExactPairing (G.obj X) (G.obj Y) := h ▸ inferInstance
    exact ⟨Y, hY, ⟨.ofFullyFaithful G X Y⟩⟩)
      ⟨leftRigidCategoryOfEquivalence (F := G) G.asEquivalence.toAdjunction⟩
  have hp := map_pullbackTwist_app (G ⋙ F) θ
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, pullbackTwist (G ⋙ F) θ, G ⋙ F, inferInstance,
    inferInstance, inferInstance, inferInstance, hp,
    (isModular_iff_of_preservesTwist k _ hp).2 hθ, inferInstance, inferInstance, fun X => ?_⟩
  obtain ⟨A, hA, h⟩ := hcopy (F.objPreimage X)
  exact ⟨A, hA, ⟨eqToIso (congrArg F.obj h) ≪≫ F.objObjPreimageIso X⟩⟩

end FurtherTheorems.GeneralisedOrbifolds

end
