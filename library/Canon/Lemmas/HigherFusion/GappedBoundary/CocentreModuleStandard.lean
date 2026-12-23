import Canon.Lemmas.FurtherNotions.HigherFusion.CocentreModuleUnique
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreModuleExists
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# The cocentre as the standard module category over the centre

* `HigherFusion.isCocentreModule_iff_exists_equivalence`: a category with an action of `B` is the
  cocentre as a module category exactly when it is equivalent, over a braided equivalence of `B`
  with the centre, to the objects with a twisted half-braiding, on which the centre acts by
  tensoring.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  FieldTheoryResults.TVRT

noncomputable section

namespace HigherFusion

/-- A category that is equivalent to a module category, over a linear equivalence of the categories
that act, is a module category. -/
theorem isModuleCategory_of_leftLinearOver {k : Type*} [Field k] {B B' : Type*} [Category* B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [Category* B'] [Preadditive B'] [Linear k B']
    [MonoidalCategory B'] {A A' : Type*} [Category* A] [Preadditive A] [Linear k A] [Category* A']
    [Preadditive A'] [Linear k A'] [MonoidalLeftAction B A] [MonoidalLeftAction B' A']
    [IsModuleCategory k B' A'] (G : B ⥤ B') [G.Monoidal] [G.Additive] [G.Linear k]
    [G.IsEquivalence] (F : A ⥤ A') [F.Additive] [F.Linear k] [F.IsEquivalence]
    (l : LeftLinearOver G F) : IsModuleCategory k B A := by
  have h : IsLocallyFinite k A :=
    have : F.asEquivalence.functor.Additive := ‹F.Additive›
    have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
    have : F.asEquivalence.symm.functor.Additive := F.asEquivalence.inverse_additive
    have : F.asEquivalence.symm.functor.Linear k := F.asEquivalence.inverseLinear k
    IsLocallyFinite.of_equivalence k F.asEquivalence.symm
  have i (a : A) : actionRight B a ⋙ F ≅ G ⋙ actionRight B' (F.obj a) :=
    NatIso.ofComponents (fun b => l.iso b a) fun f => l.naturality_left f a
  exact
    { h with
      add_actionHomLeft := fun f g a => F.map_injective <|
        (cancel_mono (l.iso _ a).hom).1 <| by
          rw [F.map_add, Preadditive.add_comp, l.naturality_left, l.naturality_left,
            l.naturality_left, G.map_add, ActionLinear.add_actionHomLeft (k := k),
            Preadditive.comp_add]
      actionHomRight_add := fun b a a' f g => F.map_injective <|
        (cancel_mono (l.iso b _).hom).1 <| by
          rw [F.map_add, Preadditive.add_comp, l.naturality_right, l.naturality_right,
            l.naturality_right, F.map_add, ActionLinear.actionHomRight_add (k := k),
            Preadditive.comp_add]
      smul_actionHomLeft := fun r b b' f a => F.map_injective <|
        (cancel_mono (l.iso _ a).hom).1 <| by
          rw [F.map_smul, Linear.smul_comp, l.naturality_left, l.naturality_left, G.map_smul,
            ActionLinear.smul_actionHomLeft, Linear.comp_smul]
      actionHomRight_smul := fun r b a a' f => F.map_injective <|
        (cancel_mono (l.iso b _).hom).1 <| by
          rw [F.map_smul, Linear.smul_comp, l.naturality_right, l.naturality_right, F.map_smul,
            ActionLinear.actionHomRight_smul, Linear.comp_smul]
      preservesFiniteLimits_actionRight := fun a =>
        have := IsModuleCategory.preservesFiniteLimits_actionRight (k := k) (C := B') (F.obj a)
        have := comp_preservesFiniteLimits G (actionRight B' (F.obj a))
        have := preservesFiniteLimits_of_natIso (i a).symm
        preservesFiniteLimits_of_reflects_of_preserves (actionRight B a) F
      preservesFiniteColimits_actionRight := fun a =>
        have := IsModuleCategory.preservesFiniteColimits_actionRight (k := k) (C := B') (F.obj a)
        have := comp_preservesFiniteColimits G (actionRight B' (F.obj a))
        have := preservesFiniteColimits_of_natIso (i a).symm
        preservesFiniteColimits_of_reflects_of_preserves (actionRight B a) F }

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
  {m : MonoidalLeftAction B A} {Φ : FinTensorCat.{0, 0, 1} ℂ}

attribute [local instance] cocentrePreadditive cocentreLinear centreAction in
/-- **The cocentre as a module category over the centre**: a category `A` with an action `m` of the
braided category `B` is the cocentre of `Φ` as a module category exactly when, for a choice of
duals, there are a braided linear equivalence of `B` with the centre and a linear equivalence of `A`
with the objects with a twisted half-braiding that carry `m` to the action of the centre by
tensoring. -/
theorem isCocentreModule_iff_exists_equivalence : IsCocentreModule B A Φ m ↔
    ∃ (_ : RightRigidCategory Φ.carrier) (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided)
      (F : A ⥤ (DrinfeldCocenter.ofRigid Φ.carrier : Type 1)) (_ : F.Additive),
      IsTensorFunctor ℂ G ∧ G.IsEquivalence ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
        Nonempty (LeftLinearOver G F) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨r, e, G, hG, ⟨_, _⟩, hT, hE, hl⟩ :=
      FurtherNotions.exists_leftLinearOver_of_isCocentreModule h
    have := forget_additive (C := Φ.carrier)
    exact ⟨r, G, hG, e.functor,
      e.functor.additive_of_comp_faithful (DrinfeldCocenter.forget Φ.carrier), hT, hE,
      ⟨fun f r => (DrinfeldCocenter.forget Φ.carrier).map_injective <|
        (e.functor ⋙ DrinfeldCocenter.forget Φ.carrier).map_smul r f⟩, inferInstance, hl⟩
  · rintro ⟨r, G, hG, F, _, hT, hE, _, hF, ⟨l⟩⟩
    obtain ⟨d⟩ := Φ.rigid
    let _ : RigidCategory Φ.carrier := { d with toRightRigidCategory := r }
    have := isModuleCategory_cocentre_of_isLocallyFinite ℂ Φ.carrier
    have := hT.additive
    have := hT.linear
    have := forget_additive (C := Φ.carrier)
    have := forget_linear (k := ℂ) (C := Φ.carrier)
    refine ⟨r, F.asEquivalence, G, hG, fun b a => (DrinfeldCocenter.forget _).mapIso (l.iso b a),
      ⟨inferInstanceAs (F ⋙ DrinfeldCocenter.forget Φ.carrier).Additive,
        inferInstanceAs ((F ⋙ DrinfeldCocenter.forget Φ.carrier).Linear ℂ)⟩, hT, hE,
      isModuleCategory_of_leftLinearOver G F l, fun {b b' a a'} f g => ?_, fun b a U => ?_,
      fun b b' a => ?_, fun a => ?_⟩
    · have h : F.map (f ⊙ₗₘ g) ≫ (l.iso b' a').hom =
          (l.iso b a).hom ≫ G.map f ⊵ₗ F.obj a ≫ G.obj b' ⊴ₗ F.map g := by
        rw [actionHom_def, F.map_comp, Category.assoc, l.naturality_right,
          reassoc_of% (l.naturality_left f a)]
      refine (congrArg (DrinfeldCocenter.forget _).map h).trans ?_
      exact congrArg (_ ≫ ·) (MonoidalCategory.tensorHom_def _ _).symm
    · exact (cocentre_comm (l.iso b a).hom U).symm
    · exact congrArg (DrinfeldCocenter.forget _).map (l.associativity b b' a).symm
    · exact congrArg (DrinfeldCocenter.forget _).map (l.unitality a).symm

end HigherFusion
