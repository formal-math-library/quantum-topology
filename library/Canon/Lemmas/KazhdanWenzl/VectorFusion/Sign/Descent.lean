import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Tensor
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.TrivialAction
import Canon.TensorCat.BraidedEquivalence

/-!
# Equivalences of categories of objects with a sign

A braided equivalence between the categories of objects with an action of `ℤˣ` in two tensor
categories that keeps the unit object with the sign gives a braided equivalence of the two
categories: give an object the trivial action, apply the equivalence, forget the action.

## Main results

* `TensorCat.exists_equivalence_of_sign`: the equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat.RepParity

universe w v u v' u'

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The unit object with the sign. -/
abbrev signUnit (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] :
    Action C ℤˣ :=
  scalarAction (signChar k) (𝟙_ C)

omit [BraidedCategory C] in
/-- A morphism of the underlying objects is the sum of a morphism and of one that changes the
sign. -/
theorem exists_eq_add_sign [NeZero (2 : k)] {W W' : Action C ℤˣ} (φ : W.V ⟶ W'.V) :
    ∃ (f : W ⟶ W') (g : W ⟶ W' ⊗ signUnit k C), φ = f.hom + g.hom ≫ (ρ_ W'.V).hom := by
  obtain ⟨a, ha⟩ : ∃ a : W.V ⟶ W.V, a = W.ρ (-1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : W'.V ⟶ W'.V, b = W'.ρ (-1) := ⟨_, rfl⟩
  have haa : a ≫ a = 𝟙 _ := ha ▸ ρ_neg_one_comp_self W
  have hbb : b ≫ b = 𝟙 _ := hb ▸ ρ_neg_one_comp_self W'
  refine ⟨homOfNegOne ((2 : k)⁻¹ • (φ + a ≫ φ ≫ b)) ?_,
    homOfNegOne (((2 : k)⁻¹ • (φ - a ≫ φ ≫ b)) ≫ (ρ_ W'.V).inv) ?_, ?_⟩
  · rw [← ha, ← hb]
    simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc, reassoc_of% haa, hbb, Category.comp_id]
    rw [add_comm]
  · have h : (ρ_ W'.V).inv ≫ (b ⊗ₘ signChar k (-1) • 𝟙 (𝟙_ C)) = -(b ≫ (ρ_ W'.V).inv) := by
      rw [signChar_neg_one, tensorHom_def, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
        Linear.comp_smul, Category.comp_id, Linear.comp_smul, rightUnitor_inv_naturality,
        neg_one_smul]
    rw [← ha]
    change a ≫ ((2 : k)⁻¹ • (φ - a ≫ φ ≫ b)) ≫ (ρ_ W'.V).inv =
      (((2 : k)⁻¹ • (φ - a ≫ φ ≫ b)) ≫ (ρ_ W'.V).inv) ≫
        (W'.ρ (-1) ⊗ₘ signChar k (-1) • 𝟙 (𝟙_ C))
    rw [← hb, Category.assoc, h]
    simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sub, Preadditive.sub_comp,
      Category.assoc, reassoc_of% haa, reassoc_of% hbb, Preadditive.comp_neg]
    rw [← smul_neg, neg_sub]
  · change φ = (2 : k)⁻¹ • (φ + a ≫ φ ≫ b) +
      (((2 : k)⁻¹ • (φ - a ≫ φ ≫ b)) ≫ (ρ_ W'.V).inv) ≫ (ρ_ W'.V).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← smul_add, add_add_sub_cancel,
      ← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- **Forgetting the sign.** A braided equivalence of the categories of objects with a sign that
keeps the unit object with the sign gives a braided equivalence of the categories. This sends `X` to
`Y` when the given one sends `X` with the sign to `Y` with the sign. -/
theorem exists_equivalence_of_sign [NeZero (2 : k)] (F : Action C ℤˣ ⥤ Action D ℤˣ) [F.Braided]
    (hF : IsBraidedEquivalence k F) (e : F.obj (signUnit k C) ≅ signUnit k D) :
    ∃ (G : C ⥤ D) (_ : G.Braided), IsBraidedEquivalence k G ∧ ∀ (X : C) (Y : D),
      Nonempty (F.obj (scalarAction (signChar k) X) ≅ scalarAction (signChar k) Y) →
        Nonempty (G.obj X ≅ Y) := by
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := hF
  let G : C ⥤ D := Action.trivialFunctor C ℤˣ ⋙ F ⋙ Action.forget D ℤˣ
  have hs (X : C) : Nonempty ((F.obj (scalarAction (signChar k) X)).V ≅ G.obj X) :=
    ⟨(Action.forget D ℤˣ).mapIso (F.mapIso (trivialTensorIso (signChar k) X).symm ≪≫
      (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerLeftIso _ e) ≪≫ ρ_ _⟩
  have hfull : G.Full := ⟨fun {X Y} φ => by
    obtain ⟨f, g, hφ⟩ := exists_eq_add_sign k (W := F.obj (Action.trivial ℤˣ X))
      (W' := F.obj (Action.trivial ℤˣ Y)) φ
    have hg : g = 0 := by
      let i : F.obj (Action.trivial ℤˣ Y) ⊗ signUnit k D ≅
          F.obj (Action.trivial ℤˣ Y ⊗ signUnit k C) :=
        whiskerLeftIso _ e.symm ≪≫ Functor.Monoidal.μIso F _ _
      have h := (isScalarAction_one (k := k) X).hom_eq_zero ((isScalarAction_one (k := k) Y).tensor
        (isScalarAction_scalarAction (signChar k) (𝟙_ C))) (by
          rw [one_mul]; exact signChar_ne_one.symm) (F.preimage (g ≫ i.hom))
      rw [← cancel_mono i.hom, zero_comp, ← F.map_preimage (g ≫ i.hom)]
      exact (congrArg F.map h).trans (F.map_zero _ _)
    have h0 : g.hom ≫ (ρ_ (F.obj (Action.trivial ℤˣ Y)).V).hom = 0 := by
      rw [hg]
      exact zero_comp (X := (F.obj (Action.trivial ℤˣ X)).V) (Y := _ ⊗ 𝟙_ D)
    exact ⟨(F.preimage f).hom, (congrArg Action.Hom.hom (F.map_preimage f)).trans
      (hφ.trans ((congrArg (f.hom + ·) h0).trans (add_zero _))).symm⟩⟩
  have hsurj : G.EssSurj := ⟨fun Z => by
    obtain ⟨A, B, b, ⟨hb⟩, hW⟩ :=
      exists_binaryBicone_scalarAction (k := k) (F.objPreimage (Action.trivial ℤˣ Z))
    let K := F ⋙ Action.forget D ℤˣ
    have := preservesBinaryBiproducts_of_preservesBiproducts K
    have := preservesBinaryBiproducts_of_preservesBiproducts G
    let i : K.obj (scalarAction (1 : ℤˣ →* k) A) ≅ G.obj A :=
      K.mapIso (scalarActionIso (isScalarAction_one A))
    exact ⟨A ⊞ B, ⟨G.mapBiprod A B ≪≫ biprod.mapIso i.symm (hs B).some.symm ≪≫
      (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfPreserves K hb)).symm ≪≫
      K.mapIso (eqToIso hW) ≪≫ (Action.forget D ℤˣ).mapIso (F.objObjPreimageIso _)⟩⟩⟩
  have : G.IsEquivalence := { }
  refine ⟨G, inferInstance, ⟨?_, this⟩, fun X Y ⟨i⟩ =>
    ⟨(hs X).some.symm ≪≫ (Action.forget D ℤˣ).mapIso i⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end TensorCat
