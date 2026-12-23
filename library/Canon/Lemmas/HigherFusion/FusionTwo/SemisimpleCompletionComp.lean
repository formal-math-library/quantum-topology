/-
Semisimple completions followed by equivalences.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Legs
import Canon.Lemmas.HigherFusion.FusionTwo.SemisimpleCompletion

/-!
# Semisimple completions and equivalences

A semisimple completion followed by an equivalence of linear 2-categories is a semisimple
completion.

* `HigherFusion.IsSemisimpleCompletion.comp`: the statement.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace HigherFusion

/-- An additive functor keeps the retracts of finite sums. -/
theorem exists_sum_eq_id_map {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (Φ : C ⥤ D) [Φ.Additive] {X : C} {Y : D} (e : Φ.obj X ≅ Y) {n : ℕ}
    {Z : Fin n → C} {W : Fin n → D} (e' : ∀ i, Φ.obj (Z i) ≅ W i) (s : ∀ i, X ⟶ Z i)
    (r : ∀ i, Z i ⟶ X) (h : ∑ i, s i ≫ r i = 𝟙 X) :
    ∃ (s' : ∀ i, Y ⟶ W i) (r' : ∀ i, W i ⟶ Y), ∑ i, s' i ≫ r' i = 𝟙 Y := by
  refine ⟨fun i => e.inv ≫ Φ.map (s i) ≫ (e' i).hom, fun i => (e' i).inv ≫ Φ.map (r i) ≫ e.hom, ?_⟩
  have h' : ∑ i, Φ.map (s i) ≫ Φ.map (r i) = 𝟙 _ := by
    simp only [← Φ.map_comp, ← Φ.map_sum, h, Φ.map_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  simp only [Category.assoc, ← Preadditive.comp_sum]
  rw [h', Category.id_comp, Iso.inv_hom_id]

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- A semisimple completion followed by an equivalence is a semisimple completion. -/
theorem IsSemisimpleCompletion.comp {F : B ⥤ᵖ C} (hF : IsSemisimpleCompletion k F) {H : C ⥤ᵖ D}
    (hH : IsLinearBiequivalence k H) (hD : IsFiniteSemisimpleTwoCategory D k) :
    IsSemisimpleCompletion k (F.comp H) := by
  obtain ⟨hs, he⟩ := hH.isEquivalence.isBiequivalence
  have hadd := hH.isLinear.additive
  have hlin := hH.isLinear.linear
  refine ⟨hD, ⟨fun η θ => ?_, fun r η => ?_⟩, fun f g => ?_, fun {a b} f => ?_, fun x => ?_⟩
  · exact (congrArg H.map₂ (hF.locallyLinear.map₂_add η θ)).trans (H.mapFunctor _ _).map_add
  · exact (congrArg H.map₂ (hF.locallyLinear.map₂_smul r η)).trans
      ((H.mapFunctor _ _).map_smul r (F.map₂ η))
  · exact ((Functor.FullyFaithful.ofFullyFaithful (H.mapFunctor _ _)).map_bijective _ _).comp
      (hF.bijective_map₂ f g)
  · obtain ⟨n, g, s, r, h⟩ := hF.exists_retract ((H.mapFunctor _ _).objPreimage f)
    obtain ⟨s', r', h'⟩ := exists_sum_eq_id_map (H.mapFunctor _ _)
      ((H.mapFunctor _ _).objObjPreimageIso f) (fun i => Iso.refl (H.map (F.map (g i)))) s r h
    exact ⟨n, g, s', r', h'⟩
  · obtain ⟨y, ⟨e⟩⟩ := hs x
    obtain ⟨n, a, f, g, s, r, h⟩ := hF.exists_condensate y
    have := postcomp_additive k (H.obj y) e.hom
    have := precomp_additive k x e.inv
    obtain ⟨s', r', h'⟩ := exists_sum_eq_id_map
      (H.mapFunctor y y ⋙ postcomp (H.obj y) e.hom ⋙ precomp x e.inv) (Y := 𝟙 x)
      (whiskerLeftIso e.inv (whiskerRightIso (H.mapId y) e.hom ≪≫ λ_ _) ≪≫ e.counit)
      (W := fun i => (e.inv ≫ H.map (f i)) ≫ H.map (g i) ≫ e.hom)
      (fun i => whiskerLeftIso e.inv (whiskerRightIso (H.mapComp (f i) (g i)) e.hom ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm) s r h
    exact ⟨n, a, _, _, s', r', h'⟩

end HigherFusion
