import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SuspensionProducts
import Canon.Lemmas.HigherFusion.Suspension.DeloopingNotComplete

/-!
# Algebras whose module categories are the regular one

If the module category of a separable algebra of a braided fusion category `B` is equivalent to
`B`, every point of the algebra that commutes with it is a multiple of the unit: the algebra then
splits on the regular module category, whose identity has only scalars as endomorphisms.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits TensorCat
open TensorCat.Suspension

noncomputable section

namespace HigherFusion

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

section Equivalence

variable {k : Type w} [Field k] {C : Type*} [Bicategory C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]

/-- Whether all endomorphisms of the identity are scalars does not change along equivalences. -/
theorem exists_eq_smul_id_of_equivalence {x y : C} (e : Bicategory.Equivalence x y)
    (h : ∀ z : 𝟙 y ⟶ 𝟙 y, ∃ c : k, z = c • 𝟙 (𝟙 y)) (z : 𝟙 x ⟶ 𝟙 x) :
    ∃ c : k, z = c • 𝟙 (𝟙 x) := by
  let Φ := (e.precompEquivalence y).functor
  let Ψ := (e.postcompEquivalence x).functor
  let i : Ψ.obj (𝟙 x) ≅ Φ.obj (𝟙 y) := (Bicategory.leftUnitor e.hom) ≪≫ (Bicategory.rightUnitor e.hom).symm
  obtain ⟨d, hd⟩ := Φ.map_surjective (i.inv ≫ Ψ.map z ≫ i.hom)
  obtain ⟨c, rfl⟩ := h d
  refine ⟨c, Ψ.map_injective ?_⟩
  rw [← cancel_epi i.inv, ← cancel_mono i.hom]
  refine (Category.assoc _ _ _).trans (hd.symm.trans ?_)
  let j : 𝟙 x ≫ e.hom ≅ e.hom ≫ 𝟙 y := i
  change e.hom ◁ (c • 𝟙 (𝟙 y)) = (j.inv ≫ (c • 𝟙 (𝟙 x)) ▷ e.hom) ≫ j.hom
  rw [LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight,
    Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, j.inv_hom_id]

end Equivalence

section Points

/-- The image of a point that commutes with a monad commutes with the image of the monad. -/
theorem map₂_point_comm {C D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D) {a : C}
    (p : a ⟶ a) [MonObj p] (e : 𝟙 a ⟶ p)
    (he : (Bicategory.leftUnitor p).inv ≫ Bicategory.whiskerRight e p ≫ monadMul p =
      (Bicategory.rightUnitor p).inv ≫ Bicategory.whiskerLeft p e ≫ monadMul p) :
    letI := mapMonad F p
    (Bicategory.leftUnitor (F.map p)).inv ≫ Bicategory.whiskerRight ((F.mapId a).inv ≫ F.map₂ e) (F.map p) ≫
        monadMul (F.map p) =
      (Bicategory.rightUnitor (F.map p)).inv ≫ Bicategory.whiskerLeft (F.map p) ((F.mapId a).inv ≫ F.map₂ e) ≫
        monadMul (F.map p) := by
  rw [Iso.inv_comp_eq] at he
  have h' := congrArg F.map₂ he
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_left_unitor, Category.assoc, cancel_epi] at h'
  change (Bicategory.leftUnitor (F.map p)).inv ≫
      Bicategory.whiskerRight ((F.mapId a).inv ≫ F.map₂ e) (F.map p) ≫ mapMul F (monadMul p) =
    (Bicategory.rightUnitor (F.map p)).inv ≫
      Bicategory.whiskerLeft (F.map p) ((F.mapId a).inv ≫ F.map₂ e) ≫ mapMul F (monadMul p)
  simp only [mapMul, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  have hρ : F.map₂ (Bicategory.rightUnitor p).inv ≫ (F.mapComp p (𝟙 a)).hom =
      (Bicategory.rightUnitor (F.map p)).inv ≫
        Bicategory.whiskerLeft (F.map p) (F.mapId a).inv := by
    rw [← cancel_epi (F.map₂ (Bicategory.rightUnitor p).hom), ← Category.assoc, ← F.map₂_comp,
      Iso.hom_inv_id, F.map₂_id, Category.id_comp, F.map₂_right_unitor]
    simp
  rw [h', ← reassoc_of% hρ]
  simp

end Points

section Criterion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)}
  [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  [∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b)] [IsIdempotentComplete Bᴹᵒᵖ]
  [∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]
  [HasCoequalizers Bᴹᵒᵖ] [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsAlgClosed k] [CharZero k] in
/-- **An algebra whose module category is the regular one has only scalar central points.** -/
theorem exists_eq_smul_unit_of_equivalence_regular (R : SeparableMonad (MonoidalSingleObj B))
    (eq : Bicategory.Equivalence ((Suspension.completion.{w, v, u} k B).obj R)
      (regular k Bᴹᵒᵖ)) (e : 𝟙 R.obj ⟶ R.p)
    (he : (Bicategory.leftUnitor R.p).inv ≫ Bicategory.whiskerRight e R.p ≫ monadMul R.p =
      (Bicategory.rightUnitor R.p).inv ≫ Bicategory.whiskerLeft R.p e ≫ monadMul R.p) :
    ∃ c : k, (e : 𝟙_ B ⟶ (R.p : B)) = c • (monadUnit R.p : 𝟙_ B ⟶ (R.p : B)) := by
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  let F := Suspension.inclusion k B
  let _ := mapMonad F R.p
  obtain ⟨l, r, S, ⟨⟨se⟩⟩⟩ := exists_monadSplitting_of_splitsThrough (F.map R.p)
    (splitsThrough_completion.{w, v, u} k B R)
  obtain ⟨z, hz⟩ := exists_central_point_eq S se.id _ (map₂_point_comm F R.p e he)
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_equivalence eq
    (exists_eq_smul_id_inclusion_obj k R.obj) z
  refine ⟨c, ?_⟩
  have := Suspension.inclusion_mapFunctor_isEquivalence k B R.obj R.obj
  refine (F.mapFunctor R.obj R.obj).map_injective ((cancel_epi (F.mapId R.obj).inv).1
    (hz.trans ?_))
  change _ = (F.mapId R.obj).inv ≫ F.map₂ _
  rw [inclusion_map₂_smul, Linear.comp_smul, LocallyLinear.smul_whiskerRight,
    Bicategory.id_whiskerRight, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Iso.inv_hom_id, LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, S.unit_ψ]
  rfl

end Criterion

end HigherFusion

end
