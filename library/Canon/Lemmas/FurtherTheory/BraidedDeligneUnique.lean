/-
Two braided Deligne products are equivalent compatibly with their product twists.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.TensorCat.ModularDeligneProduct

/-!
# Uniqueness of a braided Deligne product with its twist

`FurtherTheory.exists_braidedEquivalence_map_twist`: between two braided Deligne products of the
same categories there is a linear braided equivalence that takes one pairing to the other and the
product twist of one to the product twist of the other.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct TensorCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

universe w v u₁ u₂ u₃ u₄

noncomputable section

namespace FurtherTheory

/-- An additive functor commutes with the embeddings into the additive envelopes. -/
def embeddingMapMatIso {A : Type u₁} [Category.{v} A] [Preadditive A] {B : Type u₂}
    [Category.{v} B] [Preadditive B] (J : A ⥤ B) [J.Additive] :
    Mat_.embedding A ⋙ J.mapMat_ ≅ J ⋙ Mat_.embedding B :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [BraidedCategory E]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [MonoidalPreadditive E'] [BraidedCategory E']
  {T : C × D ⥤ E} [T.Monoidal] {T' : C × D ⥤ E'} [T'.Monoidal]

/-- Two braided Deligne products of the same braided categories are related by a linear braided
equivalence that takes one pairing to the other and product twists to product twists. -/
theorem exists_braidedEquivalence_map_twist (h : IsDeligneProduct k T) (hb : IsProdBraided T)
    (h' : IsDeligneProduct k T') (hb' : IsProdBraided T') :
    ∃ (F : E ⥤ E') (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      F.IsEquivalence ∧ Nonempty (T ⋙ F ≅ T') ∧
      ∀ {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E} {θE' : 𝟭 E' ≅ 𝟭 E'},
        IsProdTwist T θ θ' θE → IsProdTwist T' θ θ' θE' →
          ∀ Z, F.map (θE.hom.app Z) = θE'.hom.app (F.obj Z) := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  let _ := h.linearLiftBraided hb
  let _ := h'.linearLiftBraided hb'
  let J := h.linearLift
  let J' := h'.linearLift
  have := isEquivalence_embedding E
  have := isEquivalence_embedding E'
  have := isEquivalence_mapMat J h.exists_bicone_linearLift
  have := isEquivalence_mapMat J' h'.exists_bicone_linearLift
  have := Mat_.embedding_linear (C := E) k
  have := Mat_.embedding_linear (C := E') k
  let eJ := J.mapMat_.asEquivalence
  let eM := (Mat_.embedding E').asEquivalence
  let _ : eJ.functor.Braided := Mat_.mapMatBraided J
  let _ : eM.functor.Braided := Mat_.embeddingBraided
  have : eJ.functor.Additive := inferInstanceAs J.mapMat_.Additive
  have : eM.functor.Additive := inferInstanceAs (Mat_.embedding E').Additive
  have : eJ.functor.Linear k := inferInstanceAs (J.mapMat_.Linear k)
  have : eM.functor.Linear k := inferInstanceAs ((Mat_.embedding E').Linear k)
  let _ := inverseBraided eJ
  let _ := inverseBraided eM
  let F := Mat_.embedding E ⋙ eJ.inverse ⋙ J'.mapMat_ ⋙ eM.inverse
  -- on the linear product the composite is the second lift
  let i₁ : J ⋙ F ≅ J' :=
    (Functor.isoWhiskerRight (embeddingMapMatIso J).symm
        (eJ.inverse ⋙ J'.mapMat_ ⋙ eM.inverse) :) ≪≫
      (Functor.isoWhiskerLeft (Mat_.embedding (LinearProduct k C D))
        (Functor.isoWhiskerRight eJ.unitIso.symm (J'.mapMat_ ⋙ eM.inverse)) :) ≪≫
      (Functor.isoWhiskerRight (embeddingMapMatIso J') eM.inverse :) ≪≫
      (Functor.isoWhiskerLeft J' eM.unitIso.symm :)
  have hJ : ∀ {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y'),
      J.map (X := (X, Y)) (Y := (X', Y')) (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g) := fun f g =>
    (h.exists_linearMap_tmul _ _ _ _).choose_spec f g
  have hJ' : ∀ {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y'),
      J'.map (X := (X, Y)) (Y := (X', Y')) (f ⊗ₜ[k] g) = T'.map (Prod.mkHom f g) := fun f g =>
    (h'.exists_linearMap_tmul _ _ _ _).choose_spec f g
  let i : T ⋙ F ≅ T' := NatIso.ofComponents (fun p => i₁.app (p.1, p.2)) fun {p q} f =>
    (congrArg (fun z => F.map z ≫ i₁.hom.app (q.1, q.2)) (hJ f.1 f.2).symm).trans
      ((i₁.hom.naturality (X := (p.1, p.2)) (Y := (q.1, q.2)) (f.1 ⊗ₜ[k] f.2)).trans
        (congrArg (fun z => i₁.hom.app (p.1, p.2) ≫ z) (hJ' f.1 f.2)))
  have : F.IsEquivalence := inferInstance
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ⟨i⟩,
    fun hθ hθ' Z => hθ.map_app_of_iso h hθ' F i Z⟩

end FurtherTheory

end
