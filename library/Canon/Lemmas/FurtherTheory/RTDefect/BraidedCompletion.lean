/-
A braided category generated under direct sums by a full subcategory is its completion.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.TensorCat.BraidedEnvelope
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# Recognising the completion under direct sums of a braided category with a twist

`FurtherTheory.exists_completionEquivalence_iso`: a full braided subcategory that generates a
braided category under direct sums has this category as its completion, and an automorphism of the
identity functor is carried along by its values on the subcategory.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

universe w v u₁ u₂

noncomputable section

namespace FurtherTheory

variable {k : Type w} [Field k]
  {P : Type u₁} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [BraidedCategory P]
  {E : Type u₂} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [BraidedCategory E] [HasFiniteBiproducts E]

omit [MonoidalCategory P] [MonoidalPreadditive P] [BraidedCategory P] in
/-- The embedding of a category into its completion takes an automorphism of the identity functor
to the induced one. -/
theorem embedding_map_app (θ : 𝟭 P ≅ 𝟭 P) (X : P) :
    (Mat_.embedding P).map (θ.hom.app X) =
      (Mat_.twist θ).hom.app ((Mat_.embedding P).obj X) :=
  Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => (Mat_.mono_apply_self (M := (Mat_.embedding P).obj X)
    (N := (Mat_.embedding P).obj X) id (fun _ => θ.hom.app X) PUnit.unit).symm

/-- A linear braided full embedding whose values generate its target under finite direct sums
extends to an equivalence from the completion of its source, compatible with the automorphisms of
the identity functors that it carries to each other. -/
theorem exists_completionEquivalence_iso (J : P ⥤ E) [J.Braided] [J.Additive] [J.Linear k] [J.Full]
    [J.Faithful] (h : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → P) (b : Bicone fun i => J.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) :
    ∃ (G : Mat_ P ⥤ E) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k), G.IsEquivalence ∧
      Nonempty (Mat_.embedding P ⋙ G ≅ J) ∧
      ∀ {θ : 𝟭 P ≅ 𝟭 P} {θ' : 𝟭 E ≅ 𝟭 E}, (∀ X, J.map (θ.hom.app X) = θ'.hom.app (J.obj X)) →
        ∀ Z, G.map ((Mat_.twist θ).hom.app Z) = θ'.hom.app (G.obj Z) := by
  have := isEquivalence_embedding E
  have := isEquivalence_mapMat J h
  have := Mat_.embedding_linear (C := E) k
  let e := (Mat_.embedding E).asEquivalence
  let _ : e.functor.Braided := Mat_.embeddingBraided
  have : e.functor.Additive := inferInstanceAs (Mat_.embedding E).Additive
  have : e.functor.Linear k := inferInstanceAs ((Mat_.embedding E).Linear k)
  let _ := inverseBraided e
  let i : Mat_.embedding P ⋙ J.mapMat_ ≅ J ⋙ e.functor :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rfl
  refine ⟨J.mapMat_ ⋙ e.inverse, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(Functor.isoWhiskerRight i e.inverse :) ≪≫ (Functor.isoWhiskerLeft J e.unitIso.symm :)⟩,
    fun {θ θ'} hθ => ?_⟩
  have h₁ : PreservesTwist J.mapMat_ (Mat_.twist θ) (Mat_.twist θ') := fun Z => by
    rw [Mat_.twist_hom_app, Mat_.mapMat_map_mono, Mat_.twist_hom_app]
    exact congrArg (Mat_.mono id) (funext fun i => hθ (Z.X i))
  have h₂ : PreservesTwist e.functor θ' (Mat_.twist θ') := embedding_map_app θ'
  exact h₁.comp (h₂.inverse e)

/-- The equivalence of `exists_completionEquivalence_iso`, without its values on the source of the
embedding. -/
theorem exists_completionEquivalence (J : P ⥤ E) [J.Braided] [J.Additive] [J.Linear k] [J.Full]
    [J.Faithful] (h : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → P) (b : Bicone fun i => J.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) :
    ∃ (G : Mat_ P ⥤ E) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k), G.IsEquivalence ∧
      ∀ {θ : 𝟭 P ≅ 𝟭 P} {θ' : 𝟭 E ≅ 𝟭 E}, (∀ X, J.map (θ.hom.app X) = θ'.hom.app (J.obj X)) →
        ∀ Z, G.map ((Mat_.twist θ).hom.app Z) = θ'.hom.app (G.obj Z) := by
  obtain ⟨G, hb, ha, hl, he, -, ht⟩ := exists_completionEquivalence_iso (k := k) J h
  exact ⟨G, hb, ha, hl, he, ht⟩

end FurtherTheory

end
