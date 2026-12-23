/-
Braided autoequivalences of the centre are realised by bimodule categories.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Surjective
import Canon.Lemmas.TensorCat.Picard.CentreAutoequivalence
import Canon.Lemmas.TensorCat.SurfaceDefects.FusionIndecomposable

/-!
# Bimodule categories that realise an autoequivalence of the centre

Let `C` be a fusion category over an algebraically closed field of characteristic zero. The centre
of `C` is non-degenerate, so its own centre is the product of two copies of it, one of them
reversed. A braided autoequivalence `α` twists the second copy. By the theorem of Kong and Zheng
the centre of `C` with this product is the category of bimodule endofunctors of a bimodule
category `M`, on which `α z ⊙ₗ -` is `- ⊙ᵣ z`.

* `FurtherTheory.CentreAutoequivalence.exists_realisation_small`: the bimodule category `M`, for
  small `C`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter (ofBraided ofReverseBraided)
open Functor.LaxMonoidal

noncomputable section

universe w v u

namespace FurtherTheory.CentreAutoequivalence

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (C) in
/-- The product of the two embeddings in the centre, twisted on the second factor. -/
abbrev twistedSquare (ℓ : C ⥤ C) : C × C ⥤ DrinfeldCenter C :=
  (ofBraided C).prod (ℓ ⋙ ofReverseBraided C) ⋙ tensor (DrinfeldCenter C)

/-- The twisted product is braided. -/
theorem isProdBraided_twistedSquare (ℓ : C ⥤ C) [ℓ.Braided] :
    @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _
      (twistedSquare C ℓ) _ := by
  have h : ∀ X Y : C, μ (ℓ ⋙ ofReverseBraided C) X Y ≫
      (ℓ ⋙ ofReverseBraided C).map (β_ Y X).inv =
        (β_ ((ℓ ⋙ ofReverseBraided C).obj X) ((ℓ ⋙ ofReverseBraided C).obj Y)).hom ≫
          μ (ℓ ⋙ ofReverseBraided C) Y X := by
    intro X Y
    have h1 : μ ℓ X Y ≫ ℓ.map (β_ Y X).inv = (β_ (ℓ.obj Y) (ℓ.obj X)).inv ≫ μ ℓ Y X := by
      rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have h2 := DrinfeldCenter.μ_comp_map_braiding_ofReverseBraided (ℓ.obj X) (ℓ.obj Y)
    rw [comp_μ, comp_μ, Category.assoc, Functor.comp_map, ← Functor.map_comp, h1,
      Functor.map_comp, ← Category.assoc, h2, Category.assoc]
    rfl
  exact @isProdBraided_prod_comp_tensor (DrinfeldCenter C) _ _ _ C _ _ _ C _ _ (reverseBraiding C)
    (ofBraided C) (ℓ ⋙ ofReverseBraided C) inferInstance
    (@Functor.Braided.mk C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _
      (ℓ ⋙ ofReverseBraided C) inferInstance h)
    fun X Y => DrinfeldCenter.centralize_ofBraided_ofReverseBraided X (ℓ.obj Y)

variable (C) in
/-- Both embeddings lie over the category. -/
def embeddingsIso : ofBraided C ⋙ DrinfeldCenter.forget C ≅
    ofReverseBraided C ⋙ DrinfeldCenter.forget C :=
  NatIso.ofComponents (fun X => Iso.refl X) fun _ => (Category.comp_id _).trans
    (Category.id_comp _).symm

instance isMonoidal_embeddingsIso : NatTrans.IsMonoidal (embeddingsIso C).hom where
  unit := Category.comp_id _
  tensor _ _ := (Category.comp_id _).trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm))

end Twist

section Restrict

variable {A B E E' X : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
  [Category* E] [MonoidalCategory E] [BraidedCategory E] [Category* E'] [MonoidalCategory E']
  [BraidedCategory E'] [Category* X] [MonoidalCategory X] {F : A ⥤ E} {G : B ⥤ E} {F' : A ⥤ E'}
  {G' : B ⥤ E'} [F.Monoidal] [G.Monoidal] [F'.Monoidal] [G'.Monoidal] {T : E ⥤ X} {T' : E' ⥤ X}
  [T.Monoidal] [T'.Monoidal]
  (τ : (F.prod G ⋙ tensor E) ⋙ T ≅ (F'.prod G' ⋙ tensor E') ⋙ T') (hτ : NatTrans.IsMonoidal τ.hom)

include hτ

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- A monoidal isomorphism of functors of two variables restricts to the first one. -/
theorem exists_iso_fst : ∃ e : F ⋙ T ≅ F' ⋙ T', NatTrans.IsMonoidal e.hom := by
  let i := PrTensorLemmas.sectLCompProdCompTensorIso F G
  have : NatTrans.IsMonoidal i.hom :=
    PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let j := PrTensorLemmas.sectLCompProdCompTensorIso F' G'
  have : NatTrans.IsMonoidal j.hom :=
    PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let s := Prod.sectL A (𝟙_ B)
  exact ⟨Functor.isoWhiskerRight i.symm T ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft s τ ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight j T', inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerRight i.inv T ≫ (Functor.associator s (F.prod G ⋙ tensor E) T).hom ≫
      Functor.whiskerLeft s τ.hom ≫ (Functor.associator s (F'.prod G' ⋙ tensor E') T').inv ≫
        Functor.whiskerRight j.hom T'))⟩

/-- A monoidal isomorphism of functors of two variables restricts to the second one. -/
theorem exists_iso_snd : ∃ e : G ⋙ T ≅ G' ⋙ T', NatTrans.IsMonoidal e.hom := by
  let i := PrTensorLemmas.sectRCompProdCompTensorIso F G
  have : NatTrans.IsMonoidal i.hom :=
    PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let j := PrTensorLemmas.sectRCompProdCompTensorIso F' G'
  have : NatTrans.IsMonoidal j.hom :=
    PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  let s := Prod.sectR (𝟙_ A) B
  exact ⟨Functor.isoWhiskerRight i.symm T ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft s τ ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight j T', inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerRight i.inv T ≫ (Functor.associator s (F.prod G ⋙ tensor E) T).hom ≫
      Functor.whiskerLeft s τ.hom ≫ (Functor.associator s (F'.prod G' ⋙ tensor E') T').inv ≫
        Functor.whiskerRight j.hom T'))⟩

end Restrict

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, v, v} k}

/-- **Every braided autoequivalence `α` of the centre of a small fusion category is realised by a
bimodule category**: its endofunctors are the central left actions, and acting by `α z` from the
left is acting by `z` from the right. -/
theorem exists_realisation_small [IsFusion k C.carrier]
    (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) [α.Braided] [α.Additive]
    [α.Linear k] [α.IsEquivalence] :
    ∃ M : FinBimodCat k C C, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
      (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence ∧
        ∃ φ : α ⋙ M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
          M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat,
          NatTrans.IsMonoidal φ.hom := by
  let Z := DrinfeldCenter C.carrier
  have hZf : IsFusion k Z := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZ : HasTrivialMugerCenter Z :=
    let _ := IsMultitensor.rigidCategory k C.carrier
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have hI : MonoidalCategory.IsIndecomposable C.carrier := IsFusion.isIndecomposable k _
  have : IsSemisimple C.carrier := inferInstance
  have hb := isProdBraided_twistedSquare α
  have hd : IsDeligneProduct k (twistedSquare Z α) :=
    (DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
      (k := k) hZ).prod_comp k (𝟭 Z) α
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have := C.ulift.isSemisimple_mop
  obtain ⟨A, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.ulift C.ulift.mop
  obtain ⟨M, hM, hm, Θ, _, _, _, _, τ, hτ, -⟩ := P.exists_compatible_equivalence hI hI hb hd
  let F := DrinfeldCenter.forget M.oppositeEndCat
  obtain ⟨e, he⟩ := exists_iso_fst (F := ofBraided Z) (G := α ⋙ ofReverseBraided Z)
    (F' := M.leftCentreFunctor) (G' := M.rightCentreFunctor) (T := DrinfeldCenter.forget Z ⋙ Θ)
    (T' := F) τ hτ
  obtain ⟨e', he'⟩ := exists_iso_snd (F := ofBraided Z) (G := α ⋙ ofReverseBraided Z)
    (F' := M.leftCentreFunctor) (G' := M.rightCentreFunctor) (T := DrinfeldCenter.forget Z ⋙ Θ)
    (T' := F) τ hτ
  let b := embeddingsIso Z
  let φ : α ⋙ M.leftCentreFunctor ⋙ F ≅ M.rightCentreFunctor ⋙ F :=
    Functor.isoWhiskerLeft α (e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight b Θ ≪≫ Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
        e'
  have hφ : NatTrans.IsMonoidal φ.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft α (e.inv ≫
      (Functor.associator (ofBraided Z) (DrinfeldCenter.forget Z) Θ).inv ≫
        Functor.whiskerRight b.hom Θ ≫
          (Functor.associator (ofReverseBraided Z) (DrinfeldCenter.forget Z) Θ).hom) ≫
      (Functor.associator α (ofReverseBraided Z) (DrinfeldCenter.forget Z ⋙ Θ)).inv ≫ e'.hom))
  refine ⟨M, hM, hm, ?_, φ, hφ⟩
  exact Functor.isEquivalence_of_iso (F := Θ) ((Functor.leftUnitor Θ).symm ≪≫ e)

end FurtherTheory.CentreAutoequivalence
