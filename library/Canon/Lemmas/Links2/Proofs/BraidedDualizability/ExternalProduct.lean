import Canon.BraidedDualizability.Base.Proofs.ExternalProduct

/-!
# External products from componentwise actions

The external product of two bimodule categories is a universal functor of pairs `(m, n) ↦ m ⊠ n`
with isomorphisms that compare the actions on `m ⊠ n` with the actions on `m` and on `n`. The proofs
build it from a left and a right componentwise action that are compatible. Every external product
arises in this way, from one functor of pairs and one pair of componentwise actions.

## Main results

* `Published2.Links.BraidedDualizability.exists_externalProductOfComponentwise_eq`
* `Published2.Links.BraidedDualizability.externalProductOfComponentwise_inj`
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe u

namespace Published2.Links.BraidedDualizability

open _root_.BraidedDualizability

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : PrTensor.TensCat k}
  {M : PrTensor.BimodCatB A₁ B₁} {N : PrTensor.BimodCatB A₂ B₂}
  {TA : PrTensor.TensCat.Product A₁ A₂ A} {TB : PrTensor.TensCat.Product B₁ B₂ B}
  {P : PrTensor.BimodCatB A B}

/-- Every external product is built from componentwise actions. -/
theorem exists_externalProductOfComponentwise_eq
    (e : PrTensor.BimodCatB.ExternalProduct M N TA TB P) :
    ∃ box h L R hLR, externalProductOfComponentwise box h L R hLR = e := by
  obtain ⟨F, h, l, r, ln, rn, la, lu, ra, ru, mid⟩ := e
  obtain ⟨box, rfl⟩ : ∃ box, Functor.curry.obj box = F :=
    ⟨Functor.uncurry.obj F, Functor.curry_obj_uncurry_obj F⟩
  refine ⟨box, h, ⟨fun p m n => (l p.1 p.2 m n).symm, ?_, ?_, ?_⟩,
    ⟨fun m n q => (r m n q.1 q.2).symm, ?_, ?_, ?_⟩, ?_, rfl⟩
  · intro p p' f m m' g n n' g'
    have H : box.map ((f.1 ⊙ₗₘ g) ×ₘ 𝟙 (p.2 ⊙ₗ n)) ≫
        box.map (𝟙 (p'.1 ⊙ₗ m') ×ₘ (f.2 ⊙ₗₘ g')) ≫ (l p'.1 p'.2 m' n').hom =
      (l p.1 p.2 m n).hom ≫ (TA.functor.map (f.1 ×ₘ f.2) ⊙ₗₘ
        (box.map (g ×ₘ 𝟙 n) ≫ box.map (𝟙 m' ×ₘ g'))) := ln f.1 f.2 g g'
    rw [← Functor.map_comp_assoc, ← Functor.map_comp] at H
    rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.symm_hom, Iso.eq_inv_comp]
    simpa using H.symm
  · intro p p' m n
    have H : box.map ((αₗ p.1 p'.1 m).hom ×ₘ 𝟙 ((p.2 ⊗ p'.2) ⊙ₗ n)) ≫
        box.map (𝟙 (p.1 ⊙ₗ p'.1 ⊙ₗ m) ×ₘ (αₗ p.2 p'.2 n).hom) ≫
          (l p.1 p.2 (p'.1 ⊙ₗ m) (p'.2 ⊙ₗ n)).hom ≫
            TA.functor.obj p ⊴ₗ (l p'.1 p'.2 m n).hom =
      (l (p.1 ⊗ p'.1) (p.2 ⊗ p'.2) m n).hom ≫
        Functor.OplaxMonoidal.δ TA.functor p p' ⊵ₗ box.obj (m, n) ≫ (αₗ _ _ _).hom :=
      la p.1 p'.1 p.2 p'.2 m n
    rw [← Functor.map_comp_assoc] at H
    simp only [prod_comp, Category.comp_id, Category.id_comp] at H
    refine (Iso.inv_comp_eq _).2 ?_
    erw [← reassoc_of% H]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
  · intro m n
    have H : (l (𝟙_ _) (𝟙_ _) m n).hom ≫
        Functor.OplaxMonoidal.η TA.functor ⊵ₗ box.obj (m, n) ≫ (λₗ (box.obj (m, n))).hom =
      box.map ((λₗ m).hom ×ₘ 𝟙 (𝟙_ A₂.carrier ⊙ₗ n)) ≫ box.map (𝟙 m ×ₘ (λₗ n).hom) := lu m n
    rw [← Functor.map_comp] at H
    refine (Iso.inv_comp_eq _).2 ?_
    simpa using H.symm
  · intro m m' g n n' g' q q' f
    have H : box.map ((g ⊙ᵣₘ f.1) ×ₘ 𝟙 (n ⊙ᵣ q.2)) ≫
        box.map (𝟙 (m' ⊙ᵣ q'.1) ×ₘ (g' ⊙ᵣₘ f.2)) ≫ (r m' n' q'.1 q'.2).hom =
      (r m n q.1 q.2).hom ≫
        ((box.map (g ×ₘ 𝟙 n) ≫ box.map (𝟙 m' ×ₘ g')) ⊙ᵣₘ TB.functor.map (f.1 ×ₘ f.2)) :=
      rn g g' f.1 f.2
    rw [← Functor.map_comp_assoc, ← Functor.map_comp] at H
    rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.symm_hom, Iso.eq_inv_comp]
    simpa using H.symm
  · intro m n q q'
    have H : box.map ((αᵣ m q.1 q'.1).hom ×ₘ 𝟙 (n ⊙ᵣ (q.2 ⊗ q'.2))) ≫
        box.map (𝟙 ((m ⊙ᵣ q.1) ⊙ᵣ q'.1) ×ₘ (αᵣ n q.2 q'.2).hom) ≫
          (r (m ⊙ᵣ q.1) (n ⊙ᵣ q.2) q'.1 q'.2).hom ≫
            (r m n q.1 q.2).hom ⊵ᵣ TB.functor.obj q' =
      (r m n (q.1 ⊗ q'.1) (q.2 ⊗ q'.2)).hom ≫
        box.obj (m, n) ⊴ᵣ Functor.OplaxMonoidal.δ TB.functor q q' ≫ (αᵣ _ _ _).hom :=
      ra m n q.1 q'.1 q.2 q'.2
    rw [← Functor.map_comp_assoc] at H
    simp only [prod_comp, Category.comp_id, Category.id_comp] at H
    refine (Iso.inv_comp_eq _).2 ?_
    erw [← reassoc_of% H]
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc]
  · intro m n
    have H : (r m n (𝟙_ _) (𝟙_ _)).hom ≫
        box.obj (m, n) ⊴ᵣ Functor.OplaxMonoidal.η TB.functor ≫ (ρᵣ (box.obj (m, n))).hom =
      box.map ((ρᵣ m).hom ×ₘ 𝟙 (n ⊙ᵣ 𝟙_ B₂.carrier)) ≫ box.map (𝟙 m ×ₘ (ρᵣ n).hom) := ru m n
    rw [← Functor.map_comp] at H
    refine (Iso.inv_comp_eq _).2 ?_
    simpa using H.symm
  · intro p m n q
    have H : box.map ((TensorCat.BimoduleCategory.middleAssocIso p.1 m q.1).hom ×ₘ
          𝟙 ((p.2 ⊙ₗ n) ⊙ᵣ q.2)) ≫
        box.map (𝟙 (p.1 ⊙ₗ m ⊙ᵣ q.1) ×ₘ
            (TensorCat.BimoduleCategory.middleAssocIso p.2 n q.2).hom) ≫
          (l p.1 p.2 (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom ≫ TA.functor.obj p ⊴ₗ (r m n q.1 q.2).hom =
      (r (p.1 ⊙ₗ m) (p.2 ⊙ₗ n) q.1 q.2).hom ≫ (l p.1 p.2 m n).hom ⊵ᵣ TB.functor.obj q ≫
          (TensorCat.BimoduleCategory.middleAssocIso (TA.functor.obj p) (box.obj (m, n))
            (TB.functor.obj q)).hom := mid p.1 p.2 m n q.1 q.2
    rw [← Functor.map_comp_assoc] at H
    simp only [prod_comp, Category.comp_id, Category.id_comp] at H
    have H' := congrArg (· ≫ TA.functor.obj p ⊴ₗ (r m n q.1 q.2).inv ≫
      (l p.1 p.2 (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).inv) H
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id] at H'
    refine (congrArg (fun f => _ ≫ _ ≫ f) H').trans ?_
    simp [← MonoidalRightAction.comp_actionHomLeft_assoc]

/-- The functor of pairs and the componentwise actions are determined by the external product. -/
theorem externalProductOfComponentwise_inj {box box' : M.carrier × N.carrier ⥤ P.carrier}
    {h h' L L' R R' hLR hLR'}
    (e : externalProductOfComponentwise (TA := TA) (TB := TB) box h L R hLR =
      externalProductOfComponentwise box' h' L' R' hLR') : box = box' ∧ L ≍ L' ∧ R ≍ R' := by
  obtain rfl : box = box' := by
    rw [← Functor.uncurry_obj_curry_obj box, ← Functor.uncurry_obj_curry_obj box']
    exact congrArg (fun e => Functor.uncurry.obj e.functor) e
  simp only [externalProductOfComponentwise, PrTensor.BimodCatB.ExternalProduct.mk.injEq, heq_eq_eq,
    true_and] at e
  have hl : L.iso = L'.iso := funext fun p => funext fun m => funext fun n =>
    Iso.symm_bijective.1 (congrFun (congrFun (congrFun (congrFun e.1 p.1) p.2) m) n)
  have hr : R.iso = R'.iso := funext fun m => funext fun n => funext fun q =>
    Iso.symm_bijective.1 (congrFun (congrFun (congrFun (congrFun e.2 m) n) q.1) q.2)
  cases L
  cases L'
  cases R
  cases R'
  cases hl
  cases hr
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

end Published2.Links.BraidedDualizability
