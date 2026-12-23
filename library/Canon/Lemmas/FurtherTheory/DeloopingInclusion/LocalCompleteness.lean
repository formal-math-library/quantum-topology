import Canon.CategoryTheory.Bicategory.IdempotentCompletion

/-!
# The idempotent completion is locally idempotent complete

An idempotent map of bimodules splits as a 2-morphism, and the two actions pass to the splitting.

## Main results

* `FurtherTheory.DeloopingInclusion.isIdempotentComplete_hom_separableMonad`: idempotent
  bimodule maps split.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherTheory.DeloopingInclusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- Idempotent maps of bimodules split when idempotent 2-morphisms do. -/
theorem isIdempotentComplete_monadBimod {a b : B} [CategoryTheory.IsIdempotentComplete (a ⟶ b)]
    (p : a ⟶ a) [MonObj p] (q : b ⟶ b) [MonObj q] :
    CategoryTheory.IsIdempotentComplete (MonadBimod p q) := by
  refine ⟨fun M e he => ?_⟩
  obtain ⟨X, i, r, hir, hri⟩ :=
    IsIdempotentComplete.idempotents_split M.X e.hom (congrArg MonadBimod.Hom.hom he)
  have her : e.hom ≫ r = r := by rw [← hri, Category.assoc, hir, Category.comp_id]
  have hie : i ≫ e.hom = i := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
  let dom : p ≫ X ⟶ X := p ◁ i ≫ M.actDom ≫ r
  let cod : X ≫ q ⟶ X := i ▷ q ≫ M.actCod ≫ r
  have hdr : p ◁ r ≫ dom = M.actDom ≫ r := by
    simp only [dom, ← Bicategory.whiskerLeft_comp_assoc, hri, ← e.commDom_assoc, her]
  have hcr : r ▷ q ≫ cod = M.actCod ≫ r := by
    simp only [cod, ← comp_whiskerRight_assoc, hri, ← e.commCod_assoc, her]
  have hdi : dom ≫ i = p ◁ i ≫ M.actDom := by
    simp only [dom, Category.assoc, hri, e.commDom, ← Bicategory.whiskerLeft_comp_assoc, hie]
  have hci : cod ≫ i = i ▷ q ≫ M.actCod := by
    simp only [cod, Category.assoc, hri, e.commCod, ← comp_whiskerRight_assoc, hie]
  let N : MonadBimod p q :=
    { X := X
      actDom := dom
      one_actDom := by
        calc _ = i ≫ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ M.actDom) ≫ r := by
              simp only [dom, Category.assoc]
              rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
          _ = _ := by rw [M.one_actDom, Category.id_comp, hir]
      mul_actDom := by
        calc _ = (p ≫ p) ◁ i ≫ (monadMul p ▷ M.X ≫ M.actDom) ≫ r := by
              simp only [dom, Category.assoc]
              rw [← whisker_exchange_assoc]
          _ = (α_ p p X).hom ≫ p ◁ (p ◁ i ≫ M.actDom) ≫ M.actDom ≫ r := by
              rw [M.mul_actDom]; bicategory
          _ = _ := by
              rw [← hdi, Bicategory.whiskerLeft_comp, Category.assoc]
      actCod := cod
      actCod_one := by
        calc _ = i ≫ ((ρ_ M.X).inv ≫ M.X ◁ monadUnit q ≫ M.actCod) ≫ r := by
              simp only [cod, Category.assoc]
              rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
          _ = _ := by rw [M.actCod_one, Category.id_comp, hir]
      actCod_assoc := by
        calc _ = i ▷ (q ≫ q) ≫ (M.X ◁ monadMul q ≫ M.actCod) ≫ r := by
              simp only [cod, Category.assoc]
              rw [whisker_exchange_assoc]
          _ = (α_ X q q).inv ≫ (i ▷ q ≫ M.actCod) ▷ q ≫ M.actCod ≫ r := by
              rw [M.actCod_assoc]; bicategory
          _ = _ := by
              rw [← hci, comp_whiskerRight, Category.assoc]
      middle_assoc := by
        calc _ = (dom ≫ i) ▷ q ≫ M.actCod ≫ r := by
              simp only [cod, comp_whiskerRight, Category.assoc]
          _ = 𝟙 _ ⊗≫ (p ◁ i) ▷ q ≫ (M.actDom ▷ q ≫ M.actCod) ≫ r := by
              rw [hdi]; bicategory
          _ = (α_ p X q).hom ≫ p ◁ (i ▷ q ≫ M.actCod) ≫ M.actDom ≫ r := by
              rw [M.middle_assoc]; bicategory
          _ = _ := by
              rw [← hci, Bicategory.whiskerLeft_comp, Category.assoc] }
  exact ⟨N, ⟨i, hdi, hci⟩, ⟨r, hdr.symm, hcr.symm⟩, MonadBimod.Hom.ext hir,
    MonadBimod.Hom.ext hri⟩

/-- The hom categories of the idempotent completion split idempotents. -/
theorem isIdempotentComplete_hom_separableMonad
    [∀ a b : B, CategoryTheory.IsIdempotentComplete (a ⟶ b)] (P Q : SeparableMonad B) :
    CategoryTheory.IsIdempotentComplete (P ⟶ Q) :=
  isIdempotentComplete_monadBimod P.p Q.p

end FurtherTheory.DeloopingInclusion
