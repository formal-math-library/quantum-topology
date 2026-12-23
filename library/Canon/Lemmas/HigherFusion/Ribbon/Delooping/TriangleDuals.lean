import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainAdjoints

/-!
# Adjunctions in chains give duals

A chain of four steps with morphisms between its triangles that satisfy the conditions of an
adjunction gives an exact pairing of the values on its middle steps.

## Main results

* `HigherFusion.chainCells.nonempty_exactPairing_of_triangles`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion.chainCells

variable {M : Type} [SmallCategory M] [MonoidalCategory M] (W : Chain M ⦋4⦌)

/-- **An adjunction on a chain of four steps makes the values on its middle steps dual.** -/
theorem nonempty_exactPairing_of_triangles (A : tri W 3 3 4 ⟶ tri W 1 3 4)
    (B : tri W 1 2 4 ⟶ tri W 1 2 2) (C : tri W 0 1 1 ⟶ tri W 0 1 3)
    (D : tri W 0 2 3 ⟶ tri W 2 2 3) (T : tri W 0 1 2 ≅ tri W 2 3 4)
    (hA : A.app (show (1 : Fin 3) ≤ 2 by decide) = 𝟙 (W.obj (show (3 : Fin 5) ≤ 4 by decide)))
    (hB : B.app (show (0 : Fin 3) ≤ 1 by decide) = 𝟙 (W.obj (show (1 : Fin 5) ≤ 2 by decide)))
    (hC : C.app (show (0 : Fin 3) ≤ 1 by decide) = 𝟙 (W.obj (show (0 : Fin 5) ≤ 1 by decide)))
    (hD : D.app (show (1 : Fin 3) ≤ 2 by decide) = 𝟙 (W.obj (show (2 : Fin 5) ≤ 3 by decide)))
    (hu : T.inv.app (le_refl (1 : Fin 3)) ≫ 𝟙 (W.obj (le_refl (1 : Fin 5))) ≫
      C.app (show (1 : Fin 3) ≤ 2 by decide) = A.app (show (0 : Fin 3) ≤ 1 by decide))
    (hc : T.inv.app (show (0 : Fin 3) ≤ 2 by decide) ≫
        𝟙 (W.obj (show (0 : Fin 5) ≤ 2 by decide)) ≫ D.app (show (0 : Fin 3) ≤ 1 by decide) =
      B.app (show (1 : Fin 3) ≤ 2 by decide))
    (hl : T.hom.app (show (1 : Fin 3) ≤ 2 by decide) ≫
        𝟙 (W.obj (show (3 : Fin 5) ≤ 4 by decide)) ≫ A.app (show (0 : Fin 3) ≤ 2 by decide) ≫
        𝟙 (W.obj (show (1 : Fin 5) ≤ 4 by decide)) ≫ B.app (show (0 : Fin 3) ≤ 2 by decide) =
      𝟙 (W.obj (show (1 : Fin 5) ≤ 2 by decide)))
    (hr : (C.app (show (0 : Fin 3) ≤ 2 by decide) ≫
        𝟙 (W.obj (show (0 : Fin 5) ≤ 3 by decide)) ≫ D.app (show (0 : Fin 3) ≤ 2 by decide)) ≫
        𝟙 (W.obj (show (2 : Fin 5) ≤ 3 by decide)) ≫ T.inv.app (show (0 : Fin 3) ≤ 1 by decide) =
      𝟙 (W.obj (show (0 : Fin 5) ≤ 1 by decide))) :
    Nonempty (ExactPairing (W.obj (show (1 : Fin 5) ≤ 2 by decide))
      (W.obj (show (2 : Fin 5) ≤ 3 by decide))) := by
  let p : W.obj (show (0 : Fin 5) ≤ 1 by decide) ≅ W.obj (show (2 : Fin 5) ≤ 3 by decide) :=
    (Chain.eval M (show (0 : Fin 3) ≤ 1 by decide)).mapIso T
  let q : W.obj (show (3 : Fin 5) ≤ 4 by decide) ≅ W.obj (show (1 : Fin 5) ≤ 2 by decide) :=
    ((Chain.eval M (show (1 : Fin 3) ≤ 2 by decide)).mapIso T).symm
  let c := (W.unit 1).hom ≫ C.app (show (1 : Fin 3) ≤ 2 by decide) ≫
    (W.mul (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)).inv
  let d := p.inv ▷ W.obj (show (1 : Fin 5) ≤ 2 by decide) ≫
    (W.mul (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)).hom ≫
      D.app (show (0 : Fin 3) ≤ 1 by decide) ≫ (W.unit 2).inv
  have ht₁ : T.inv.app (le_refl (1 : Fin 3)) = (W.unit 3).inv ≫ (W.unit 1).hom :=
    (Iso.eq_inv_comp _).2 (T.inv.unit_app 1)
  have ht₂ : T.inv.app (show (0 : Fin 3) ≤ 2 by decide) =
      (W.mul (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide)).inv ≫
        (p.inv ⊗ₘ q.hom) ≫
          (W.mul (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)).hom :=
    (Iso.eq_inv_comp _).2 (T.inv.mul_app (show (0 : Fin 3) ≤ 1 by decide)
      (show (1 : Fin 3) ≤ 2 by decide))
  have hC₁ : C.app (show (1 : Fin 3) ≤ 2 by decide) = (W.unit 1).inv ≫ c ≫
      (W.mul (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)).hom := by
    refine Eq.symm ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Iso.inv_hom_id_assoc _ _).trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))
  have hD₀ : D.app (show (0 : Fin 3) ≤ 1 by decide) =
      (W.mul (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)).inv ≫
        p.hom ▷ _ ≫ d ≫ (W.unit 2).hom := by
    refine Eq.symm ?_
    change _ ≫ p.hom ▷ _ ≫ (p.inv ▷ _ ≫ _ ≫ _ ≫ _) ≫ _ = _
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))
  have hA₀ := hu.symm.trans ((congrArg₂ (fun x y => x ≫ 𝟙 (W.obj (le_refl (1 : Fin 5))) ≫ y)
    ht₁ hC₁).trans (unit_copy (W.unit 1) (W.unit 3) _))
  have hB₁ := hc.symm.trans
    ((congrArg₂ (fun x y => x ≫ 𝟙 (W.obj (show (0 : Fin 5) ≤ 2 by decide)) ≫ y) ht₂ hD₀).trans
      (counit_copy p q (W.mul (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide))
        (W.mul (show (2 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide)) d (W.unit 2)))
  have hA₂ := (Iso.eq_inv_comp _).2 (A.mul_app (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide))
  have hB₂ := (Iso.eq_inv_comp _).2 (B.mul_app (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide))
  have hC₂ := (Iso.eq_inv_comp _).2 (C.mul_app (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide))
  have hD₂ := (Iso.eq_inv_comp _).2 (D.mul_app (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide))
  rw [hA₀, hA] at hA₂
  rw [hB, hB₁] at hB₂
  rw [hC, hC₁] at hC₂
  rw [hD₀, hD] at hD₂
  have zl := (zigzag_left c d q (W.unit 2) (W.unit 3) _ _ _ _ _ _
    (W.left_unit (show (3 : Fin 5) ≤ 4 by decide)) (W.right_unit (show (1 : Fin 5) ≤ 2 by decide))
    (W.assoc (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)
      (show (3 : Fin 5) ≤ 4 by decide))).symm.trans
    (Eq.trans (congrArg₂ (fun x y => q.inv ≫ 𝟙 _ ≫ x ≫ 𝟙 _ ≫ y) hA₂ hB₂).symm hl)
  have zr := (zigzag_right c d p (W.unit 1) (W.unit 2) _ _ _ _ _ _
    (W.right_unit (show (0 : Fin 5) ≤ 1 by decide)) (W.left_unit (show (2 : Fin 5) ≤ 3 by decide))
    (W.assoc (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 2 by decide)
      (show (2 : Fin 5) ≤ 3 by decide))).symm.trans
    (Eq.trans (congrArg₂ (fun x y => (x ≫ 𝟙 _ ≫ y) ≫ 𝟙 _ ≫ p.inv) hC₂ hD₂).symm hr)
  rw [← Iso.eq_inv_comp, Category.comp_id] at zr
  have zr' := (cancel_mono p.inv).1 (zr.trans (Category.id_comp _).symm)
  exact ⟨{
    coevaluation' := c
    evaluation' := d
    coevaluation_evaluation' := by
      rw [Iso.inv_comp_eq, Category.comp_id] at zr'
      rw [Iso.eq_comp_inv]
      simpa only [Category.assoc] using zr'
    evaluation_coevaluation' := by
      rw [Iso.inv_comp_eq, Category.comp_id] at zl
      rw [Iso.eq_comp_inv]
      simpa only [Category.assoc] using zl }⟩

end HigherFusion.chainCells

end
