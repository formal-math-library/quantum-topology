import Canon.KacMoody.Bubble
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.KacMoody.DividedPower
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Mates of the dots on a strand

In the 2-categories of Rouquier and of Khovanov and Lauda the 1-morphism `F_i` is right dual to
`E_i`.  Dots slide through the cups and the caps of this duality.

## Main definition and results

* `Published3.Links.DotMate.adjunction`: the duality.
* `Published3.Links.DotMate.unit_comp_mate_comp_lcounit`: a circle with the mates of `m` dots on its
  downward side is the bubble with `m` dots.
-/

universe u v w w'

open CategoryTheory Bicategory PresentedBicategory

namespace Published3.Links.DotMate

open _root_.KacMoody

section Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) (x : l ⟶ l)

/-- An endomorphism slides through the unit of an adjunction and becomes its mate. -/
theorem unit_comp_conjugateEquiv : adj.unit ≫ l ◁ conjugateEquiv adj adj x = adj.unit ≫ x ▷ r := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (l ≫ r) ◁ adj.unit) ⊗≫ l ◁ r ◁ x ▷ r ⊗≫
          l ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = adj.unit ⊗≫ (adj.unit ▷ l ≫ (l ≫ r) ◁ x) ▷ r ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = adj.unit ≫ x ▷ r ⊗≫ leftZigzag adj.unit adj.counit ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

end Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- In a 2-category with Rouquier's relations `F_i` is right dual to `E_i`. -/
noncomputable def adjunction {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
    {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I) (lam : X) :
    (Presented.E i lam : (mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) R) ⟶ mk (lam + α i)) ⊣ Presented.F i lam where
  unit := Presented.unit i lam
  counit := Presented.counit i lam
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id,
      Presented.unit_eq_cell, Presented.counit_eq_cell, associator_hom_eq_cell,
      leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, Presented.E] using zigzag_mem_ideal Q hR i lam [] []
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom,
      Presented.unit_eq_cell, Presented.counit_eq_cell, associator_inv_eq_cell,
      leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell, cell_whiskerRight,
      cell_comp_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.F] using zigzag_mem_ideal' Q hR i (lam + α i) [] []

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The counterclockwise bubble with `m` dots, as a composite of 2-morphisms. -/
theorem unit_comp_dot_pow_comp_lcounit (i : I) (lam : X) (m : ℕ) :
    (Presented.unit i lam ≫ (End.of (Presented.dot i lam) ^ m) ▷ Presented.F i lam ≫
        Presented.lcounit i lam : 𝟙 (mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ 𝟙 _) = (bubblePair i lam m).2 := by
  rw [Presented.unit_eq_cell, Presented.lcounit_eq_cell, Presented.dot_eq_cell, cell_pow,
    cell_whiskerRight, cell_comp_cell, cell_comp_cell, bubblePair]
  refine cell_congr ?_
  simp [gen, wordAct, Presented.F, mul_assoc]

/-- A circle with the mates of `m` dots on its downward side is the counterclockwise bubble with `m`
dots. -/
theorem unit_comp_mate_comp_lcounit (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (i : I)
    (lam : X) (m : ℕ) :
    (Presented.unit i lam ≫ Presented.E i lam ◁ conjugateEquiv (adjunction hR i lam)
        (adjunction hR i lam) (End.of (Presented.dot i lam) ^ m) ≫ Presented.lcounit i lam :
      𝟙 (mk lam : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R) ⟶ 𝟙 _) = (bubblePair i lam m).2 := by
  rw [← unit_comp_dot_pow_comp_lcounit, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (unit_comp_conjugateEquiv (adjunction hR i lam) _)

end Published3.Links.DotMate
