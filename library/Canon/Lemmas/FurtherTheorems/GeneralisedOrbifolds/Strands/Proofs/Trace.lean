/-
Partial traces of bimodules with crossings as loops of strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Loop
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Triple
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.CanonicalStructure

/-!
# Partial traces in `C_A`

The partial trace of a morphism of `C_A` is the loop of its coupon of strands, with the square of
`ψ` on the region inside and its inverse on the region outside.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.loopLeft_fst`: partial traces in `C_A`.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y Z : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  rightRigidCategory

/-- Strands that are closed by morphisms of `C_A` beside another are so in `C`. -/
theorem actLeft_closed_fst {W : D.CrossingObject} {a : 𝟙_ D.CrossingObject ⟶ W ⊗ X}
    {a' : D.A ⟶ W.X ⊗ X.X} (ha : a.1 = a' ≫ pairProj W X) {e : W ⊗ X ⟶ 𝟙_ D.CrossingObject}
    {e' : W.X ⊗ X.X ⟶ D.A} (he : pairProj W X ≫ e.1 = e') (F : X ⊗ Y ⟶ X ⊗ Z) :
    Y.bimodule.actLeft ≫ Subtype.val ((λ_ Y).inv ≫ a ▷ Y ≫ (α_ W X Y).hom ≫ W ◁ F ≫
        (α_ W X Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom) =
      a' ▷ Y.X ≫ (α_ W.X X.X Y.X).hom ≫ W.X ◁ strandCoupon F ≫ (α_ W.X X.X Z.X).inv ≫
        e' ▷ Z.X ≫ Z.bimodule.actLeft := by
  have h1 : ∀ G : Y ⟶ Z, Y.bimodule.actLeft ≫ G.1 =
      pairProj D.unitObject Y ≫ Subtype.val ((λ_ Y).hom ≫ G) := fun G => by
    rw [comp_fst]
    exact ((congrArg (· ≫ G.1) (pairProj_leftUnitor Y)).symm.trans (Category.assoc _ _ _))
  have h2 : pairProj D.unitObject Y ≫ Subtype.val (a ▷ Y) = a' ▷ Y.X ≫ tripleProj W X Y :=
    (pairProj_whiskerRight a Y).trans ((congrArg (· ▷ Y.X ≫ pairProj (W ⊗ X) Y) ha).trans
      ((congrArg (· ≫ pairProj (W ⊗ X) Y) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)))
  have h3 : tripleProj W X Z ≫ Subtype.val (e ▷ Z) = e' ▷ Z.X ≫ pairProj D.unitObject Z :=
    (Category.assoc _ _ _).trans ((congrArg (pairProj W X ▷ Z.X ≫ ·)
      (pairProj_whiskerRight e Z)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pairProj D.unitObject Z) ((comp_whiskerRight _ _ _).symm.trans
          (congrArg (· ▷ Z.X) he)))))
  have h4 := tripleProj_whiskerLeft W F
  have h5 : a ▷ Y ≫ (α_ W X Y).hom ≫ W ◁ F ≫ (α_ W X Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom =
      a ▷ Y ≫ ((α_ W X Y).hom ≫ W ◁ F ≫ (α_ W X Z).inv) ≫ e ▷ Z ≫ (λ_ Z).hom := by simp
  rw [h1, Iso.hom_inv_id_assoc, h5]
  generalize (α_ W X Y).hom ≫ W ◁ F ≫ (α_ W X Z).inv = M at h4 ⊢
  have key : ∀ {V₁ V₂ V₃ V₄ V₅ V₆ V₇ V₈ V₉ : C} {p : V₁ ⟶ V₂} {A : V₂ ⟶ V₃} {B : V₃ ⟶ V₄}
      {E : V₄ ⟶ V₅} {G : V₅ ⟶ V₆} {q : V₁ ⟶ V₇} {t : V₇ ⟶ V₃} {r : V₇ ⟶ V₈} {t' : V₈ ⟶ V₄}
      {s : V₈ ⟶ V₉} {p' : V₉ ⟶ V₅} {o : V₉ ⟶ V₆}, p ≫ A = q ≫ t → t ≫ B = r ≫ t' →
        t' ≫ E = s ≫ p' → p' ≫ G = o → p ≫ A ≫ B ≫ E ≫ G = q ≫ r ≫ s ≫ o := by
    intro V₁ V₂ V₃ V₄ V₅ V₆ V₇ V₈ V₉ p A B E G q t r t' s p' o k₁ k₂ k₃ k₄
    subst k₄
    rw [reassoc_of% k₁, reassoc_of% k₂, reassoc_of% k₃]
  rw [comp_fst, comp_fst, comp_fst]
  refine (key (r := (α_ W.X X.X Y.X).hom ≫ W.X ◁ strandCoupon F ≫ (α_ W.X X.X Z.X).inv) h2
    (h4.trans (by simp only [Category.assoc])) h3 (pairProj_leftUnitor Z)).trans ?_
  simp only [Category.assoc]
  rfl

omit [IsIdempotentComplete C] in
variable (X) in
/-- The twisted cup read at the unit. -/
theorem one_cupRight : η[D.A] ≫ X.cupRight = TensorCat.coevaluationTwisted θ X.X ≫
    (X.Xᘁ : C) ◁ (X.rightWeight.inv ≫ X.leftWeight.hom) := by
  unfold cupRight
  generalize hu : η[D.A] ≫ D.psi.inv = u
  rw [reassoc_of% hu]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ u ≫ TensorCat.coevaluationTwisted θ X.X ▷ D.A) ⊗≫
        (X.Xᘁ : C) ◁ (X.bimodule.actRight ≫ X.leftWeight.hom) := by
      change _ ≫ _ ≫ _ ⊗≫ (X.Xᘁ : C) ◁ (X.bimodule.actRight ≫ X.leftWeight.hom) = _
      monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ X.X ⊗≫
        (X.Xᘁ : C) ◁ (((ρ_ X.X).inv ≫ X.X ◁ u ≫ X.bimodule.actRight) ≫ X.leftWeight.hom) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      subst hu
      change _ = _ ≫ (X.Xᘁ : C) ◁ (actRightBy X.bimodule.actRight D.psi.inv ≫ X.leftWeight.hom)
      simp [actRightBy, monoidalComp]

omit [IsIdempotentComplete C] in
variable (X Z) in
/-- The cap acting on another strand. -/
theorem capLeft_actLeft : X.capLeft ▷ Z.X ≫ Z.bimodule.actLeft =
    (α_ _ _ _).hom ≫ (X.Xᘁ : C) ◁ (X.leftWeight.hom ▷ Z.X ≫
      contraction X.bimodule.actRight Z.bimodule.actLeft ≫ X.X ◁ Z.leftWeight.inv) ≫
        (α_ _ _ _).inv ≫ ε_ X.X (X.Xᘁ : C) ▷ Z.X ≫ (λ_ Z.X).hom := by
  have h1 : D.psi.inv ▷ Z.X ≫ Z.bimodule.actLeft = Z.bimodule.actLeft ≫ Z.leftWeight.inv :=
    (actLeft_comp_actLeftBy Z.bimodule.mul_actLeft D.isCentralEnd_psi_inv.mul_right).symm
  rw [capLeft_eq_capLine, capLine, ← coRight_contraction]
  calc
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (X.leftWeight.hom ≫ coRight X.bimodule.actRight) ▷ Z.X ⊗≫
        ε_ X.X (X.Xᘁ : C) ▷ (D.A ⊗ Z.X) ⊗≫ D.psi.inv ▷ Z.X ≫ Z.bimodule.actLeft := by monoidal
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (X.leftWeight.hom ≫ coRight X.bimodule.actRight) ▷ Z.X ⊗≫
        (ε_ X.X (X.Xᘁ : C) ▷ (D.A ⊗ Z.X) ≫
          𝟙_ C ◁ (Z.bimodule.actLeft ≫ Z.leftWeight.inv)) ⊗≫ 𝟙 _ := by
      rw [h1]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **Partial traces in `C_A`** are loops of strands, with `ψ²` inside and `ψ⁻²` outside. -/
theorem loopLeft_fst [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (F : X ⊗ Y ⟶ X ⊗ Z) :
    Subtype.val (loopLeft (orbifoldTwist D) F) =
      loopLeft θ ((X.leftWeight.hom ≫ X.leftWeight.hom) ▷ Y.X ≫ strandCoupon F) ≫
        Z.leftWeight.inv ≫ Z.leftWeight.inv := by
  have h := actLeft_closed_fst (coevaluationTwisted_fst hD X) (map_evaluation X) F
  have h1 : Subtype.val (loopLeft (orbifoldTwist D) F) =
      loopLeft θ ((X.rightWeight.inv ≫ X.leftWeight.hom) ▷ Y.X ≫ strandCoupon F ≫
        X.leftWeight.hom ▷ Z.X ≫ contraction X.bimodule.actRight Z.bimodule.actLeft ≫
          X.X ◁ Z.leftWeight.inv) := by
    have h' := congrArg (fun z => (λ_ Y.X).inv ≫ η[D.A] ▷ Y.X ≫ z) h
    simp only [reassoc_of% Y.bimodule.one_actLeft, Iso.inv_hom_id_assoc] at h'
    refine h'.trans ?_
    change (λ_ Y.X).inv ≫ η[D.A] ▷ Y.X ≫ X.cupRight ▷ Y.X ≫ (α_ (X.Xᘁ : C) X.X Y.X).hom ≫
      (X.Xᘁ : C) ◁ strandCoupon F ≫ (α_ (X.Xᘁ : C) X.X Z.X).inv ≫ X.capLeft ▷ Z.X ≫
        Z.bimodule.actLeft = _
    rw [capLeft_actLeft, ← comp_whiskerRight_assoc, one_cupRight]
    simp only [loopLeft]
    monoidal
  have hc := D.isCentralEnd_psi_inv
  have h2 : X.leftWeight.hom ▷ Z.X ≫ contraction X.bimodule.actRight Z.bimodule.actLeft =
      contraction X.bimodule.actRight Z.bimodule.actLeft ≫ X.leftWeight.hom ▷ Z.X :=
    whiskerRight_comp_contraction D (actLeftBy_actRight X.bimodule.actLeft_actRight _)
  have h3 : strandCoupon F ≫ X.rightWeight.inv ▷ Z.X = strandCoupon F ≫ X.X ◁ Z.leftWeight.inv := by
    have e := contraction_actRightBy X.bimodule.actRight_mul Z.bimodule.mul_actLeft hc
    rw [← strandCoupon_contraction F, Category.assoc, Category.assoc]
    exact congrArg (strandCoupon F ≫ ·) e
  have h4 : X.leftWeight.hom ≫ X.rightWeight.inv = X.rightWeight.inv ≫ X.leftWeight.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact X.psi_comm_left D.psi.hom
  have hθ := D.isRibbon
  rw [h1, reassoc_of% h2, strandCoupon_contraction_assoc]
  calc
    _ = loopLeft θ (((X.rightWeight.inv ≫ X.leftWeight.hom) ▷ Y.X ≫ strandCoupon F) ≫
          X.leftWeight.hom ▷ Z.X) ≫ Z.leftWeight.inv := by
      rw [← loopLeft_comp_whiskerLeft]; simp only [Category.assoc]
    _ = loopLeft θ (X.rightWeight.inv ▷ Y.X ≫
          (X.leftWeight.hom ≫ X.leftWeight.hom) ▷ Y.X ≫ strandCoupon F) ≫ Z.leftWeight.inv := by
      rw [← loopLeft_cyclic hθ, ← comp_whiskerRight_assoc, reassoc_of% h4,
        comp_whiskerRight_assoc]
    _ = _ := by
      rw [loopLeft_cyclic hθ, Category.assoc, h3, ← Category.assoc, loopLeft_comp_whiskerLeft,
        Category.assoc]

end FurtherTheorems.GeneralisedOrbifolds

end
