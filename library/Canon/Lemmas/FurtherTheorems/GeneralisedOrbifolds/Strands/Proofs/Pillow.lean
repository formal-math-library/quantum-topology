/-
Two opposite vertices with strands around a vertex of a triangulation.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Label
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Trace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.SheetCancel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PeelTrace

/-!
# The pillow with strands

Two opposite points, in which lines `T` with strands of an object of `C_A` meet, are joined by two
lines.  Closed up along the first of them, they are the partial trace in `C_A` of the composite of
their coupons.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.loopLeft_dressed_vertexAt`: the pillow for vertices.
* `FurtherTheorems.GeneralisedOrbifolds.loopLeft_strandLabel`: the pillow for the labels of points.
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
  {D : SpecialOrbifoldDatum k θ} {X Y Z X' Y' X'' Y'' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  rightRigidCategory

/-- Coupons of strands compose as the morphisms do. -/
@[reassoc]
theorem strandCoupon_comp (f : X ⊗ Y ⟶ X' ⊗ Y') (g : X' ⊗ Y' ⟶ X'' ⊗ Y'') :
    strandCoupon f ≫ strandCoupon g = strandCoupon (f ≫ g) := by
  simp only [strandCoupon, Category.assoc, pairIncl_proj_assoc, comp_fst_assoc]

/-- **Two opposite vertices with strands**: the strand between them closes up. -/
theorem dressed_vertexAt (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') (g : X' ⊗ Y' ⟶ X'' ⊗ Y'') :
    dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev) ≫
        dressed (Y'.sigmaBar i.rev) (strandCoupon g) (vertexAt D i.rev) (Y''.sigma i) =
      dressed (Y.sigmaBar i) (strandCoupon (f ≫ g))
        (contraction (D.actAt i) D.bimodule.actLeft) (Y''.sigma i) := by
  have h1 : vertexAt D i ≫ vertexAt D i.rev = contraction (D.actAt i) D.bimodule.actLeft := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact D.vertexBar_vertex
    · exact D.vertex_vertexBar
  have h2 := contraction_natural (strandCoupon_right f) (vertexAt_left D i).symm
  rw [contraction_actFirstLeft, contraction_actSecondRight, contraction_actFirstLeft,
    contraction_actSecondRight] at h2
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ vertexAt D i) ⊗≫
        X'.X ◁ (Y'.sigma i.rev ≫ Y'.sigmaBar i.rev) ▷ D.T ⊗≫
          (strandCoupon g ⊗ₘ vertexAt D i.rev) ⊗≫ X''.X ◁ Y''.sigma i ▷ D.T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫ ((strandCoupon f ⊗ₘ vertexAt D i) ≫
        (α_ (X'.X ⊗ Y'.X) D.T D.T).inv ≫ ((α_ X'.X Y'.X D.T).hom ≫ X'.X ◁ Y'.below ≫
          (α_ X'.X Y'.X D.T).inv) ▷ D.T ≫ (α_ (X'.X ⊗ Y'.X) D.T D.T).hom) ⊗≫
          (strandCoupon g ⊗ₘ vertexAt D i.rev) ⊗≫ X''.X ◁ Y''.sigma i ▷ D.T ⊗≫ 𝟙 _ := by
      rw [Y'.sigma_sigmaBar]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (Y.sigmaBar i ≫ Y.below) ▷ D.T ⊗≫ ((strandCoupon f ⊗ₘ vertexAt D i) ≫
          (strandCoupon g ⊗ₘ vertexAt D i.rev)) ⊗≫ X''.X ◁ Y''.sigma i ▷ D.T ⊗≫ 𝟙 _ := by
      rw [h2]; monoidal
    _ = _ := by
      rw [Y.sigmaBar_below, MonoidalCategory.tensorHom_comp_tensorHom, h1, strandCoupon_comp]

omit [IsIdempotentComplete C] in
/-- The contraction of two lines opens as a strand crosses back between them. -/
theorem dressed_contraction (i : Fin 2) (h : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X) :
    dressed (Y.sigmaBar i) h (contraction (D.actAt i) D.bimodule.actLeft) (Y'.sigma i) =
      𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫ h ▷ (D.T ⊗ D.T) ⊗≫ X'.X ◁ Y'.sigma i ▷ D.T ⊗≫
        (X'.X ⊗ D.T) ◁ Y'.below := by
  have e := whiskerRight_contraction_below (Y'.isCrossing_sigma i).right.symm
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫ h ▷ (D.T ⊗ D.T) ⊗≫
        X'.X ◁ ((α_ Y'.X D.T D.T).hom ≫ Y'.X ◁ contraction (D.actAt i) D.bimodule.actLeft ≫
          (α_ Y'.X D.T D.T).inv ≫ Y'.sigma i ▷ D.T ≫ (α_ D.T Y'.X D.T).hom) ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = _ := by rw [← e]; monoidal

omit [Preadditive C] [MonoidalPreadditive C] [IsIdempotentComplete C] in
/-- The loop of a line with a strand, around a coupon of this strand and another. -/
theorem loopLeft_dressed (hθ : TensorCat.IsRibbon θ) {A T M N R : C} {p : A ⟶ A} {w : T ⟶ T}
    {b : T ⊗ M ⟶ M ⊗ T} {h : A ⊗ M ⟶ A ⊗ N} {s : N ⊗ T ⟶ T ⊗ N} {q : N ⊗ R ⟶ N ⊗ R} :
    loopLeft θ ((p ⊗ₘ w) ▷ (M ⊗ R) ⊗≫ A ◁ b ▷ R ⊗≫ h ▷ (T ⊗ R) ⊗≫ A ◁ s ▷ R ⊗≫ (A ⊗ T) ◁ q) =
      loopLeft θ (w ▷ M ≫ b ≫ loopLeft θ (p ▷ M ≫ h) ▷ T ≫ s) ▷ R ≫ q := by
  rw [loopLeft_tensor hθ]
  have e : (α_ A T (M ⊗ R)).inv ≫ ((p ⊗ₘ w) ▷ (M ⊗ R) ⊗≫ A ◁ b ▷ R ⊗≫ h ▷ (T ⊗ R) ⊗≫
        A ◁ s ▷ R ⊗≫ (A ⊗ T) ◁ q) ≫ (α_ A T (N ⊗ R)).hom =
      A ◁ (w ▷ (M ⊗ R) ⊗≫ b ▷ R ⊗≫ 𝟙 (M ⊗ (T ⊗ R))) ≫ ((α_ A M (T ⊗ R)).inv ≫
        (p ▷ M ≫ h) ▷ (T ⊗ R) ≫ (α_ A N (T ⊗ R)).hom) ≫
          A ◁ (𝟙 (N ⊗ (T ⊗ R)) ⊗≫ s ▷ R ⊗≫ T ◁ q) := by
    rw [MonoidalCategory.tensorHom_def']
    calc
      _ = 𝟙 _ ⊗≫ A ◁ w ▷ (M ⊗ R) ⊗≫ (p ▷ (T ⊗ M) ≫ A ◁ b) ▷ R ⊗≫ h ▷ (T ⊗ R) ⊗≫
          A ◁ s ▷ R ⊗≫ (A ⊗ T) ◁ q ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [e, whiskerLeft_comp_loopLeft, loopLeft_comp_whiskerLeft, loopLeft_whiskerRight]
  generalize loopLeft θ (p ▷ M ≫ h) = L
  rw [← loopLeft_whiskerRight, ← loopLeft_comp_whiskerLeft]
  congr 1
  monoidal

/-- **The pillow with strands**: two opposite vertices with strands, with `ψ²` on the regions
between them, closed up along the first of their common lines, are the trace of the coupons in
`C_A`. -/
theorem loopLeft_dressed_vertexAt [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') (g : X' ⊗ Y' ⟶ X ⊗ Z) :
    loopLeft θ (((X.leftWeight.hom ≫ X.leftWeight.hom) ⊗ₘ D.weightAt i.rev) ▷ (Y.X ⊗ D.T) ≫
        dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev) ≫
          dressed (Y'.sigmaBar i.rev) (strandCoupon g) (vertexAt D i.rev) (Z.sigma i)) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • ((Y.leftWeight.hom ≫ Y.leftWeight.hom ≫
        Subtype.val (loopLeft (orbifoldTwist D) (f ≫ g))) ▷ D.T ≫ Z.below) := by
  have hs := Z.isCrossing_sigma i
  have hL : Z.leftWeight.hom ▷ D.T ≫ Z.sigma i = Z.sigma i ≫ D.leftWeight.hom ▷ Z.X := by
    have h := actLeftBy_naturality hs.left.symm D.psi.hom
    rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at h
  have ht : loopLeft θ ((X.leftWeight.hom ≫ X.leftWeight.hom) ▷ Y.X ≫ strandCoupon (f ≫ g)) =
      Subtype.val (loopLeft (orbifoldTwist D) (f ≫ g)) ≫ Z.leftWeight.hom ≫ Z.leftWeight.hom := by
    rw [loopLeft_fst hD]; simp
  have hw : D.weightLeft ▷ Y.X ≫ Y.above i = Y.above i ≫ D.weightLeft ▷ Y.X :=
    whiskerRight_comp_contraction D (by
      rw [show D.weightLeft = D.leftWeight.hom ≫ D.leftWeight.hom from rfl, comp_whiskerRight,
        Category.assoc, D.actAt_leftWeight, reassoc_of% D.actAt_leftWeight])
  have hψ : actLeftBy Y.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) =
      Y.leftWeight.hom ≫ Y.leftWeight.hom :=
    (actLeftBy_comp Y.bimodule.mul_actLeft _ D.psi_mul_right).symm
  rw [dressed_vertexAt, dressed_contraction]
  generalize loopLeft (orbifoldTwist D) (f ≫ g) = t at ht ⊢
  calc
    _ = loopLeft θ (((X.leftWeight.hom ≫ X.leftWeight.hom) ⊗ₘ D.weightAt i.rev) ▷ (Y.X ⊗ D.T) ⊗≫
          X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫ strandCoupon (f ≫ g) ▷ (D.T ⊗ D.T) ⊗≫
            X.X ◁ Z.sigma i ▷ D.T ⊗≫ (X.X ⊗ D.T) ◁ Z.below) := by
      congr 1; monoidal
    _ = loopLeft θ (((D.weightAt i.rev ≫ D.weightLeft) ▷ Y.X ≫
          contraction (D.actAt i) Y.bimodule.actLeft) ≫ D.T ◁ t.1) ▷ D.T ≫ Z.below := by
      rw [loopLeft_dressed D.isRibbon, ht]
      congr 3
      rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        Category.assoc, hL, reassoc_of% hL, ← comp_whiskerRight, reassoc_of% sigma_naturality t i,
        reassoc_of% Y.sigmaBar_sigma i, whisker_exchange,
        show D.leftWeight.hom ≫ D.leftWeight.hom = D.weightLeft from rfl, ← reassoc_of% hw,
        Category.assoc]
    _ = _ := by
      rw [loopLeft_comp_whiskerLeft, loopLeft_sheet, hψ, Linear.smul_comp,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Category.assoc]

/-- **The pillow with strands**, for the labels of its points. -/
theorem loopLeft_strandLabel [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') (g : X' ⊗ Y' ⟶ X ⊗ Z) :
    loopLeft θ (((X.leftWeight.hom ≫ X.leftWeight.hom) ⊗ₘ D.weightAt i.rev) ▷ (Y.X ⊗ D.T) ≫
        strandLabel i f ≫ (X'.X ⊗ D.T) ◁ (Y'.leftWeight.hom ≫ Y'.leftWeight.hom) ▷ D.T ≫
          strandLabel i.rev g) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
        (Subtype.val (loopLeft (orbifoldTwist D) (f ≫ g)) ▷ D.T ≫ Z.below) := by
  have h := loopLeft_dressed_vertexAt hD i f g
  have e : strandLabel i f ≫ (X'.X ⊗ D.T) ◁ (Y'.leftWeight.hom ≫ Y'.leftWeight.hom) ▷ D.T ≫
      strandLabel i.rev g = (X.X ⊗ D.T) ◁ Y.leftWeight.inv ▷ D.T ≫
        (dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev) ≫
          dressed (Y'.sigmaBar i.rev) (strandCoupon g) (vertexAt D i.rev) (Z.sigma i)) ≫
            (X.X ⊗ D.T) ◁ Z.leftWeight.inv ▷ D.T := by
    have e' : (X'.X ⊗ D.T) ◁ Y'.leftWeight.inv ▷ D.T ≫
        (X'.X ⊗ D.T) ◁ (Y'.leftWeight.hom ≫ Y'.leftWeight.hom) ▷ D.T ≫
          (X'.X ⊗ D.T) ◁ Y'.leftWeight.inv ▷ D.T = 𝟙 _ := by
      simp only [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
      simp
    simp only [strandLabel]
    rw [dressed_tau, dressed_tau, Fin.rev_rev]
    simp only [Category.assoc]
    rw [dressed_sheetWeight, reassoc_of% sheetWeight_dressed i,
      reassoc_of% sheetWeight_dressed i.rev, reassoc_of% dressed_sheetWeight i.rev,
      reassoc_of% e']
  have hb : Z.below ≫ Z.leftWeight.inv ▷ D.T = Z.leftWeight.inv ▷ D.T ≫ Z.below :=
    (whiskerRight_comp_contraction D (actLeftBy_actRight Z.bimodule.actLeft_actRight _)).symm
  rw [e, ← whisker_exchange_assoc, whiskerLeft_comp_loopLeft, ← Category.assoc (_ ▷ _),
    loopLeft_comp_whiskerLeft, h]
  generalize loopLeft (orbifoldTwist D) (f ≫ g) = t
  have ht : t.1 ≫ Z.leftWeight.inv = Y.leftWeight.inv ≫ t.1 :=
    (actLeftBy_naturality t.2.1 _).symm
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, hb, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  congr 3
  simp [ht]

end FurtherTheorems.GeneralisedOrbifolds

end
