/-
Slides of strands of `C_A` past the vertices, for both signs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Braiding
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Slides
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Triple

/-!
# Slides of strands past the vertices, for both signs

The slides of the strands of `C_A` past the vertex that the contraction on the sheet `i` enters, in
a form that names the sheet, and those of the coupons of strands past a line that is crossed back.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.sigma_vertexAt`, `sigmaBar_vertexAt`: the slides between the
  sheets.
* `FurtherTheorems.GeneralisedOrbifolds.sigma_vertexAt_same`, `sigmaBar_vertexAt_same`: the slides
  onto one sheet.
* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_sigmaBar`: coupons and crossings back.
* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_crossLeftwards`, `crossLeftwards_strandCoupon`:
  the braiding.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

section Slides

variable (X : D.CrossingObject) (i : Fin 2)

/-- The slide between the sheets. -/
theorem sigma_vertexAt :
    dblCross (X.sigma i.rev) (X.sigma i) ≫ vertexAt D i.rev ▷ X.X =
      X.X ◁ vertexAt D i.rev ≫ dblCross (X.sigma i) (X.sigma i.rev) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact X.sigma_dblCross_snd
  · exact vertexBar_slide_snd X

/-- The slide between the sheets, back. -/
theorem sigmaBar_vertexAt :
    vertexAt D i ▷ X.X ≫ crossPair (X.sigmaBar i.rev) (X.sigmaBar i) =
      crossPair (X.sigmaBar i) (X.sigmaBar i.rev) ≫ X.X ◁ vertexAt D i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h₀ : contraction (D.actAt 0) D.bimodule.actLeft ▷ X.X ≫
        crossPair (X.sigmaBar 0) (X.sigmaBar 1) = crossPair (X.sigmaBar 0) (X.sigmaBar 1) :=
      contraction_whiskerRight_crossPair (X.above_sigmaBar 0) (X.isCrossingBar_sigmaBar 1).left
    have h₁ : crossPair (X.sigmaBar 1) (X.sigmaBar 0) ≫
        X.X ◁ contraction (D.actAt 1) D.bimodule.actLeft =
          crossPair (X.sigmaBar 1) (X.sigmaBar 0) :=
      crossPair_whiskerLeft_contraction (X.isCrossingBar_sigmaBar 1).right (X.sigmaBar_below 0)
    have h := congrArg (fun z => D.vertexBar ▷ X.X ≫ z ≫ X.X ◁ D.vertexBar) X.sigmaBar_slide_snd
    simp only [Category.assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
      D.vertex_vertexBar, D.vertexBar_vertex, h₁, reassoc_of% h₀] at h
    exact h.symm
  · exact X.sigmaBar_slide_snd

/-- The slide onto one sheet. -/
theorem sigma_vertexAt_same :
    dblCross (X.sigma i) (X.sigma i) ≫ vertexAt D i ▷ X.X = X.X ◁ vertexAt D i ≫
      dblCross (X.sigma i) (crossLeftwards (decide (i = 0)) D.T X.X).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact slide_first X
  · exact slide_second X

/-- The slide onto one sheet, back. -/
theorem sigmaBar_vertexAt_same :
    vertexAt D i.rev ▷ X.X ≫ crossPair (X.sigmaBar i) (X.sigmaBar i) =
      crossPair (X.sigmaBar i) (crossLeftwards (decide (i = 0)) D.T X.X).inv ≫
        X.X ◁ vertexAt D i.rev := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact X.sigmaBar_slide_fst
  · exact vertexBar_slideBar_third X

/-- A strand crosses the second of two lines below the vertex. -/
theorem sigma_vertexAt_back :
    𝟙 (D.T ⊗ (X.X ⊗ D.T)) ⊗≫ D.T ◁ X.sigma i ⊗≫ vertexAt D i.rev ▷ X.X ⊗≫
        𝟙 (D.T ⊗ (D.T ⊗ X.X)) =
      𝟙 (D.T ⊗ (X.X ⊗ D.T)) ⊗≫ X.sigmaBar i.rev ▷ D.T ⊗≫ X.X ◁ vertexAt D i.rev ⊗≫
        X.sigma i ▷ D.T ⊗≫ D.T ◁ X.sigma i.rev ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ X.X)) := by
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ X.sigma i ⊗≫
        (contraction (D.actAt i.rev) D.bimodule.actLeft ≫ vertexAt D i.rev) ▷ X.X ⊗≫ 𝟙 _ := by
      rw [contraction_vertexAt]
    _ = 𝟙 _ ⊗≫ (α_ D.T X.X D.T).inv ≫ ((α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma i ≫
        (α_ D.T D.T X.X).inv ≫ contraction (D.actAt i.rev) D.bimodule.actLeft ▷ X.X ≫
          (α_ D.T D.T X.X).hom) ⊗≫ vertexAt D i.rev ▷ X.X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X.sigmaBar i.rev ≫ X.sigma i.rev) ▷ D.T ⊗≫ D.T ◁ X.sigma i ⊗≫
        vertexAt D i.rev ▷ X.X ⊗≫ 𝟙 _ := by
      rw [← above_sigma_pass, X.sigmaBar_sigma]; monoidal
    _ = 𝟙 _ ⊗≫ X.sigmaBar i.rev ▷ D.T ⊗≫
        (dblCross (X.sigma i.rev) (X.sigma i) ≫ vertexAt D i.rev ▷ X.X) ⊗≫ 𝟙 _ := by
      simp only [dblCross]; monoidal
    _ = _ := by rw [sigma_vertexAt]; simp only [dblCross]; monoidal

/-- A strand crosses the second of two lines back above the vertex. -/
theorem vertexAt_sigmaBar_back :
    𝟙 (D.T ⊗ (D.T ⊗ X.X)) ⊗≫ vertexAt D i ▷ X.X ⊗≫ D.T ◁ X.sigmaBar i ⊗≫
        𝟙 (D.T ⊗ (X.X ⊗ D.T)) =
      𝟙 (D.T ⊗ (D.T ⊗ X.X)) ⊗≫ D.T ◁ X.sigmaBar i.rev ⊗≫ X.sigmaBar i ▷ D.T ⊗≫
        X.X ◁ vertexAt D i ⊗≫ X.sigma i.rev ▷ D.T ⊗≫ 𝟙 (D.T ⊗ (X.X ⊗ D.T)) := by
  have e : (α_ D.T D.T X.X).inv ≫ contraction (D.actAt i.rev) D.bimodule.actLeft ▷ X.X ≫
      (α_ D.T D.T X.X).hom ≫ D.T ◁ X.sigmaBar i =
        D.T ◁ X.sigmaBar i ≫ (α_ D.T X.X D.T).inv ≫ X.above i.rev ▷ D.T ≫ (α_ D.T X.X D.T).hom := by
    have h := contraction_natural (f := 𝟙 D.T) (r := D.actAt i.rev) (r' := D.actAt i.rev) (by simp)
      (X.isCrossingBar_sigmaBar i).left.symm
    simpa only [id_tensorHom, contraction_actFirstLeft, Category.assoc] using h.symm
  have hv : vertexAt D i ≫ contraction (D.actAt i.rev) D.bimodule.actLeft = vertexAt D i := by
    simpa only [Fin.rev_rev] using vertexAt_contraction D i.rev
  symm
  calc
    _ = 𝟙 _ ⊗≫ (crossPair (X.sigmaBar i) (X.sigmaBar i.rev) ≫ X.X ◁ vertexAt D i) ⊗≫
        X.sigma i.rev ▷ D.T ⊗≫ 𝟙 _ := by simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ vertexAt D i ▷ X.X ⊗≫ (D.T ◁ X.sigmaBar i ≫ (α_ D.T X.X D.T).inv ≫
        (X.sigmaBar i.rev ≫ X.sigma i.rev) ▷ D.T ≫ (α_ D.T X.X D.T).hom) ⊗≫ 𝟙 _ := by
      rw [← sigmaBar_vertexAt]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ (vertexAt D i ≫ contraction (D.actAt i.rev) D.bimodule.actLeft) ▷ X.X ⊗≫
        D.T ◁ X.sigmaBar i ⊗≫ 𝟙 _ := by
      rw [X.sigmaBar_sigma, ← e]; monoidal
    _ = _ := by rw [hv]

end Slides

section Coupons

variable [IsIdempotentComplete C] {X Y X' Y' : D.CrossingObject}

/-- The inclusion of a product and the crossings back. -/
theorem pairIncl_sigmaBar (X Y : D.CrossingObject) (i : Fin 2) :
    D.T ◁ pairIncl X Y ≫ crossPairBar (X.sigmaBar i) (Y.sigmaBar i) =
      (pairObject X Y).sigmaBar i ≫ pairIncl X Y ▷ D.T := by
  have h : D.T ◁ contraction X.bimodule.actRight Y.bimodule.actLeft ≫ pairSigmaBar X Y i =
      pairSigmaBar X Y i :=
    contraction_whiskerLeft_crossPairBar (X.isCrossingBar_sigmaBar i).right (Y.above_sigmaBar i)
  have h' : pairSigmaBar X Y i ≫ contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T =
      pairSigmaBar X Y i :=
    crossPairBar_contraction_whiskerRight (X.sigmaBar_below i) (Y.isCrossingBar_sigmaBar i).left
  rw [← cancel_epi (D.T ◁ pairProj X Y), reassoc_of% pairProj_sigmaBar X Y i,
    ← comp_whiskerRight, ← whiskerLeft_comp_assoc, pairProj_incl, h, h']

/-- A coupon of strands slides past a line that both strands cross back. -/
theorem strandCoupon_sigmaBar (f : pairObject X Y ⟶ pairObject X' Y') (i : Fin 2) :
    D.T ◁ strandCoupon f ≫ crossPairBar (X'.sigmaBar i) (Y'.sigmaBar i) =
      crossPairBar (X.sigmaBar i) (Y.sigmaBar i) ≫ strandCoupon f ▷ D.T := by
  simp only [strandCoupon, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [pairIncl_sigmaBar, ← reassoc_of% sigmaBar_naturality f i, reassoc_of% pairProj_sigmaBar X Y i]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable (X Y) (i : Fin 2)

/-- The braiding of two strands and crossings onto the two sheets. -/
theorem strandCoupon_crossLeftwards :
    strandCoupon (crossLeftwards (decide (i = 0)) X Y).inv ▷ D.T ≫
        crossPair (Y.sigma i) (X.sigma i.rev) =
      crossPair (X.sigma i.rev) (Y.sigma i) ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) X.X Y.X).inv := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact strandCoupon_braiding X Y
  · exact strandCoupon_braiding_inv Y X

/-- The braiding of two strands and crossings back from the two sheets. -/
theorem crossLeftwards_strandCoupon :
    D.T ◁ (crossLeftwards (decide (i = 0)) X.X Y.X).hom ≫
        crossPairBar (X.sigmaBar i.rev) (Y.sigmaBar i) =
      crossPairBar (Y.sigmaBar i) (X.sigmaBar i.rev) ≫
        strandCoupon (crossLeftwards (decide (i = 0)) X Y).hom ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have e : strandCoupon (pairBraiding X Y).hom ≫ strandCoupon (pairBraiding X Y).inv =
        contraction X.bimodule.actRight Y.bimodule.actLeft := by
      have h : (pairBraiding X Y).hom.1 ≫ (pairBraiding X Y).inv.1 = 𝟙 _ :=
        congrArg Subtype.val (pairBraiding X Y).hom_inv_id
      simp only [strandCoupon, Category.assoc]
      rw [pairIncl_proj_assoc, reassoc_of% h, pairProj_incl]
    have h' : crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T =
          crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) :=
      crossPairBar_contraction_whiskerRight (X.sigmaBar_below 1) (Y.isCrossingBar_sigmaBar 0).left
    have h := congrArg (fun z => D.T ◁ (β_ X.X Y.X).inv ≫ z ≫
      strandCoupon (pairBraiding X Y).inv ▷ D.T) (braiding_strandCoupon X Y)
    simp only [Category.assoc, ← comp_whiskerRight, e, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, h'] at h
    exact h
  · exact (braiding_strandCoupon Y X).symm

end Coupons

end FurtherTheorems.GeneralisedOrbifolds

end
