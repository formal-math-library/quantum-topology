/-
A vertex of lines with crossed bent legs, and strands of `C_A` that pass it.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.CrossedLegs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.ReversedLine
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionClose

/-!
# Strands past a closed vertex

The second input and the second output of a vertex of lines are bent across each other.  A strand of
`C_A` that passes this closed vertex crosses both its lines.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.closedVertex`: a vertex with crossed bent legs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.closedVertex_slide`, `closedVertex_slideBar`: strands between
  the two lines.
* `FurtherTheorems.GeneralisedOrbifolds.closedVertex_in`, `closedVertex_out`: strands beside the two
  lines.
* `FurtherTheorems.GeneralisedOrbifolds.closedVertex_passDualBar`, `passDual_closedVertex`: crossings
  with the dual line undo each other beside a closed vertex.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand on the right of a coupon with crossed bent legs crosses the second of them. -/
theorem closeCrossed_crossLeftwards (ov : Bool) {P Q P₁ Q₁ Q' Q₁' Y : C} (e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q ⊗ Q') (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    closeCrossed (crossLeftwards ov Q₁' Q').hom e c f ▷ Y ⊗≫
        P₁ ◁ (crossLeftwards ov Y Q').hom ⊗≫ 𝟙 ((P₁ ⊗ Y) ⊗ Q') =
      𝟙 _ ⊗≫ P ◁ c ▷ (Q₁' ⊗ Y) ⊗≫ (P ⊗ Q) ◁ (crossLeftwards ov (Q₁' ⊗ Y) Q').hom ⊗≫
        f ▷ ((Q₁' ⊗ Y) ⊗ Q') ⊗≫ P₁ ◁ e ▷ (Y ⊗ Q') ⊗≫ 𝟙 _ := by
  rw [crossLeftwards_tensor (A := Q₁') (A' := Y) (V := Q')]
  simp only [closeCrossed]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ c ▷ (Q₁' ⊗ Y) ⊗≫ (P ⊗ Q) ◁ (crossLeftwards ov Q₁' Q').hom ▷ Y ⊗≫
        f ▷ ((Q₁' ⊗ Q') ⊗ Y) ⊗≫
          P₁ ◁ (e ▷ (Q' ⊗ Y) ≫ 𝟙_ C ◁ (crossLeftwards ov Y Q').hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ c ▷ (Q₁' ⊗ Y) ⊗≫ (P ⊗ Q) ◁ (crossLeftwards ov Q₁' Q').hom ▷ Y ⊗≫
        (f ▷ (Q₁' ⊗ (Q' ⊗ Y)) ≫ (P₁ ⊗ Q₁) ◁ (Q₁' ◁ (crossLeftwards ov Y Q').hom)) ⊗≫
          P₁ ◁ e ▷ (Y ⊗ Q') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X : D.CrossingObject) (i : Fin 2)

variable (D) in
/-- **A vertex of lines with crossed bent legs.** -/
def closedVertex : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C) :=
  closeCrossed (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) (D.Tᘁ : C)).hom (lineCapRight D)
    (lineCup D) (vertexAt D i)

/-- The weights of the turns are on the bent legs. -/
theorem closedVertex_eq_crossClose : closedVertex D i = crossClose (decide (i = 0)) θ
    (D.T ◁ (lineWeight D).hom ≫ vertexAt D i ≫ D.T ◁ (lineWeight D).hom) := by
  rw [crossClose_eq]
  simp only [closedVertex, closeCrossed, lineCup, lineCapRight]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ η_ D.T (D.Tᘁ : C) ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ ((lineWeight D).hom ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ≫
          D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) (D.Tᘁ : C)).hom) ⊗≫
        vertexAt D i ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
          D.T ◁ ((lineWeight D).hom ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ▷ (D.Tᘁ : C) ⊗≫
            𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The weights of the turns are at the ends of the bent legs. -/
theorem closedVertex_eq : closedVertex D i =
    D.T ◁ ((lineWeight D).homᘁ) ≫ cornerAt D i ≫ D.T ◁ ((lineWeight D).homᘁ) := by
  rw [closedVertex_eq_crossClose, cornerAt]
  cases decide (i = 0)
  · rw [← crossedCap_eq, ← crossedCap_eq, crossedCap_pre_snd, crossedCap_post_snd, Category.assoc]
  · rw [← crossedCup_eq, ← crossedCup_eq, crossedCup_pre_snd, crossedCup_post_snd, Category.assoc]

/-- A closed vertex is linear on the left. -/
theorem closedVertex_left : actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ closedVertex D i =
    D.A ◁ closedVertex D i ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) := by
  have e : ∀ f : (D.Tᘁ : C) ⟶ (D.Tᘁ : C), actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ D.T ◁ f =
      D.A ◁ D.T ◁ f ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) := fun f => by
    simp only [actFirstLeft, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  rw [closedVertex_eq, reassoc_of% e, reassoc_of% cornerAt_left i, e]
  simp

/-- The region between the bent second input of a vertex and a strand is that between the first
input and the strand. -/
theorem closedVertex_contraction :
    closedVertex D i ▷ X.X ≫ (α_ D.T (D.Tᘁ : C) X.X).hom ≫
        D.T ◁ contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft =
      (α_ D.T (D.Tᘁ : C) X.X).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv ≫
          (α_ D.T X.X (D.Tᘁ : C)).inv ≫ X.above i ▷ (D.Tᘁ : C) ≫ (α_ D.T X.X (D.Tᘁ : C)).hom ≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ≫
              (α_ D.T (D.Tᘁ : C) X.X).inv ≫ closedVertex D i ▷ X.X ≫
                (α_ D.T (D.Tᘁ : C) X.X).hom := by
  have hb : IsBalancedPairing (D.actAt i) D.bimodule.actLeft
      (D.T ◁ (lineWeight D).hom ≫ vertexAt D i ≫ D.T ◁ (lineWeight D).hom) := by
    have h := vertexAt_isBalanced D i
    unfold IsBalancedPairing at h ⊢
    rw [← whisker_exchange_assoc, reassoc_of% h, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, isLineMap_lineWeight.left,
      MonoidalCategory.whiskerLeft_comp_assoc]
  have e := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft) (l' := X.bimodule.actLeft)
    (crossClose_right (decide (i = 0)) θ hb) (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, DefectTQFT.contraction_actFirstRight,
    Category.assoc, crossLeftwards_not, crossLeftwards_not_inv, ← closedVertex_eq_crossClose] at e
  rw [← cancel_mono (α_ D.T (D.Tᘁ : C) X.X).inv]
  simpa using e

/-- **A strand passes a closed vertex** on the side of the first line. -/
theorem closedVertex_slide :
    D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫ closedVertex D i ▷ X.X ⊗≫
        D.T ◁ passDual X i =
      𝟙 _ ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ closedVertex D i ⊗≫
        X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
  have h := slide_bend D (X.isCrossing_sigma i) (X.sigmaBar_sigma i) (sigma_vertexAt_same X i)
  have e : X.X ◁ ((lineWeight D).homᘁ) ≫ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom =
      (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ≫ ((lineWeight D).homᘁ) ▷ X.X :=
    crossLeftwards_naturality _ _ _
  rw [closedVertex_eq]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ ((crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ≫
          ((lineWeight D).homᘁ) ▷ X.X) ⊗≫ cornerAt D i ▷ X.X ⊗≫
            D.T ◁ (((lineWeight D).homᘁ) ▷ X.X ≫ passDual X i) := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ X.X ◁ ((lineWeight D).homᘁ) ⊗≫
        (D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ≫
          (α_ D.T (D.Tᘁ : C) X.X).inv ≫ cornerAt D i ▷ X.X ≫ (α_ D.T (D.Tᘁ : C) X.X).hom ≫
            D.T ◁ D.bendCrossing (X.sigma i)) ⊗≫ D.T ◁ X.X ◁ ((lineWeight D).homᘁ) := by
      rw [← e, lineWeight_passDual]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ X.X) ◁ ((lineWeight D).homᘁ) ≫ X.sigmaBar i ▷ (D.Tᘁ : C)) ⊗≫
        X.X ◁ cornerAt D i ⊗≫ (X.sigma i ▷ (D.Tᘁ : C) ≫
          (D.T ⊗ X.X) ◁ ((lineWeight D).homᘁ)) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [whisker_exchange (X.sigmaBar i), ← whisker_exchange (X.sigma i)]; monoidal

/-- **A strand passes a closed vertex back** on the side of the first line. -/
theorem closedVertex_slideBar :
    D.T ◁ passDualBar X i ⊗≫ closedVertex D i.rev ▷ X.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv =
      𝟙 _ ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ closedVertex D i.rev ⊗≫
        X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
  have h := slideBar_bend D (X.isCrossing_sigma i) (X.isCrossingBar_sigmaBar i)
    (X.sigma_sigmaBar i) (X.sigmaBar_sigma i)
    (slideBar_of_slide (X.isCrossing_sigma i) (sigma_vertexAt_same X i))
  have e : ((lineWeight D).homᘁ) ▷ X.X ≫ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv =
      (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv ≫ X.X ◁ ((lineWeight D).homᘁ) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, crossLeftwards_naturality]
  rw [closedVertex_eq]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ (passDualBar X i ≫ ((lineWeight D).homᘁ) ▷ X.X) ⊗≫
          cornerAt D i.rev ▷ X.X ⊗≫ D.T ◁ (((lineWeight D).homᘁ) ▷ X.X ≫
            (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv) := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ X.X ◁ ((lineWeight D).homᘁ) ⊗≫
        (D.T ◁ D.bendCrossingBar (X.sigmaBar i) ≫
          (α_ D.T (D.Tᘁ : C) X.X).inv ≫ cornerAt D i.rev ▷ X.X ≫ (α_ D.T (D.Tᘁ : C) X.X).hom ≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv) ⊗≫
              D.T ◁ X.X ◁ ((lineWeight D).homᘁ) := by
      rw [e, passDualBar_lineWeight]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.T ⊗ X.X) ◁ ((lineWeight D).homᘁ) ≫ X.sigmaBar i ▷ (D.Tᘁ : C)) ⊗≫
        X.X ◁ cornerAt D i.rev ⊗≫ (X.sigma i ▷ (D.Tᘁ : C) ≫
          (D.T ⊗ X.X) ◁ ((lineWeight D).homᘁ)) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [whisker_exchange (X.sigmaBar i), ← whisker_exchange (X.sigma i)]; monoidal

/-- The region between the bent second output of a vertex and a strand is that between the first
output and the strand. -/
theorem contraction_closedVertex :
    𝟙 _ ⊗≫ D.T ◁ contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ⊗≫
        closedVertex D i ▷ X.X ⊗≫ D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
          𝟙 ((D.T ⊗ X.X) ⊗ (D.Tᘁ : C)) =
      𝟙 ((D.T ⊗ (D.Tᘁ : C)) ⊗ X.X) ⊗≫
        closedVertex D i ▷ X.X ⊗≫ D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
          X.above i.rev ▷ (D.Tᘁ : C) := by
  let F := vertexAt D i ≫ D.T ◁ (lineWeight D).hom
  have hF : F ≫ contraction (D.actAt i.rev) D.bimodule.actLeft = F := by
    have e := vertexAt_contraction D i.rev
    rw [Fin.rev_rev] at e
    rw [Category.assoc, whiskerLeft_comp_contraction D isLineMap_lineWeight.left, reassoc_of% e]
  have h := cap_contraction (θ := θ) (D.actAt_mul i.rev) hF X.bimodule.actLeft
  let K := contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft
  have hc : closedVertex D i ▷ X.X ⊗≫
      D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
        𝟙 ((D.T ⊗ X.X) ⊗ (D.Tᘁ : C)) =
      𝟙 _ ⊗≫ D.T ◁ lineCup D ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫
        (D.T ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ X.X) (D.Tᘁ : C)).hom ⊗≫
          (F ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫ D.T ◁ evaluationTwisted θ D.T ▷ X.X ⊗≫ 𝟙 _) ▷ (D.Tᘁ : C) := by
    refine (closeCrossed_crossLeftwards (Y := X.X) (decide (i = 0)) (lineCapRight D) (lineCup D)
      (vertexAt D i)).trans ?_
    simp only [lineCapRight, F]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ K ⊗≫ (closedVertex D i ▷ X.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
          𝟙 ((D.T ⊗ X.X) ⊗ (D.Tᘁ : C))) := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (𝟙_ C ◁ K ≫ lineCup D ▷ ((D.Tᘁ : C) ⊗ X.X)) ⊗≫
        (D.T ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ X.X) (D.Tᘁ : C)).hom ⊗≫
          (F ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫ D.T ◁ evaluationTwisted θ D.T ▷ X.X ⊗≫ 𝟙 _) ▷ (D.Tᘁ : C) := by
      rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ lineCup D ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫
        (D.T ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ K ≫
          (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ X.X) (D.Tᘁ : C)).hom) ⊗≫
          (F ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫ D.T ◁ evaluationTwisted θ D.T ▷ X.X ⊗≫ 𝟙 _) ▷ (D.Tᘁ : C) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ lineCup D ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫
        (D.T ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ X.X) (D.Tᘁ : C)).hom ⊗≫
          (((D.T ⊗ D.T) ◁ K ≫ F ▷ ((D.Tᘁ : C) ⊗ X.X)) ⊗≫
            D.T ◁ evaluationTwisted θ D.T ▷ X.X ⊗≫ 𝟙 _) ▷ (D.Tᘁ : C) := by
      rw [crossLeftwards_naturality]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ lineCup D ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫
        (D.T ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ X.X) (D.Tᘁ : C)).hom ⊗≫
          (F ▷ ((D.Tᘁ : C) ⊗ X.X) ⊗≫ D.T ◁ D.T ◁ K ⊗≫
            D.T ◁ evaluationTwisted θ D.T ▷ X.X ⊗≫ 𝟙 _) ▷ (D.Tᘁ : C) := by
      rw [whisker_exchange]; monoidal
    _ = (closedVertex D i ▷ X.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
          𝟙 ((D.T ⊗ X.X) ⊗ (D.Tᘁ : C))) ⊗≫ X.above i.rev ▷ (D.Tᘁ : C) := by
      rw [h, hc]; monoidal
    _ = _ := by monoidal

/-- The contraction of a strand and a line passes a closed vertex of this line. -/
theorem below_closedVertex :
    X.X ◁ closedVertex D i ⊗≫ X.below ▷ (D.Tᘁ : C) =
      𝟙 _ ⊗≫ X.below ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ closedVertex D i ⊗≫ 𝟙 _ := by
  have h := below_corner_pass (P := X.bimodule) (closedVertex_left (D := D) i)
  exact Eq.trans (by monoidal) (h.trans (by monoidal))

/-- **A strand right of a closed vertex** crosses to its left, above the vertex or below. -/
theorem closedVertex_in :
    𝟙 ((D.T ⊗ (D.Tᘁ : C)) ⊗ X.X) ⊗≫ closedVertex D i ▷ X.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
          X.sigmaBar i.rev ▷ (D.Tᘁ : C) =
      𝟙 _ ⊗≫ D.T ◁ passDual X i.rev ⊗≫ X.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫
        X.X ◁ closedVertex D i ⊗≫ 𝟙 _ := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have hS := closedVertex_slideBar X i.rev
  rw [Fin.rev_rev, hd, crossLeftwards_not_inv] at hS
  calc
    _ = (𝟙 ((D.T ⊗ (D.Tᘁ : C)) ⊗ X.X) ⊗≫ closedVertex D i ▷ X.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom ⊗≫
          X.above i.rev ▷ (D.Tᘁ : C)) ⊗≫ X.sigmaBar i.rev ▷ (D.Tᘁ : C) := by
      conv_lhs => rw [← X.above_sigmaBar i.rev]
      monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ passDual X i.rev ⊗≫
        (D.T ◁ passDualBar X i.rev ⊗≫ closedVertex D i ▷ X.X ⊗≫
          D.T ◁ (crossLeftwards (decide (i = 0)) X.X (D.Tᘁ : C)).hom) ⊗≫
            X.sigmaBar i.rev ▷ (D.Tᘁ : C) := by
      rw [← contraction_closedVertex, ← passDual_passDualBar X i.rev]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ passDual X i.rev ⊗≫ X.sigmaBar i.rev ▷ (D.Tᘁ : C) ⊗≫
        (X.X ◁ closedVertex D i ⊗≫ (X.sigma i.rev ≫ X.sigmaBar i.rev) ▷ (D.Tᘁ : C)) := by
      rw [hS]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ passDual X i.rev ⊗≫ (X.sigmaBar i.rev ≫ X.below) ▷ (D.Tᘁ : C) ⊗≫
        X.X ◁ closedVertex D i ⊗≫ 𝟙 _ := by
      rw [X.sigma_sigmaBar i.rev, below_closedVertex]; monoidal
    _ = _ := by rw [X.sigmaBar_below i.rev]

/-- **A strand left of a closed vertex** crosses to its right, below the vertex or above. -/
theorem closedVertex_out :
    𝟙 ((X.X ⊗ D.T) ⊗ (D.Tᘁ : C)) ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫
          closedVertex D i ▷ X.X ⊗≫ 𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ X.X)) =
      𝟙 _ ⊗≫ X.X ◁ closedVertex D i ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ passDualBar X i := by
  have hp : closedVertex D i ▷ X.X ⊗≫
      D.T ◁ contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft =
        𝟙 _ ⊗≫ D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv ⊗≫
          X.above i ▷ (D.Tᘁ : C) ⊗≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫
              closedVertex D i ▷ X.X ⊗≫ 𝟙 _ :=
    Eq.trans (by monoidal) ((closedVertex_contraction X i).trans (by monoidal))
  symm
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ closedVertex D i ⊗≫ (X.below ≫ X.sigma i) ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ passDualBar X i := by rw [X.below_sigma i]
    _ = 𝟙 _ ⊗≫ (X.X ◁ closedVertex D i ⊗≫ X.below ▷ (D.Tᘁ : C)) ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ passDualBar X i := by monoidal
    _ = 𝟙 _ ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        (𝟙 (D.T ⊗ (X.X ⊗ (D.Tᘁ : C))) ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫
          X.X ◁ closedVertex D i ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (X.X ⊗ (D.Tᘁ : C)))) ⊗≫
        D.T ◁ passDualBar X i := by
      rw [below_closedVertex, ← X.sigma_sigmaBar i]; monoidal
    _ = 𝟙 _ ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫ (closedVertex D i ▷ X.X ⊗≫
          D.T ◁ contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft) := by
      rw [← closedVertex_slide, ← passDual_passDualBar X i]; monoidal
    _ = 𝟙 _ ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ ((crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ≫
          (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv) ⊗≫ X.above i ▷ (D.Tᘁ : C) ⊗≫
            D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫
              closedVertex D i ▷ X.X ⊗≫ 𝟙 _ := by
      rw [hp]; monoidal
    _ = 𝟙 _ ⊗≫ (X.sigma i ≫ X.above i) ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫
          closedVertex D i ▷ X.X ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [X.sigma_above i]

/-- Above a closed vertex the crossings with the dual line undo each other. -/
theorem closedVertex_passDualBar :
    𝟙 (X.X ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ X.X ◁ closedVertex D i ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (passDualBar X i ≫ passDual X i) =
      𝟙 _ ⊗≫ X.X ◁ closedVertex D i ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 ((X.X ⊗ D.T) ⊗ (D.Tᘁ : C)) ⊗≫ X.X ◁ closedVertex D i ⊗≫
        X.sigma i ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ passDualBar X i) ⊗≫ D.T ◁ passDual X i := by monoidal
    _ = 𝟙 _ ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
        (D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).hom ⊗≫ closedVertex D i ▷ X.X ⊗≫
          D.T ◁ passDual X i) := by rw [← closedVertex_out]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 (X.X ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ (X.sigma i ≫ X.sigmaBar i) ▷ (D.Tᘁ : C) ⊗≫
        X.X ◁ closedVertex D i ⊗≫ 𝟙 ((X.X ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫ X.sigma i ▷ (D.Tᘁ : C) ⊗≫
          𝟙 _ := by
      rw [closedVertex_slide]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ closedVertex D i ⊗≫ (X.below ≫ X.sigma i) ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [X.sigma_sigmaBar i, ← below_closedVertex]; monoidal
    _ = _ := by rw [X.below_sigma i]

/-- Below a closed vertex the crossings with the dual line undo each other. -/
theorem passDual_closedVertex :
    D.T ◁ (passDualBar X i ≫ passDual X i) ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫
        X.X ◁ closedVertex D i.rev ⊗≫ 𝟙 (X.X ⊗ (D.T ⊗ (D.Tᘁ : C))) =
      𝟙 _ ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ closedVertex D i.rev ⊗≫ 𝟙 _ := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have h := closedVertex_in X i.rev
  rw [Fin.rev_rev, hd, crossLeftwards_not] at h
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ passDualBar X i ⊗≫ (𝟙 ((D.T ⊗ (D.Tᘁ : C)) ⊗ X.X) ⊗≫
        D.T ◁ passDual X i ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫
          X.X ◁ closedVertex D i.rev ⊗≫ 𝟙 ((X.X ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ passDualBar X i ⊗≫ closedVertex D i.rev ▷ X.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) X.X).inv) ⊗≫
          X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _ := by rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ X.sigmaBar i ▷ (D.Tᘁ : C) ⊗≫ (X.X ◁ closedVertex D i.rev ⊗≫
        (X.sigma i ≫ X.sigmaBar i) ▷ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [closedVertex_slideBar]; monoidal
    _ = 𝟙 _ ⊗≫ (X.sigmaBar i ≫ X.below) ▷ (D.Tᘁ : C) ⊗≫ X.X ◁ closedVertex D i.rev ⊗≫ 𝟙 _ := by
      rw [X.sigma_sigmaBar i, below_closedVertex]; monoidal
    _ = _ := by rw [X.sigmaBar_below i]

end FurtherTheorems.GeneralisedOrbifolds

end
