/-
Vertices with strands in the turned patterns.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.BentVertex
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.ClosedCoupon
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.StrandVertex
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Turns
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Turned

/-!
# Vertices with strands in the turned patterns

In the turned patterns three vertices of lines with strands of `C_A`, the outer ones closed by turns
that cross, stand against two, one of them with bent legs.  On both sides the strands move to the
left of the lines by the same crossings, and meet there in the composite of their coupons in `C_A`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.crossedStrandVertex`, `crossedMorphism`: closed second legs, of
  a vertex with strands and of a morphism of `C_A`.
* `FurtherTheorems.GeneralisedOrbifolds.bentStrandVertex`, `bentMorphism`: bent legs.
* `FurtherTheorems.GeneralisedOrbifolds.turnedIn`, `turnedOut`: the crossings below and above.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.crossedStrandVertex_three`, `bentStrandVertex_two`: the two
  sides.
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
  {D : SpecialOrbifoldDatum k θ} {A B E F G Q R S V Z X Y X' Y' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- **A vertex with strands whose second legs are closed** by turns that cross. -/
def crossedStrandVertex (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (X.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Y'.Xᘁ : C)) ⟶ (X'.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C)) :=
  closeCrossed (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ (Y'.Xᘁ : C))
    ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C))).hom (nestedCapRight (strandCapRight Y') (lineCapRight D))
    (nestedCup (strandCup Y) (lineCup D)) (strandVertex i f)

/-- A morphism of `C_A` whose second legs are closed by turns that cross. -/
def crossedMorphism (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    X ⊗ (Y'ᘁ : D.CrossingObject) ⟶ X' ⊗ (Yᘁ : D.CrossingObject) :=
  closeCrossed (crossLeftwards (decide (i = 0)) (Y'ᘁ : D.CrossingObject)
    (Yᘁ : D.CrossingObject)).hom (evaluationTwisted (orbifoldTwist D) Y')
    (η_ Y (Yᘁ : D.CrossingObject)) f

/-- **A vertex with strands and bent legs**: the first line above is turned down and the second line
below is turned up. -/
def bentStrandVertex (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    ((D.Tᘁ : C) ⊗ (X'.Xᘁ : C)) ⊗ (X.X ⊗ D.T) ⟶ (Y'.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Y.Xᘁ : C)) :=
  bendTop (nestedCap (strandCap X') (lineCap D)) (nestedCup (strandCup Y) (lineCup D))
    (strandVertex i f)

/-- A morphism of `C_A` with bent legs. -/
def bentMorphism (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (X'ᘁ : D.CrossingObject) ⊗ X ⟶ Y' ⊗ (Yᘁ : D.CrossingObject) :=
  bendTop (ε_ X' (X'ᘁ : D.CrossingObject)) (η_ Y (Yᘁ : D.CrossingObject)) f

variable (E R S) in
/-- The strands move to the left of the lines below the turned patterns. -/
def turnedIn (i : Fin 2) : (E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T)) ⟶
    ((E.X ⊗ (R.Xᘁ : C)) ⊗ S.X) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) :=
  𝟙 _ ⊗≫ (E.X ⊗ D.T) ◁ dualPass R i.rev ▷ (S.X ⊗ D.T) ⊗≫
    E.X ◁ dualSigmaBar R i.rev ▷ ((D.Tᘁ : C) ⊗ (S.X ⊗ D.T)) ⊗≫
      (E.X ⊗ ((R.Xᘁ : C) ⊗ D.T)) ◁ passDual S i.rev ▷ D.T ⊗≫
        (E.X ⊗ (R.Xᘁ : C)) ◁ S.sigmaBar i.rev ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫ 𝟙 _

variable (A B Q) in
/-- The strands move back to their places above the turned patterns. -/
def turnedOut (i : Fin 2) : ((A.X ⊗ B.X) ⊗ (Q.Xᘁ : C)) ⊗ (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⟶
    (A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C))) :=
  𝟙 _ ⊗≫ (A.X ⊗ B.X) ◁ dualSigma Q i ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫
    A.X ◁ B.sigma i ▷ ((Q.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
      (A.X ⊗ (D.T ⊗ B.X)) ◁ dualSigma Q i.rev ▷ (D.Tᘁ : C) ⊗≫
        (A.X ⊗ (D.T ⊗ (B.X ⊗ D.T))) ◁ dualPassBar Q i.rev ⊗≫ 𝟙 _

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [RightRigidCategory C]
  [Preadditive C] [Linear k C] in
/-- A line with a strand on its left crosses a pair of lines that is exchanged. -/
theorem crossLeftwards_exchange (ov : Bool) {P L M N : C} (t : M ⊗ N ⟶ N ⊗ M) :
    𝟙 (M ⊗ (N ⊗ (P ⊗ L))) ⊗≫ (crossLeftwards ov (P ⊗ L) (M ⊗ N)).hom ⊗≫ (P ⊗ L) ◁ t ⊗≫
        P ◁ (crossLeftwards ov L N).inv ▷ M ⊗≫ 𝟙 (P ⊗ (N ⊗ (L ⊗ M))) =
      𝟙 (M ⊗ (N ⊗ (P ⊗ L))) ⊗≫ t ▷ (P ⊗ L) ⊗≫ N ◁ (crossLeftwards ov P M).hom ▷ L ⊗≫
        (crossLeftwards ov P N).hom ▷ (M ⊗ L) ⊗≫ (P ⊗ N) ◁ (crossLeftwards ov L M).hom ⊗≫
          𝟙 (P ⊗ (N ⊗ (L ⊗ M))) := by
  calc
    _ = 𝟙 _ ⊗≫ ((crossLeftwards ov (P ⊗ L) (M ⊗ N)).hom ≫ (P ⊗ L) ◁ t) ⊗≫
        P ◁ (crossLeftwards ov L N).inv ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ t ▷ (P ⊗ L) ⊗≫ N ◁ (crossLeftwards ov P M).hom ▷ L ⊗≫
        ((N ⊗ P) ◁ (crossLeftwards ov L M).hom ≫ (crossLeftwards ov P N).hom ▷ (L ⊗ M)) ⊗≫
          P ◁ ((crossLeftwards ov L N).hom ≫ (crossLeftwards ov L N).inv) ▷ M ⊗≫ 𝟙 _ := by
      rw [← crossLeftwards_natural_snd, DefectTQFT.crossLeftwards_pair, crossLeftwards_tensor,
        crossLeftwards_tensor]
      monoidal
    _ = _ := by rw [whisker_exchange, Iso.hom_inv_id]; monoidal

/-- The coupon of a morphism of `C_A` with closed second legs. -/
def crossedCoupon (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    X.X ⊗ (Y'.Xᘁ : C) ⟶ X'.X ⊗ (Y.Xᘁ : C) :=
  strandCoupon (crossedMorphism i f)

/-- The coupon of a morphism of `C_A` with closed second legs is a closed coupon. -/
theorem closeCrossed_dualCrossing (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    closeCrossed (dualCrossing Y Y' i) (strandCapRight Y') (strandCup Y) (strandCoupon f) =
      crossedCoupon i f :=
  (strandCoupon_closeCrossed f _).symm

set_option maxHeartbeats 1000000 in
/-- **Three vertices with strands**, the outer ones closed. -/
theorem crossedStrandVertex_three (i : Fin 2) (f₁ : E ⊗ Z ⟶ G ⊗ R) (f₃ : G ⊗ S ⟶ A ⊗ F)
    (f₄ : F ⊗ Q ⟶ B ⊗ Z) :
    𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) ⊗≫
      crossedStrandVertex i f₁ ▷ (S.X ⊗ D.T) ⊗≫
      (G.X ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) (S.X ⊗ D.T)
        ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C))).hom ⊗≫
      strandVertex i.rev f₃ ▷ ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C)) ⊗≫
      (A.X ⊗ D.T) ◁ crossedStrandVertex i.rev f₄ ⊗≫
      𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) =
    besideLines (turnedIn E R S i)
      (𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ closedVertex D i ▷ D.T ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).hom ⊗≫
        vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ closedVertex D i.rev)
      (turnedOut A B Q i)
      (crossedMorphism i f₁ ▷ S ≫ (α_ G (Zᘁ : D.CrossingObject) S).hom ≫
        G ◁ (crossLeftwards (decide (i = 0)) S (Zᘁ : D.CrossingObject)).hom ≫
        (α_ G S (Zᘁ : D.CrossingObject)).inv ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
        (α_ A F (Zᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
        (α_ A B (Qᘁ : D.CrossingObject)).inv) := by
  have h₁ := closeCrossed_vertex_above (closeCrossed_dualCrossing i f₁)
    (strandCoupon_right (crossedMorphism i f₁))
  have h₄ := closeCrossed_vertex (X := Q) (Y := Z) i.rev (strandCoupon f₄)
  rw [closeCrossed_dualCrossing, Fin.rev_rev] at h₄
  have h₅ : F.sigma i ▷ (Z.Xᘁ : C) ≫ (α_ D.T F.X (Z.Xᘁ : C)).hom ≫ D.T ◁ crossedCoupon i.rev f₄ =
      (α_ F.X D.T (Z.Xᘁ : C)).hom ≫ F.X ◁ dualSigmaBar Z i ≫ (α_ F.X (Z.Xᘁ : C) D.T).inv ≫
        crossedCoupon i.rev f₄ ▷ D.T ≫ crossPair (B.sigma i) (dualSigma Q i) :=
    strandCoupon_pass_sigma (crossedMorphism i.rev f₄) i
  have h₆ := closedVertex_in S i
  have h₇ : vertexAt D i.rev ▷ (Z.Xᘁ : C) ≫ crossPair (dualSigmaBar Z i) (dualSigmaBar Z i) =
      crossPair (dualSigmaBar Z i) (crossLeftwards (decide (i = 0)) D.T (Z.Xᘁ : C)).inv ≫
        (Z.Xᘁ : C) ◁ vertexAt D i.rev := sigmaBar_vertexAt_same Z.dualObject i
  obtain ⟨g₂, hg₂⟩ : ∃ g : (Z.Xᘁ : C) ⊗ S.X ⟶ S.X ⊗ (Z.Xᘁ : C),
      g = strandCoupon (crossLeftwards (decide (i = 0)) S Z.dualObject).hom := ⟨_, rfl⟩
  have h₈ : D.T ◁ (crossLeftwards (decide (i = 0)) S.X (Z.Xᘁ : C)).hom ≫
      crossPairBar (S.sigmaBar i.rev) (dualSigmaBar Z i) =
        crossPairBar (dualSigmaBar Z i) (S.sigmaBar i.rev) ≫ g₂ ▷ D.T := by
    rw [hg₂]; exact crossLeftwards_strandCoupon S Z.dualObject i
  simp only [crossPair, crossPairBar] at h₅ h₇ h₈
  replace h₁ := congrArg (fun z => 𝟙 (E.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (R.Xᘁ : C)))) ⊗≫ z ⊗≫
    𝟙 (G.X ⊗ ((Z.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))))) h₁
  replace h₄ := congrArg (fun z => 𝟙 (F.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C)))) ⊗≫ z ⊗≫
    𝟙 (B.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C))))) h₄
  replace h₅ := congrArg (fun z => 𝟙 (F.X ⊗ (D.T ⊗ (Z.Xᘁ : C))) ⊗≫ z ⊗≫
    𝟙 (D.T ⊗ (B.X ⊗ (Q.Xᘁ : C)))) h₅
  replace h₆ := congrArg (fun z => 𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ S.X)) ⊗≫ z ⊗≫
    𝟙 (S.X ⊗ (D.T ⊗ (D.Tᘁ : C)))) h₆
  replace h₇ := congrArg (fun z => 𝟙 (D.T ⊗ (D.T ⊗ (Z.Xᘁ : C))) ⊗≫ z ⊗≫
    𝟙 ((Z.Xᘁ : C) ⊗ (D.T ⊗ D.T))) h₇
  replace h₈ := congrArg (fun z => 𝟙 (D.T ⊗ ((Z.Xᘁ : C) ⊗ S.X)) ⊗≫ z ⊗≫
    𝟙 (S.X ⊗ ((Z.Xᘁ : C) ⊗ D.T))) h₈
  rw [MonoidalCategory.tensorHom_def] at h₁ h₄
  have e := turned_three (m₁ := crossedStrandVertex i f₁) (m₄ := crossedStrandVertex i.rev f₄)
    (g₁ := crossedCoupon i f₁) (g₂ := g₂) (g₃ := strandCoupon f₃) (g₄ := crossedCoupon i.rev f₄)
    (kb := dualPass R i.rev) (ks := passDual S i.rev) (kz := dualPass Z i)
    (kq := dualPassBar Q i.rev) (b := dualSigmaBar R i.rev) (s := S.sigmaBar i.rev)
    (z := dualSigmaBar Z i) (x := (crossLeftwards (decide (i = 0)) D.T (Z.Xᘁ : C)).inv)
    (f' := F.sigma i) (b' := B.sigma i) (q₀' := dualSigma Q i) (q₁' := dualSigma Q i.rev)
    (r := (crossLeftwards (decide (i = 0)) S.X (Z.Xᘁ : C)).hom)
    (r' := (crossLeftwards (decide (i = 0)) S.X (D.Tᘁ : C)).hom) (t₁ := closedVertex D i)
    (t₂ := (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).hom) (t₃ := vertexAt D i.rev)
    (t₄ := closedVertex D i.rev)
    (Eq.trans (by rw [crossedStrandVertex, strandVertex]; monoidal) (h₁.trans (by monoidal)))
    (crossLeftwards_exchange (decide (i = 0)) (dualPass Z i))
    (Eq.trans (by rw [crossedStrandVertex, strandVertex, Fin.rev_rev]) (h₄.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₅.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₆.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₇.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₈.trans (by monoidal)))
  have hF : tripleCoupon (crossedMorphism i f₁ ▷ S ≫ (α_ G (Zᘁ : D.CrossingObject) S).hom ≫
        G ◁ (crossLeftwards (decide (i = 0)) S (Zᘁ : D.CrossingObject)).hom ≫
        (α_ G S (Zᘁ : D.CrossingObject)).inv ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
        (α_ A F (Zᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
        (α_ A B (Qᘁ : D.CrossingObject)).inv) =
      crossedCoupon i f₁ ▷ S.X ≫ (α_ G.X (Z.Xᘁ : C) S.X).hom ≫ G.X ◁ g₂ ≫
        (α_ G.X S.X (Z.Xᘁ : C)).inv ≫ strandCoupon f₃ ▷ (Z.Xᘁ : C) ≫
          (α_ A.X F.X (Z.Xᘁ : C)).hom ≫ A.X ◁ crossedCoupon i.rev f₄ ≫
            (α_ A.X B.X (Q.Xᘁ : C)).inv := by
    have h := tripleCoupon_whiskerLeft_comp (X := G)
      (crossLeftwards (decide (i = 0)) S (Zᘁ : D.CrossingObject)).hom
      (f₃ ▷ (Zᘁ : D.CrossingObject) ≫ (α_ A F (Zᘁ : D.CrossingObject)).hom ≫
        A ◁ crossedMorphism i.rev f₄ ≫ (α_ A B (Qᘁ : D.CrossingObject)).inv)
    simp only [Category.assoc] at h
    rw [tripleCoupon_whiskerRight_comp, h, tripleCoupon_two, hg₂]
    rfl
  have hs : strandVertex i.rev f₃ =
      dressed (S.sigmaBar i.rev) (strandCoupon f₃) (vertexAt D i.rev) (F.sigma i) := by
    rw [strandVertex, Fin.rev_rev]
  refine Eq.trans ?_ (congrArg (fun z : (E.X ⊗ (R.Xᘁ : C)) ⊗ S.X ⟶ (A.X ⊗ B.X) ⊗ (Q.Xᘁ : C) =>
    turnedIn E R S i ≫ (z ⊗ₘ (𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ closedVertex D i ▷ D.T ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).hom ⊗≫
        vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ closedVertex D i.rev)) ≫ turnedOut A B Q i) hF.symm)
  rw [hs, e]
  simp only [turnedIn, turnedOut, MonoidalCategory.tensorHom_def]
  monoidal

set_option maxHeartbeats 1000000 in
/-- **Two vertices with strands**, one with bent legs. -/
theorem bentStrandVertex_two (i : Fin 2) (f₅ : S ⊗ Q ⟶ R ⊗ V) (f₆ : E ⊗ V ⟶ A ⊗ B) :
    𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) ⊗≫
      (E.X ⊗ D.T) ◁ bentStrandVertex i f₅ ⊗≫
      strandVertex i.rev f₆ ▷ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)) ⊗≫
      𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) =
    besideLines (turnedIn E R S i)
      (D.T ◁ bendTop (lineCap D) (lineCup D) (vertexAt D i) ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))))
      (turnedOut A B Q i)
      (((α_ E (Rᘁ : D.CrossingObject) S).hom ≫ E ◁ bentMorphism f₅ ≫
        (α_ E V (Qᘁ : D.CrossingObject)).inv) ≫ f₆ ▷ (Qᘁ : D.CrossingObject)) := by
  obtain ⟨g₅, hg₅⟩ : ∃ g : (R.Xᘁ : C) ⊗ S.X ⟶ V.X ⊗ (Q.Xᘁ : C),
      g = strandCoupon (bentMorphism f₅) := ⟨_, rfl⟩
  have hg : bendTop (strandCap R) (strandCup Q) (strandCoupon f₅) = g₅ :=
    (strandCoupon_bendTop f₅).symm.trans hg₅.symm
  have h₁ := bendTop_vertex i f₅
  rw [hg] at h₁
  have h₂ : 𝟙 (D.T ⊗ ((Q.Xᘁ : C) ⊗ D.T)) ⊗≫ D.T ◁ dualSigma Q i ⊗≫
      vertexAt D i.rev ▷ (Q.Xᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ (Q.Xᘁ : C))) =
        𝟙 (D.T ⊗ ((Q.Xᘁ : C) ⊗ D.T)) ⊗≫ dualSigmaBar Q i.rev ▷ D.T ⊗≫
          (Q.Xᘁ : C) ◁ vertexAt D i.rev ⊗≫ dualSigma Q i ▷ D.T ⊗≫ D.T ◁ dualSigma Q i.rev ⊗≫
            𝟙 (D.T ⊗ (D.T ⊗ (Q.Xᘁ : C))) := sigma_vertexAt_back Q.dualObject i
  have h₃ : D.T ◁ g₅ ≫ crossPairBar (V.sigmaBar i.rev) (dualSigmaBar Q i.rev) =
      crossPairBar (dualSigmaBar R i.rev) (S.sigmaBar i.rev) ≫ g₅ ▷ D.T := by
    rw [hg₅]; exact strandCoupon_sigmaBar (bentMorphism f₅) i.rev
  simp only [crossPairBar] at h₃
  replace h₁ := congrArg (fun z => 𝟙 ((D.Tᘁ : C) ⊗ ((R.Xᘁ : C) ⊗ (S.X ⊗ D.T))) ⊗≫ z ⊗≫
    𝟙 (V.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C))))) h₁
  replace h₃ := congrArg (fun z => 𝟙 (D.T ⊗ ((R.Xᘁ : C) ⊗ S.X)) ⊗≫ z ⊗≫
    𝟙 (V.X ⊗ ((Q.Xᘁ : C) ⊗ D.T))) h₃
  rw [MonoidalCategory.tensorHom_def] at h₁
  have e := turned_two (m₅ := bentStrandVertex i f₅) (g₅ := g₅) (g₆ := strandCoupon f₆)
    (kb := dualPass R i.rev) (ks := passDual S i.rev) (kq := dualPassBar Q i.rev)
    (b := dualSigmaBar R i.rev) (s := S.sigmaBar i.rev) (v := V.sigmaBar i.rev)
    (q := dualSigmaBar Q i.rev) (b' := B.sigma i) (q₀' := dualSigma Q i)
    (q₁' := dualSigma Q i.rev) (t₅ := bendTop (lineCap D) (lineCup D) (vertexAt D i))
    (t₃ := vertexAt D i.rev)
    (Eq.trans (by rw [bentStrandVertex, strandVertex]) (h₁.trans (by monoidal))) h₂
    (Eq.trans (by monoidal) (h₃.trans (by monoidal)))
  have hF : tripleCoupon (((α_ E (Rᘁ : D.CrossingObject) S).hom ≫ E ◁ bentMorphism f₅ ≫
        (α_ E V (Qᘁ : D.CrossingObject)).inv) ≫ f₆ ▷ (Qᘁ : D.CrossingObject)) =
      (α_ E.X (R.Xᘁ : C) S.X).hom ≫ E.X ◁ g₅ ≫ (α_ E.X V.X (Q.Xᘁ : C)).inv ≫
        strandCoupon f₆ ▷ (Q.Xᘁ : C) := by
    rw [tripleCoupon_two_back, hg₅]
    rfl
  have hs : strandVertex i.rev f₆ =
      dressed (V.sigmaBar i.rev) (strandCoupon f₆) (vertexAt D i.rev) (B.sigma i) := by
    rw [strandVertex, Fin.rev_rev]
  refine Eq.trans ?_ (congrArg (fun z : (E.X ⊗ (R.Xᘁ : C)) ⊗ S.X ⟶ (A.X ⊗ B.X) ⊗ (Q.Xᘁ : C) =>
    turnedIn E R S i ≫ (z ⊗ₘ (D.T ◁ bendTop (lineCap D) (lineCup D) (vertexAt D i) ⊗≫
      vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫ 𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))))) ≫ turnedOut A B Q i) hF.symm)
  rw [hs, e]
  simp only [turnedIn, turnedOut, MonoidalCategory.tensorHom_def]
  monoidal

end FurtherTheorems.GeneralisedOrbifolds

end
