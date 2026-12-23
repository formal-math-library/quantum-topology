/-
Vertices with strands in the turned patterns, the other way up.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.VertexTurned
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.TurnedOpposite

/-!
# Vertices with strands in the turned patterns, the other way up

The two sides of the turned patterns are, the other way up, coupons of strands of `C_A` beside lines
between the same crossings.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.bentStrandVertexBar`, `bentMorphismBar`: a vertex with strands
  and a morphism of `C_A`, with their first input and second output bent.
* `FurtherTheorems.GeneralisedOrbifolds.turnedBackIn`, `turnedBackOut`: the crossings below and above.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.crossedStrandVertex_three_opposite`,
  `bentStrandVertexBar_two`: the two sides.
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

/-- **A vertex with strands and bent legs**, the other way up. -/
def bentStrandVertexBar (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (Y.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Y'.Xᘁ : C)) ⟶ ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) ⊗ (X'.X ⊗ D.T) :=
  bendBottom (nestedCapRight (strandCapRight Y') (lineCapRight D))
    (nestedCup (lineCupRight D) (strandCupRight X)) (strandVertex i f)

/-- A morphism of `C_A` with bent legs, the other way up. -/
def bentMorphismBar (f : X ⊗ Y ⟶ X' ⊗ Y') :
    Y ⊗ (Y'ᘁ : D.CrossingObject) ⟶ (Xᘁ : D.CrossingObject) ⊗ X' :=
  bendBottom (evaluationTwisted (orbifoldTwist D) Y')
    (TensorCat.coevaluationTwisted (orbifoldTwist D) X) f

variable (A B Q) in
/-- The strands move to the left of the lines below the patterns that are turned back. -/
def turnedBackIn (i : Fin 2) : (A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C))) ⟶
    ((A.X ⊗ B.X) ⊗ (Q.Xᘁ : C)) ⊗ (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) :=
  𝟙 _ ⊗≫ (A.X ⊗ (D.T ⊗ (B.X ⊗ D.T))) ◁ dualPass Q i ⊗≫
    (A.X ⊗ (D.T ⊗ B.X)) ◁ dualSigmaBar Q i ▷ (D.Tᘁ : C) ⊗≫
      A.X ◁ B.sigmaBar i.rev ▷ ((Q.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        (A.X ⊗ B.X) ◁ dualSigmaBar Q i.rev ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _

variable (E R S) in
/-- The strands move back to their places above the patterns that are turned back. -/
def turnedBackOut (i : Fin 2) : ((E.X ⊗ (R.Xᘁ : C)) ⊗ S.X) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⟶
    (E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T)) :=
  𝟙 _ ⊗≫ (E.X ⊗ (R.Xᘁ : C)) ◁ S.sigma i ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
    (E.X ⊗ ((R.Xᘁ : C) ⊗ D.T)) ◁ passDualBar S i ▷ D.T ⊗≫
      E.X ◁ dualSigma R i ▷ ((D.Tᘁ : C) ⊗ (S.X ⊗ D.T)) ⊗≫
        (E.X ⊗ D.T) ◁ dualPassBar R i ▷ (S.X ⊗ D.T) ⊗≫ 𝟙 _

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [RightRigidCategory C]
  [Preadditive C] [Linear k C] in
/-- A pair of lines that is exchanged crosses a line with a strand on its left. -/
theorem exchange_crossLeftwards (ov : Bool) {P L M N : C} (t : N ⊗ M ⟶ M ⊗ N) :
    𝟙 (P ⊗ (N ⊗ (L ⊗ M))) ⊗≫ P ◁ (crossLeftwards ov N L).inv ▷ M ⊗≫ (P ⊗ L) ◁ t ⊗≫
        (crossLeftwards ov (M ⊗ N) (P ⊗ L)).hom ⊗≫ 𝟙 (M ⊗ (N ⊗ (P ⊗ L))) =
      𝟙 (P ⊗ (N ⊗ (L ⊗ M))) ⊗≫ (P ⊗ N) ◁ (crossLeftwards ov M L).hom ⊗≫
        (crossLeftwards ov N P).hom ▷ (M ⊗ L) ⊗≫ N ◁ (crossLeftwards ov M P).hom ▷ L ⊗≫
          t ▷ (P ⊗ L) ⊗≫ 𝟙 (M ⊗ (N ⊗ (P ⊗ L))) := by
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (crossLeftwards ov N L).inv ▷ M ⊗≫
        ((P ⊗ L) ◁ t ≫ (crossLeftwards ov (M ⊗ N) (P ⊗ L)).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ ((crossLeftwards ov N L).inv ≫ (crossLeftwards ov N L).hom) ▷ M ⊗≫
        (P ⊗ N) ◁ (crossLeftwards ov M L).hom ⊗≫ (crossLeftwards ov N P).hom ▷ (M ⊗ L) ⊗≫
          N ◁ (crossLeftwards ov M P).hom ▷ L ⊗≫ t ▷ (P ⊗ L) ⊗≫ 𝟙 _ := by
      rw [crossLeftwards_naturality, DefectTQFT.crossLeftwards_pair, crossLeftwards_tensor,
        crossLeftwards_tensor]
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

set_option maxHeartbeats 1000000 in
/-- **Three vertices with strands**, the outer ones closed, the other way up. -/
theorem crossedStrandVertex_three_opposite (i : Fin 2) (f₄ : B ⊗ Z ⟶ F ⊗ Q) (f₃ : A ⊗ F ⟶ G ⊗ S)
    (f₁ : G ⊗ R ⟶ E ⊗ Z) :
    𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) ⊗≫
      (A.X ⊗ D.T) ◁ crossedStrandVertex i.rev f₄ ⊗≫
      strandVertex i.rev f₃ ▷ ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C)) ⊗≫
      (G.X ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C))
        (S.X ⊗ D.T)).hom ⊗≫ crossedStrandVertex i f₁ ▷ (S.X ⊗ D.T) ⊗≫
      𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) =
    besideLines (turnedBackIn A B Q i)
      (D.T ◁ closedVertex D i.rev ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) D.T).hom ⊗≫ closedVertex D i ▷ D.T ⊗≫
          𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)))
      (turnedBackOut E R S i)
      (((α_ A B (Qᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
        (α_ A F (Zᘁ : D.CrossingObject)).inv) ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
        (α_ G S (Zᘁ : D.CrossingObject)).hom ≫
        G ◁ (crossLeftwards (decide (i = 0)) (Zᘁ : D.CrossingObject) S).hom ≫
        (α_ G (Zᘁ : D.CrossingObject) S).inv ≫ crossedMorphism i f₁ ▷ S) := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have h₁ := closeCrossed_vertex_below (closeCrossed_dualCrossing i f₁)
    (strandCoupon_right (crossedMorphism i f₁))
  have h₄ := closeCrossed_vertex (X := Z) (Y := Q) i.rev (strandCoupon f₄)
  rw [closeCrossed_dualCrossing, Fin.rev_rev] at h₄
  have h₅ : D.T ◁ crossedCoupon i.rev f₄ ≫ (α_ D.T F.X (Z.Xᘁ : C)).inv ≫
      F.sigmaBar i.rev ▷ (Z.Xᘁ : C) =
        (α_ D.T B.X (Q.Xᘁ : C)).inv ≫ B.sigmaBar i.rev ▷ (Q.Xᘁ : C) ≫
          (α_ B.X D.T (Q.Xᘁ : C)).hom ≫ B.X ◁ dualSigmaBar Q i.rev ≫
            (α_ B.X (Q.Xᘁ : C) D.T).inv ≫ crossedCoupon i.rev f₄ ▷ D.T ≫
              (α_ F.X (Z.Xᘁ : C) D.T).hom ≫ F.X ◁ dualSigma Z i.rev ≫
                (α_ F.X D.T (Z.Xᘁ : C)).inv :=
    strandCoupon_pass_back (crossedMorphism i.rev f₄) i.rev
  have h₆ := closedVertex_out S i
  have h₇ : dblCross (dualSigma Z i.rev) (dualSigma Z i.rev) ≫ vertexAt D i.rev ▷ (Z.Xᘁ : C) =
      (Z.Xᘁ : C) ◁ vertexAt D i.rev ≫
        dblCross (dualSigma Z i.rev) (crossLeftwards (decide (i = 0)) (Z.Xᘁ : C) D.T).inv := by
    rw [← crossLeftwards_not, ← hd]; exact sigma_vertexAt_same Z.dualObject i.rev
  obtain ⟨g₂, hg₂⟩ : ∃ g : S.X ⊗ (Z.Xᘁ : C) ⟶ (Z.Xᘁ : C) ⊗ S.X,
      g = strandCoupon (crossLeftwards (decide (i = 0)) Z.dualObject S).hom := ⟨_, rfl⟩
  have h₈ : g₂ ▷ D.T ≫ crossPair (dualSigma Z i.rev) (S.sigma i) =
      crossPair (S.sigma i) (dualSigma Z i.rev) ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (Z.Xᘁ : C) S.X).hom := by
    have h := strandCoupon_crossLeftwards S Z.dualObject i.rev
    rw [Fin.rev_rev, hd, crossLeftwards_not_inv, crossLeftwards_not_inv] at h
    rw [hg₂]; exact h
  simp only [crossPair, dblCross] at h₇ h₈
  replace h₁ := congrArg (fun z => 𝟙 (G.X ⊗ ((Z.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C)))) ⊗≫ z ⊗≫
    𝟙 (E.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (R.Xᘁ : C))))) h₁
  replace h₄ := congrArg (fun z => 𝟙 (B.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) ⊗≫ z ⊗≫
    𝟙 (F.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C))))) h₄
  replace h₅ := congrArg (fun z => 𝟙 (D.T ⊗ (B.X ⊗ (Q.Xᘁ : C))) ⊗≫ z ⊗≫
    𝟙 (F.X ⊗ (D.T ⊗ (Z.Xᘁ : C)))) h₅
  replace h₆ := congrArg (fun z => 𝟙 (S.X ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ z ⊗≫
    𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ S.X))) h₆
  replace h₇ := congrArg (fun z => 𝟙 ((Z.Xᘁ : C) ⊗ (D.T ⊗ D.T)) ⊗≫ z ⊗≫
    𝟙 (D.T ⊗ (D.T ⊗ (Z.Xᘁ : C)))) h₇
  replace h₈ := congrArg (fun z => 𝟙 (S.X ⊗ ((Z.Xᘁ : C) ⊗ D.T)) ⊗≫ z ⊗≫
    𝟙 (D.T ⊗ ((Z.Xᘁ : C) ⊗ S.X))) h₈
  rw [MonoidalCategory.tensorHom_def'] at h₁ h₄
  have e := turned_three_opposite (m₁ := crossedStrandVertex i f₁)
    (m₄ := crossedStrandVertex i.rev f₄)
    (g₁ := crossedCoupon i f₁) (g₂ := g₂) (g₃ := strandCoupon f₃) (g₄ := crossedCoupon i.rev f₄)
    (kb' := dualPassBar R i) (ks' := passDualBar S i) (kz' := dualPassBar Z i.rev)
    (kq' := dualPass Q i) (b' := dualSigma R i) (s' := S.sigma i)
    (z' := dualSigma Z i.rev) (x' := (crossLeftwards (decide (i = 0)) (Z.Xᘁ : C) D.T).inv)
    (f := F.sigmaBar i.rev) (e := B.sigmaBar i.rev) (q₀ := dualSigmaBar Q i.rev)
    (q₁ := dualSigmaBar Q i)
    (r := (crossLeftwards (decide (i = 0)) (Z.Xᘁ : C) S.X).hom)
    (r' := (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) S.X).hom) (t₁ := closedVertex D i)
    (t₂ := (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) D.T).hom) (t₃ := vertexAt D i.rev)
    (t₄ := closedVertex D i.rev)
    (Eq.trans (by rw [crossedStrandVertex, strandVertex]; monoidal) (h₁.trans (by monoidal)))
    (exchange_crossLeftwards (decide (i = 0)) (dualPassBar Z i.rev))
    (Eq.trans (by rw [crossedStrandVertex, strandVertex, Fin.rev_rev]) (h₄.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₅.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₆.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₇.trans (by monoidal)))
    (Eq.trans (by monoidal) (h₈.symm.trans (by monoidal)))
  have hF : tripleCoupon (((α_ A B (Qᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
        (α_ A F (Zᘁ : D.CrossingObject)).inv) ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
        (α_ G S (Zᘁ : D.CrossingObject)).hom ≫
        G ◁ (crossLeftwards (decide (i = 0)) (Zᘁ : D.CrossingObject) S).hom ≫
        (α_ G (Zᘁ : D.CrossingObject) S).inv ≫ crossedMorphism i f₁ ▷ S) =
      (α_ A.X B.X (Q.Xᘁ : C)).hom ≫ A.X ◁ crossedCoupon i.rev f₄ ≫
        (α_ A.X F.X (Z.Xᘁ : C)).inv ≫ strandCoupon f₃ ▷ (Z.Xᘁ : C) ≫
          (α_ G.X S.X (Z.Xᘁ : C)).hom ≫ G.X ◁ g₂ ≫ (α_ G.X (Z.Xᘁ : C) S.X).inv ≫
            crossedCoupon i f₁ ▷ S.X := by
    have h := tripleCoupon_two_back (X := G)
      (crossLeftwards (decide (i = 0)) (Zᘁ : D.CrossingObject) S).hom (crossedMorphism i f₁)
    simp only [Category.assoc] at h
    rw [tripleCoupon_whiskerLeft_comp, tripleCoupon_whiskerRight_comp, h, hg₂]
    rfl
  have hs : strandVertex i.rev f₃ =
      dressed (F.sigmaBar i.rev) (strandCoupon f₃) (vertexAt D i.rev) (S.sigma i) := by
    rw [strandVertex, Fin.rev_rev]
  refine Eq.trans ?_ (congrArg (fun z : (A.X ⊗ B.X) ⊗ (Q.Xᘁ : C) ⟶ (E.X ⊗ (R.Xᘁ : C)) ⊗ S.X =>
    turnedBackIn A B Q i ≫ (z ⊗ₘ (D.T ◁ closedVertex D i.rev ⊗≫
        vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) D.T).hom ⊗≫ closedVertex D i ▷ D.T ⊗≫
          𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)))) ≫ turnedBackOut E R S i) hF.symm)
  rw [hs, e]
  simp only [turnedBackIn, turnedBackOut, MonoidalCategory.tensorHom_def]
  monoidal

set_option maxHeartbeats 1000000 in
/-- **Two vertices with strands**, one with bent legs, the other way up. -/
theorem bentStrandVertexBar_two [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (i : Fin 2) (f₆ : A ⊗ B ⟶ E ⊗ V) (f₅ : R ⊗ V ⟶ S ⊗ Q) :
    𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) ⊗≫
      strandVertex i.rev f₆ ▷ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)) ⊗≫
      (E.X ⊗ D.T) ◁ bentStrandVertexBar i f₅ ⊗≫
      𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) =
    besideLines (turnedBackIn A B Q i)
      (𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i))
      (turnedBackOut E R S i)
      (f₆ ▷ (Qᘁ : D.CrossingObject) ≫ (α_ E V (Qᘁ : D.CrossingObject)).hom ≫
        E ◁ bentMorphismBar f₅ ≫ (α_ E (Rᘁ : D.CrossingObject) S).inv) := by
  obtain ⟨g₅, hg₅⟩ : ∃ g : V.X ⊗ (Q.Xᘁ : C) ⟶ (R.Xᘁ : C) ⊗ S.X,
      g = strandCoupon (bentMorphismBar f₅) := ⟨_, rfl⟩
  have hg : bendBottom (strandCapRight Q) (strandCupRight R) (strandCoupon f₅) = g₅ :=
    (strandCoupon_bendBottom hD f₅).symm.trans hg₅.symm
  have h₁ := bendBottom_vertex i hD f₅
  rw [hg] at h₁
  have h₂ : 𝟙 (D.T ⊗ (D.T ⊗ (Q.Xᘁ : C))) ⊗≫ vertexAt D i.rev ▷ (Q.Xᘁ : C) ⊗≫
      D.T ◁ dualSigmaBar Q i.rev ⊗≫ 𝟙 (D.T ⊗ ((Q.Xᘁ : C) ⊗ D.T)) =
        𝟙 (D.T ⊗ (D.T ⊗ (Q.Xᘁ : C))) ⊗≫ D.T ◁ dualSigmaBar Q i ⊗≫
          dualSigmaBar Q i.rev ▷ D.T ⊗≫ (Q.Xᘁ : C) ◁ vertexAt D i.rev ⊗≫ dualSigma Q i ▷ D.T ⊗≫
            𝟙 (D.T ⊗ ((Q.Xᘁ : C) ⊗ D.T)) := by
    have h := vertexAt_sigmaBar_back Q.dualObject i.rev
    rw [Fin.rev_rev] at h
    exact h
  have h₃ : g₅ ▷ D.T ≫ crossPair (dualSigma R i) (S.sigma i) =
      crossPair (V.sigma i) (dualSigma Q i) ≫ D.T ◁ g₅ := by
    rw [hg₅]; exact strandCoupon_sigma (bentMorphismBar f₅) i
  simp only [crossPair] at h₃
  replace h₁ := congrArg (fun z => 𝟙 (V.X ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) ⊗≫ z ⊗≫
    𝟙 ((D.Tᘁ : C) ⊗ ((R.Xᘁ : C) ⊗ (S.X ⊗ D.T)))) h₁
  replace h₃ := congrArg (fun z => 𝟙 (V.X ⊗ ((Q.Xᘁ : C) ⊗ D.T)) ⊗≫ z ⊗≫
    𝟙 (D.T ⊗ ((R.Xᘁ : C) ⊗ S.X))) h₃
  rw [MonoidalCategory.tensorHom_def'] at h₁
  have e := turned_two_opposite (m₅ := bentStrandVertexBar i f₅) (g₅ := g₅)
    (g₆ := strandCoupon f₆) (kb' := dualPassBar R i) (ks' := passDualBar S i)
    (kq' := dualPass Q i) (b' := dualSigma R i) (s' := S.sigma i) (v' := V.sigma i)
    (q' := dualSigma Q i) (e := B.sigmaBar i.rev) (q₀ := dualSigmaBar Q i.rev)
    (q₁ := dualSigmaBar Q i) (t₅ := bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i))
    (t₃ := vertexAt D i.rev)
    (Eq.trans (by rw [bentStrandVertexBar, strandVertex]) (h₁.trans (by monoidal))) h₂
    (Eq.trans (by monoidal) (h₃.symm.trans (by monoidal)))
  have hF : tripleCoupon (f₆ ▷ (Qᘁ : D.CrossingObject) ≫ (α_ E V (Qᘁ : D.CrossingObject)).hom ≫
        E ◁ bentMorphismBar f₅ ≫ (α_ E (Rᘁ : D.CrossingObject) S).inv) =
      strandCoupon f₆ ▷ (Q.Xᘁ : C) ≫ (α_ E.X V.X (Q.Xᘁ : C)).hom ≫ E.X ◁ g₅ ≫
        (α_ E.X (R.Xᘁ : C) S.X).inv := by
    rw [tripleCoupon_two, hg₅]
    rfl
  have hs : strandVertex i.rev f₆ =
      dressed (B.sigmaBar i.rev) (strandCoupon f₆) (vertexAt D i.rev) (V.sigma i) := by
    rw [strandVertex, Fin.rev_rev]
  refine Eq.trans ?_ (congrArg (fun z : (A.X ⊗ B.X) ⊗ (Q.Xᘁ : C) ⟶ (E.X ⊗ (R.Xᘁ : C)) ⊗ S.X =>
    turnedBackIn A B Q i ≫ (z ⊗ₘ (𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
      vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i))) ≫
          turnedBackOut E R S i) hF.symm)
  rw [hs, e]
  simp only [turnedBackIn, turnedBackOut, MonoidalCategory.tensorHom_def]
  monoidal

end FurtherTheorems.GeneralisedOrbifolds

end
