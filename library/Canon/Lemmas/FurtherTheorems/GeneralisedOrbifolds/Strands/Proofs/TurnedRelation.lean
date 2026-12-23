/-
The relations of vertices with strands in the turned patterns.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.TurnedLines
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.VertexTurnedOpposite

/-!
# The relations of vertices with strands in the turned patterns

Three vertices with strands of `C_A`, of which the outer ones are closed, and two, of which one has
bent legs, are one linear function of the composites of their coupons in `C_A`, up to the weight
`ψ⁴` of the region that the turned line bounds.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_turned`, `exists_turned_opposite`: the relation and that
  the other way up, for both signs.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject) (i : Fin 2)

/-- A crossing keeps the weight of the sheet that the strand does not cross onto. -/
theorem weightAt_sigma :
    X.X ◁ D.weightAt i ≫ X.sigma i.rev = X.sigma i.rev ≫ D.weightAt i ▷ X.X := by
  have e := (X.isCrossing_sigma i.rev).whiskerLeft_actRightBy_rev D.psi.hom
  rw [Fin.rev_rev] at e
  change X.X ◁ (D.sheetWeight i).hom ≫ _ = _ ≫ (D.sheetWeight i).hom ▷ X.X at e
  rw [weightAt_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, e, reassoc_of% e,
    comp_whiskerRight]

/-- The weight of the sheet that a strand does not cross onto stays on the turned line. -/
theorem weightAt_passDual : ((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ X.X ≫ passDual X i.rev =
    passDual X i.rev ≫ X.X ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) := by
  have h : X.X ◁ (D.weightAt i ≫ D.weightAt i) ≫ X.sigma i.rev =
      X.sigma i.rev ≫ (D.weightAt i ≫ D.weightAt i) ▷ X.X := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, weightAt_sigma,
      reassoc_of% weightAt_sigma, comp_whiskerRight]
  rw [passDual_eq, ← whisker_exchange_assoc, ← reassoc_of% bendCrossing_whiskerRight, ← h,
    whiskerLeft_bendCrossing, Category.assoc, Category.assoc, Category.assoc, whisker_exchange]

variable (A B E Q R S : D.CrossingObject)

/-- The weight of the region on the turned line, below the strands that move to the left. -/
theorem turnedIn_weightAt :
    turnedIn E R S i ≫ ((E.X ⊗ (R.Xᘁ : C)) ⊗ S.X) ◁
        (D.T ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ D.T) =
      (E.X ⊗ D.T) ◁ (((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ (R.Xᘁ : C)) ▷ (S.X ⊗ D.T) ≫
        turnedIn E R S i := by
  have hS := weightAt_passDual S i
  have hR : ((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ (R.Xᘁ : C) ≫ dualPass R i.rev =
      dualPass R i.rev ≫ (R.Xᘁ : C) ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) :=
    weightAt_passDual R.dualObject i
  generalize ((D.weightAt i ≫ D.weightAt i)ᘁ) = w at hS hR ⊢
  unfold turnedIn
  calc
    _ = 𝟙 _ ⊗≫ (E.X ⊗ D.T) ◁ dualPass R i.rev ▷ (S.X ⊗ D.T) ⊗≫
        E.X ◁ dualSigmaBar R i.rev ▷ ((D.Tᘁ : C) ⊗ (S.X ⊗ D.T)) ⊗≫
          (E.X ⊗ ((R.Xᘁ : C) ⊗ D.T)) ◁ passDual S i.rev ▷ D.T ⊗≫
            (E.X ⊗ (R.Xᘁ : C)) ◁ (S.sigmaBar i.rev ▷ (D.Tᘁ : C) ≫ (S.X ⊗ D.T) ◁ w) ▷ D.T ⊗≫
              𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (E.X ⊗ D.T) ◁ dualPass R i.rev ▷ (S.X ⊗ D.T) ⊗≫
        E.X ◁ dualSigmaBar R i.rev ▷ ((D.Tᘁ : C) ⊗ (S.X ⊗ D.T)) ⊗≫
          (E.X ⊗ ((R.Xᘁ : C) ⊗ D.T)) ◁ (passDual S i.rev ≫ S.X ◁ w) ▷ D.T ⊗≫
            (E.X ⊗ (R.Xᘁ : C)) ◁ S.sigmaBar i.rev ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E.X ⊗ D.T) ◁ dualPass R i.rev ▷ (S.X ⊗ D.T) ⊗≫
        E.X ◁ (dualSigmaBar R i.rev ▷ (D.Tᘁ : C) ≫ ((R.Xᘁ : C) ⊗ D.T) ◁ w) ▷ (S.X ⊗ D.T) ⊗≫
          (E.X ⊗ ((R.Xᘁ : C) ⊗ D.T)) ◁ passDual S i.rev ▷ D.T ⊗≫
            (E.X ⊗ (R.Xᘁ : C)) ◁ S.sigmaBar i.rev ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← hS]; monoidal
    _ = 𝟙 _ ⊗≫ (E.X ⊗ D.T) ◁ (dualPass R i.rev ≫ (R.Xᘁ : C) ◁ w) ▷ (S.X ⊗ D.T) ⊗≫
        E.X ◁ dualSigmaBar R i.rev ▷ ((D.Tᘁ : C) ⊗ (S.X ⊗ D.T)) ⊗≫
          (E.X ⊗ ((R.Xᘁ : C) ⊗ D.T)) ◁ passDual S i.rev ▷ D.T ⊗≫
            (E.X ⊗ (R.Xᘁ : C)) ◁ S.sigmaBar i.rev ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← hR]; monoidal

/-- The weight of the region on the turned line, below the strands that move to the left, the other
way up. -/
theorem turnedBackIn_weightAt :
    turnedBackIn A B Q i ≫ ((A.X ⊗ B.X) ⊗ (Q.Xᘁ : C)) ◁
        (D.T ◁ D.T ◁ ((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ)) =
      (A.X ⊗ D.T) ◁ (B.X ⊗ D.T) ◁ (((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) ▷ (Q.Xᘁ : C)) ≫
        turnedBackIn A B Q i := by
  have hQ : ((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) ▷ (Q.Xᘁ : C) ≫ dualPass Q i =
      dualPass Q i ≫ (Q.Xᘁ : C) ◁ ((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) := by
    have h := weightAt_passDual Q.dualObject i.rev
    rw [Fin.rev_rev] at h
    exact h
  generalize ((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) = w at hQ ⊢
  unfold turnedBackIn
  calc
    _ = 𝟙 _ ⊗≫ (A.X ⊗ (D.T ⊗ (B.X ⊗ D.T))) ◁ dualPass Q i ⊗≫
        (A.X ⊗ (D.T ⊗ B.X)) ◁ dualSigmaBar Q i ▷ (D.Tᘁ : C) ⊗≫
          A.X ◁ B.sigmaBar i.rev ▷ ((Q.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
            (A.X ⊗ B.X) ◁ (dualSigmaBar Q i.rev ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
              ((Q.Xᘁ : C) ⊗ D.T) ◁ (D.T ◁ w)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A.X ⊗ (D.T ⊗ (B.X ⊗ D.T))) ◁ dualPass Q i ⊗≫
        (A.X ⊗ (D.T ⊗ B.X)) ◁ dualSigmaBar Q i ▷ (D.Tᘁ : C) ⊗≫
          A.X ◁ (B.sigmaBar i.rev ▷ ((Q.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))) ≫
            (B.X ⊗ D.T) ◁ ((Q.Xᘁ : C) ◁ (D.T ◁ w))) ⊗≫
            (A.X ⊗ B.X) ◁ dualSigmaBar Q i.rev ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A.X ⊗ (D.T ⊗ (B.X ⊗ D.T))) ◁ dualPass Q i ⊗≫
        (A.X ⊗ (D.T ⊗ B.X)) ◁ (dualSigmaBar Q i ▷ (D.Tᘁ : C) ≫ ((Q.Xᘁ : C) ⊗ D.T) ◁ w) ⊗≫
          A.X ◁ B.sigmaBar i.rev ▷ ((Q.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
            (A.X ⊗ B.X) ◁ dualSigmaBar Q i.rev ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A.X ⊗ (D.T ⊗ (B.X ⊗ D.T))) ◁ (dualPass Q i ≫ (Q.Xᘁ : C) ◁ w) ⊗≫
        (A.X ⊗ (D.T ⊗ B.X)) ◁ dualSigmaBar Q i ▷ (D.Tᘁ : C) ⊗≫
          A.X ◁ B.sigmaBar i.rev ▷ ((Q.Xᘁ : C) ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
            (A.X ⊗ B.X) ◁ dualSigmaBar Q i.rev ▷ (D.T ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← hQ]; monoidal

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- A weight of the lines below a coupon of strands. -/
theorem besideLines_weight {X Y Z X' Y' Z' : D.CrossingObject} {L L' M N : C}
    {p : M ⟶ ((X.X ⊗ Y.X) ⊗ Z.X) ⊗ L} {w : L ⟶ L} {W : M ⟶ M}
    (h : p ≫ ((X.X ⊗ Y.X) ⊗ Z.X) ◁ w = W ≫ p) (t : L ⟶ L')
    (q : ((X'.X ⊗ Y'.X) ⊗ Z'.X) ⊗ L' ⟶ N) (F : (X ⊗ Y) ⊗ Z ⟶ (X' ⊗ Y') ⊗ Z') :
    besideLines p (w ≫ t) q F = W ≫ besideLines p t q F := by
  simp only [besideLines, LinearMap.coe_mk, AddHom.coe_mk, MonoidalCategory.tensorHom_def',
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h]

/-- **Vertices with strands in the turned patterns**: both sides are one linear function of the
composite of their coupons, up to the weight of a region. -/
theorem exists_turned :
    ∃ Φ : ((E ⊗ (Rᘁ : D.CrossingObject)) ⊗ S ⟶ (A ⊗ B) ⊗ (Qᘁ : D.CrossingObject)) →ₗ[k]
        ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T)) ⟶
          (A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))),
      (∀ {F G Z : D.CrossingObject} (f₁ : E ⊗ Z ⟶ G ⊗ R) (f₃ : G ⊗ S ⟶ A ⊗ F)
          (f₄ : F ⊗ Q ⟶ B ⊗ Z),
        𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) ⊗≫
          crossedStrandVertex i f₁ ▷ (S.X ⊗ D.T) ⊗≫
          (G.X ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) (S.X ⊗ D.T)
            ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C))).hom ⊗≫
          strandVertex i.rev f₃ ▷ ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C)) ⊗≫
          (A.X ⊗ D.T) ◁ crossedStrandVertex i.rev f₄ ⊗≫
          𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) =
        (E.X ⊗ D.T) ◁ (((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ (R.Xᘁ : C)) ▷ (S.X ⊗ D.T) ≫
          Φ (crossedMorphism i f₁ ▷ S ≫ (α_ G (Zᘁ : D.CrossingObject) S).hom ≫
            G ◁ (crossLeftwards (decide (i = 0)) S (Zᘁ : D.CrossingObject)).hom ≫
            (α_ G S (Zᘁ : D.CrossingObject)).inv ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
            (α_ A F (Zᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
            (α_ A B (Qᘁ : D.CrossingObject)).inv)) ∧
      ∀ {V : D.CrossingObject} (f₅ : S ⊗ Q ⟶ R ⊗ V) (f₆ : E ⊗ V ⟶ A ⊗ B),
        𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) ⊗≫
          (E.X ⊗ D.T) ◁ bentStrandVertex i f₅ ⊗≫
          strandVertex i.rev f₆ ▷ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)) ⊗≫
          𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) =
        Φ (((α_ E (Rᘁ : D.CrossingObject) S).hom ≫ E ◁ bentMorphism f₅ ≫
          (α_ E V (Qᘁ : D.CrossingObject)).inv) ≫ f₆ ▷ (Qᘁ : D.CrossingObject)) := by
  refine ⟨besideLines (turnedIn E R S i)
    (D.T ◁ bendTop (lineCap D) (lineCup D) (vertexAt D i) ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C)))) (turnedOut A B Q i), ?_, bentStrandVertex_two i⟩
  intro F G Z f₁ f₃ f₄
  have hT : 𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ closedVertex D i ▷ D.T ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) D.T (D.Tᘁ : C)).hom ⊗≫
        vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ closedVertex D i.rev =
      D.T ◁ ((D.weightAt i ≫ D.weightAt i)ᘁ) ▷ D.T ≫
        (D.T ◁ bendTop (lineCap D) (lineCup D) (vertexAt D i) ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
          𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C)))) :=
    Eq.trans (by monoidal) ((closedVertex_top D i).trans (by monoidal))
  rw [crossedStrandVertex_three, hT]
  exact besideLines_weight (turnedIn_weightAt i E R S) _ _ _

/-- **Vertices with strands in the turned patterns**, the other way up: both sides are one linear
function of the composite of their coupons, up to the weight of a region. -/
theorem exists_turned_opposite [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple) :
    ∃ Φ : ((A ⊗ B) ⊗ (Qᘁ : D.CrossingObject) ⟶ (E ⊗ (Rᘁ : D.CrossingObject)) ⊗ S) →ₗ[k]
        ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C))) ⟶
          (E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))),
      (∀ {F G Z : D.CrossingObject} (f₄ : B ⊗ Z ⟶ F ⊗ Q) (f₃ : A ⊗ F ⟶ G ⊗ S)
          (f₁ : G ⊗ R ⟶ E ⊗ Z),
        𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) ⊗≫
          (A.X ⊗ D.T) ◁ crossedStrandVertex i.rev f₄ ⊗≫
          strandVertex i.rev f₃ ▷ ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C)) ⊗≫
          (G.X ⊗ D.T) ◁ (crossLeftwards (decide (i = 0)) ((D.Tᘁ : C) ⊗ (Z.Xᘁ : C))
            (S.X ⊗ D.T)).hom ⊗≫ crossedStrandVertex i f₁ ▷ (S.X ⊗ D.T) ⊗≫
          𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) =
        (A.X ⊗ D.T) ◁ (B.X ⊗ D.T) ◁ (((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) ▷ (Q.Xᘁ : C)) ≫
          Φ (((α_ A B (Qᘁ : D.CrossingObject)).hom ≫ A ◁ crossedMorphism i.rev f₄ ≫
            (α_ A F (Zᘁ : D.CrossingObject)).inv) ≫ f₃ ▷ (Zᘁ : D.CrossingObject) ≫
            (α_ G S (Zᘁ : D.CrossingObject)).hom ≫
            G ◁ (crossLeftwards (decide (i = 0)) (Zᘁ : D.CrossingObject) S).hom ≫
            (α_ G (Zᘁ : D.CrossingObject) S).inv ≫ crossedMorphism i f₁ ▷ S)) ∧
      ∀ {V : D.CrossingObject} (f₆ : A ⊗ B ⟶ E ⊗ V) (f₅ : R ⊗ V ⟶ S ⊗ Q),
        𝟙 ((A.X ⊗ D.T) ⊗ ((B.X ⊗ D.T) ⊗ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)))) ⊗≫
          strandVertex i.rev f₆ ▷ ((D.Tᘁ : C) ⊗ (Q.Xᘁ : C)) ⊗≫
          (E.X ⊗ D.T) ◁ bentStrandVertexBar i f₅ ⊗≫
          𝟙 ((E.X ⊗ D.T) ⊗ (((D.Tᘁ : C) ⊗ (R.Xᘁ : C)) ⊗ (S.X ⊗ D.T))) =
        Φ (f₆ ▷ (Qᘁ : D.CrossingObject) ≫ (α_ E V (Qᘁ : D.CrossingObject)).hom ≫
          E ◁ bentMorphismBar f₅ ≫ (α_ E (Rᘁ : D.CrossingObject) S).inv) := by
  refine ⟨besideLines (turnedBackIn A B Q i)
    (𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i)) (turnedBackOut E R S i),
    ?_, bentStrandVertexBar_two hD i⟩
  intro F G Z f₄ f₃ f₁
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have h := closedVertex_bottom D i.rev
  rw [Fin.rev_rev, hd, crossLeftwards_not_inv] at h
  have hT : D.T ◁ closedVertex D i.rev ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) (D.Tᘁ : C) D.T).hom ⊗≫ closedVertex D i ▷ D.T ⊗≫
          𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) =
      D.T ◁ D.T ◁ ((D.weightAt i.rev ≫ D.weightAt i.rev)ᘁ) ≫
        (𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) ⊗≫ vertexAt D i.rev ▷ (D.Tᘁ : C) ⊗≫
        D.T ◁ bendBottom (lineCapRight D) (lineCupRight D) (vertexAt D i)) :=
    Eq.trans (by monoidal) (h.trans (by monoidal))
  rw [crossedStrandVertex_three_opposite, hT]
  exact besideLines_weight (turnedBackIn_weightAt i A B Q) _ _ _

end FurtherTheorems.GeneralisedOrbifolds

end
