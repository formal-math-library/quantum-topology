/-
Turns of strands of `C_A` that a line passes.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.StrandTurns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DoubleDual
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Intertwiner

/-!
# Turns of strands past a line

A turn of a strand of `C_A` slides past a line that crosses it.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.dualSigma`, `dualSigmaBar`: the crossings of the dual of a
  strand.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandCup_sigmaBar`, `strandCapRight_sigma`.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A weighted cup passes a crossing. -/
theorem weightedCup_pass {X S T : C} [ExactPairing X S] {y : X ⟶ X} {s f : T ⊗ X ⟶ X ⊗ T}
    (e : T ◁ y ≫ s = f ≫ y ▷ T) :
    T ◁ (η_ X S ≫ y ▷ S) ⊗≫ s ▷ S ⊗≫ 𝟙 (X ⊗ (T ⊗ S)) =
      𝟙 _ ⊗≫ (η_ X S ≫ y ▷ S) ▷ T ⊗≫ X ◁ transpose X S f := by
  have h := coevaluation_transpose (S := S) f
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ X S ⊗≫ (T ◁ y ≫ s) ▷ S ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ η_ X S ≫ (α_ T X S).inv ≫ f ▷ S ≫
          (α_ X T S).hom) ⊗≫ y ▷ (T ⊗ S) ⊗≫ 𝟙 _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X S ▷ T ⊗≫ (X ◁ transpose X S f ≫ y ▷ (T ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [← h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A weighted cap passes a crossing. -/
theorem weightedCap_pass {X S T : C} [ExactPairing S X] {y : X ⟶ X} {s f : X ⊗ T ⟶ T ⊗ X}
    (e : s ≫ T ◁ y = y ▷ T ≫ f) :
    𝟙 ((X ⊗ T) ⊗ S) ⊗≫ s ▷ S ⊗≫ T ◁ (y ▷ S ≫ ε_ S X) =
      𝟙 _ ⊗≫ X ◁ transposeBack X S f ⊗≫ (y ▷ S ≫ ε_ S X) ▷ T ⊗≫ 𝟙 _ := by
  have h := transposeBack_evaluation (S := S) f
  calc
    _ = 𝟙 _ ⊗≫ (s ≫ T ◁ y) ▷ S ⊗≫ T ◁ ε_ S X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ y ▷ (T ⊗ S) ⊗≫ ((α_ X T S).inv ≫ f ▷ S ≫ (α_ T X S).hom ≫ T ◁ ε_ S X ≫
          (ρ_ T).hom ≫ (λ_ T).inv) ⊗≫ 𝟙 _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ (y ▷ (T ⊗ S) ≫ X ◁ transposeBack X S f) ⊗≫ ε_ S X ▷ T ⊗≫ 𝟙 _ := by
      rw [← h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Maps around a crossing move to those around its back bend. -/
theorem transposeBack_conj {X S Q Q' R R' : C} [ExactPairing S X] (g : R ⟶ Q)
    (f : X ⊗ Q ⟶ Q' ⊗ X) (h : Q' ⟶ R') :
    transposeBack X S (X ◁ g ≫ f ≫ h ▷ X) = g ▷ S ≫ transposeBack X S f ≫ S ◁ h := by
  unfold transposeBack
  calc
    _ = 𝟙 _ ⊗≫ (η_ S X ▷ (R ⊗ S) ≫ (S ⊗ X) ◁ (g ▷ S)) ⊗≫ S ◁ f ▷ S ⊗≫
        S ◁ (h ▷ (X ⊗ S) ≫ R' ◁ ε_ S X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange, ← whisker_exchange]; monoidal

variable [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X : D.CrossingObject) (i : Fin 2)

/-- The crossing of the dual of a strand. -/
def dualSigma : (X.Xᘁ : C) ⊗ D.T ⟶ D.T ⊗ (X.Xᘁ : C) := X.dualObject.sigma i

/-- The crossing back of the dual of a strand. -/
def dualSigmaBar : D.T ⊗ (X.Xᘁ : C) ⟶ (X.Xᘁ : C) ⊗ D.T := X.dualObject.sigmaBar i

/-- The cup of a strand lets a line pass. -/
theorem strandCup_sigmaBar :
    D.T ◁ strandCup X ⊗≫ X.sigmaBar i ▷ (X.Xᘁ : C) ⊗≫ 𝟙 (X.X ⊗ (D.T ⊗ (X.Xᘁ : C))) =
      𝟙 _ ⊗≫ strandCup X ▷ D.T ⊗≫ X.X ◁ dualSigma X i := by
  have hd : dualSigma X i = transpose X.X (X.Xᘁ : C) (X.flippedSigmaBar i) :=
    X.weighted_dualTau i
  rw [hd]
  refine weightedCup_pass ?_
  rw [flippedSigmaBar_eq]
  simp only [Category.assoc, ← comp_whiskerRight]
  simp

/-- The cap of a strand lets a line pass. -/
theorem strandCapRight_sigma :
    𝟙 ((X.X ⊗ D.T) ⊗ (X.Xᘁ : C)) ⊗≫ X.sigma i ▷ (X.Xᘁ : C) ⊗≫ D.T ◁ strandCapRight X =
      𝟙 _ ⊗≫ X.X ◁ dualSigmaBar X i ⊗≫ strandCapRight X ▷ D.T ⊗≫ 𝟙 _ := by
  let _ := TensorCat.twistedPairing θ X.X
  have hd : dualSigmaBar X i = transposeBack X.X (X.Xᘁ : C)
      (X.X ◁ (D.sheetWeight i).hom ≫ X.tau i ≫ D.leftWeight.hom ▷ X.X) := by
    rw [transposeBack_conj, ← dualTauBar_eq_transposeBack]; rfl
  have ht := X.isCrossing_tau i
  have h1 : X.tau i ≫ D.leftWeight.hom ▷ X.X = X.leftWeight.hom ▷ D.T ≫ X.tau i := by
    have e := actLeftBy_naturality (X.tau_left i).symm D.psi.hom
    rw [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at e
    exact e.symm
  have h2 : X.X ◁ (D.sheetWeight i).hom ≫ X.tau i = X.tau i ≫ D.T ◁ X.rightWeight.hom :=
    crossing_actRightBy ht _
  have h3 : X.tau i ≫ (D.sheetWeight i).hom ▷ X.X = X.tau i ≫ D.T ◁ X.leftWeight.hom :=
    (crossing_actLeftBy ht D.isCentralEnd_psi).symm
  have h4 : X.rightWeight.hom ▷ D.T ≫ X.tau i = X.X ◁ D.leftWeight.hom ≫ X.tau i :=
    X.rightWeight_comp ht.below_comp
  rw [hd, strandCapRight, ← twistedPairing_evaluation]
  refine weightedCap_pass ?_
  have hc : X.leftWeight.inv ≫ X.rightWeight.hom ≫ X.leftWeight.hom = X.rightWeight.hom := by
    rw [show X.rightWeight.hom ≫ X.leftWeight.hom = X.leftWeight.hom ≫ X.rightWeight.hom from
      X.psi_comm_left _, Iso.inv_hom_id_assoc]
  calc
    _ = (X.X ◁ D.leftWeight.hom ≫ X.tau i) ≫ (D.sheetWeight i).hom ▷ X.X ≫
        D.T ◁ (X.leftWeight.inv ≫ X.rightWeight.hom) := by
      simp only [sigma, weighted, Category.assoc]
    _ = X.rightWeight.hom ▷ D.T ≫ X.tau i ≫ D.T ◁ X.rightWeight.hom := by
      rw [← h4, Category.assoc, reassoc_of% h3, ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [reassoc_of% h2, whisker_exchange, reassoc_of% h1, ← comp_whiskerRight_assoc,
        Category.assoc, hc]

end FurtherTheorems.GeneralisedOrbifolds

end
