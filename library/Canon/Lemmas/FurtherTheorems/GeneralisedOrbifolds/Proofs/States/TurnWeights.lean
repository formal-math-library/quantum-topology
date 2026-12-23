/-
Turns of lines with strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.OneFourBalls
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedColours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Legs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.TurnedRelation
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# Turns of lines with strands

The turn of a line with a strand is that of the line around that of the strand, up to an
automorphism of both lines by powers of `ψ`.  Beside a point with strands these powers are those at
its edges.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.turnWeight`: the weight of a turn of a line with a strand.
* `FurtherTheorems.GeneralisedOrbifolds.closedExponent`, `bentExponent`: the exponents of a point with
  turned legs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.turnWeight_cup`, `turnWeight_cap`, `turnWeight_cupRight`,
  `turnWeight_capRight`: the turns of a line with a strand.
* `FurtherTheorems.GeneralisedOrbifolds.turnWeight_comp_strandPoint`: the weights of turns beside a
  point.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A turn and its turn back determine the turn. -/
theorem turn_unique {X X' : C} {e : X ⊗ X' ⟶ 𝟙_ C} {c c' : 𝟙_ C ⟶ X' ⊗ X}
    (h : c ▷ X' ⊗≫ X' ◁ e = ⊗𝟙.hom) (h' : X ◁ c' ⊗≫ e ▷ X = ⊗𝟙.hom) : c' = c := by
  calc
    c' = 𝟙 _ ⊗≫ c' ⊗≫ (c ▷ X' ⊗≫ X' ◁ e) ▷ X ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c' ≫ c ▷ (X' ⊗ X)) ⊗≫ X' ◁ e ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ X' ◁ (X ◁ c' ⊗≫ e ▷ X) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = c := by rw [h']; monoidal

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (X Y : C)

omit [BraidedCategory C] in
/-- The turn of a product is that of the first factor around that of the second. -/
theorem nestedCup_coevaluation :
    nestedCup (η_ X (Xᘁ : C)) (η_ Y (Yᘁ : C)) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) := by
  refine Eq.trans (congrArg (· ≫ _) ?_)
    (PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv
      (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C))))
  rw [ExactPairing.tensor_coevaluation, nestedCup]
  monoidal

omit [BraidedCategory C] in
/-- The turn back of a product is that of the first factor inside that of the second. -/
theorem nestedCap_evaluation :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      nestedCap (ε_ X (Xᘁ : C)) (ε_ Y (Yᘁ : C)) := by
  refine (FieldTheoryResults.Orbifold.rightDualTensorIso_inv_evaluation X Y).trans ?_
  rw [ExactPairing.tensor_evaluation, nestedCap]

/-- The turn back of a product on the other side. -/
theorem nestedCapRight_evaluationTwisted (hθ : TensorCat.IsTwist θ) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ evaluationTwisted θ (X ⊗ Y) =
      nestedCapRight (evaluationTwisted θ X) (evaluationTwisted θ Y) := by
  rw [evaluationTwisted_eq, evaluationTwisted_eq, evaluationTwisted_eq]
  refine (TensorCat.twistedPairing_tensor_evaluation hθ X Y).trans ?_
  rw [@ExactPairing.tensor_evaluation, nestedCapRight]

/-- The turn of a product on the other side. -/
theorem nestedCup_coevaluationTwisted (hθ : TensorCat.IsRibbon θ) :
    nestedCup (TensorCat.coevaluationTwisted θ Y) (TensorCat.coevaluationTwisted θ X) ≫
        (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) = TensorCat.coevaluationTwisted θ (X ⊗ Y) := by
  refine turn_unique (twisted_zigzag hθ (X ⊗ Y)) ?_
  have hX := twisted_zigzag' hθ X
  have hY := twisted_zigzag' hθ Y
  have h := nestedCapRight_evaluationTwisted X Y hθ.1
  generalize evaluationTwisted θ (X ⊗ Y) = e at *
  generalize (rightDualTensorIso X Y).inv = k at *
  generalize evaluationTwisted θ X = eX at *
  generalize evaluationTwisted θ Y = eY at *
  generalize TensorCat.coevaluationTwisted θ X = cX at *
  generalize TensorCat.coevaluationTwisted θ Y = cY at *
  calc
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ nestedCup cY cX ⊗≫ ((X ⊗ Y) ◁ k ≫ e) ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cY ⊗≫ (X ⊗ (Y ⊗ (Yᘁ : C))) ◁ cX ▷ Y ⊗≫
        X ◁ eY ▷ ((Xᘁ : C) ⊗ (X ⊗ Y)) ⊗≫ eX ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by
      rw [h, nestedCup, nestedCapRight]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Y) ◁ cY ⊗≫ X ◁ ((Y ⊗ (Yᘁ : C)) ◁ cX ≫ eY ▷ ((Xᘁ : C) ⊗ X)) ▷ Y ⊗≫
        eX ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ cY ⊗≫ eY ▷ Y) ⊗≫ (X ◁ cX ⊗≫ eX ▷ X) ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hX, hY]; monoidal

end Duals

section Weights

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' T T' : C} (u : X ⟶ X) (l : T ⟶ T)

/-- Maps on the two lines of a turn. -/
theorem nestedCup_comp_whiskerRight (c : 𝟙_ C ⟶ X ⊗ X') (d : 𝟙_ C ⟶ T ⊗ T') :
    nestedCup (c ≫ u ▷ X') (d ≫ l ▷ T') = nestedCup c d ≫ (u ⊗ₘ l) ▷ (T' ⊗ X') := by
  rw [nestedCup, nestedCup, MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ c ⊗≫ (u ▷ 𝟙_ C ≫ X ◁ (d ≫ l ▷ T')) ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Maps on the two lines of a turn on the other side. -/
theorem nestedCup_comp_whiskerLeft (c : 𝟙_ C ⟶ T' ⊗ T) (d : 𝟙_ C ⟶ X' ⊗ X) :
    nestedCup (c ≫ T' ◁ l) (d ≫ X' ◁ u) = nestedCup c d ≫ (T' ⊗ X') ◁ (u ⊗ₘ l) := by
  rw [nestedCup, nestedCup, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ c ⊗≫ T' ◁ (𝟙_ C ◁ l ≫ (d ≫ X' ◁ u) ▷ T) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Maps on the two lines of a turn back. -/
theorem whiskerLeft_comp_nestedCap (e : X' ⊗ X ⟶ 𝟙_ C) (d : T' ⊗ T ⟶ 𝟙_ C) :
    nestedCap (X' ◁ u ≫ e) (T' ◁ l ≫ d) = (T' ⊗ X') ◁ (u ⊗ₘ l) ≫ nestedCap e d := by
  rw [nestedCap, nestedCap, MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ T' ◁ ((X' ◁ u ≫ e) ▷ T ≫ 𝟙_ C ◁ l) ⊗≫ d := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Maps on the two lines of a turn back on the other side. -/
theorem whiskerRight_comp_nestedCapRight (e : X ⊗ X' ⟶ 𝟙_ C) (d : T ⊗ T' ⟶ 𝟙_ C) :
    nestedCapRight (u ▷ X' ≫ e) (l ▷ T' ≫ d) = (u ⊗ₘ l) ▷ (T' ⊗ X') ≫ nestedCapRight e d := by
  rw [nestedCapRight, nestedCapRight, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ (l ▷ T' ≫ d) ≫ u ▷ 𝟙_ C) ▷ X' ⊗≫ e := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Weights

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X : D.CrossingObject)

/-- The weight of a turn of a line with a strand. -/
def turnWeight : Aut (X.X ⊗ D.T) :=
  (X.leftWeight.symm ≪≫ X.rightWeight) ⊗ᵢ lineWeight D

/-- The cup of a line with a strand. -/
theorem turnWeight_cup : nestedCup (strandCup X) (lineCup D) ≫
    ((turnWeight X).inv ⊗ₘ (rightDualTensorIso X.X D.T).inv) =
      η_ (X.X ⊗ D.T) ((X.X ⊗ D.T)ᘁ : C) := by
  have h : (X.leftWeight.inv ≫ X.rightWeight.hom ⊗ₘ (lineWeight D).hom) ≫ (turnWeight X).inv =
      𝟙 _ := (turnWeight X).hom_inv_id
  rw [strandCup, lineCup, nestedCup_comp_whiskerRight, ← nestedCup_coevaluation,
    MonoidalCategory.tensorHom_def (turnWeight X).inv, Category.assoc, ← comp_whiskerRight_assoc, h,
    id_whiskerRight, Category.id_comp]

/-- The cap of a line with a strand on the right. -/
theorem turnWeight_capRight :
    ((turnWeight X).hom ⊗ₘ (rightDualTensorIso X.X D.T).inv) ≫ evaluationTwisted θ (X.X ⊗ D.T) =
      nestedCapRight (strandCapRight X) (lineCapRight D) := by
  rw [strandCapRight, lineCapRight, whiskerRight_comp_nestedCapRight,
    ← nestedCapRight_evaluationTwisted _ _ D.isRibbon.1,
    MonoidalCategory.tensorHom_def (turnWeight X).hom, Category.assoc]
  rfl

/-- The cap of a line with a strand. -/
theorem turnWeight_cap :
    ((rightDualTensorIso X.X D.T).inv ⊗ₘ (turnWeight X).inv) ≫
        ε_ (X.X ⊗ D.T) ((X.X ⊗ D.T)ᘁ : C) = nestedCap (strandCap X) (lineCap D) := by
  rw [strandCap, lineCap, whiskerLeft_comp_nestedCap, ← nestedCap_evaluation,
    MonoidalCategory.tensorHom_def' _ (turnWeight X).inv, Category.assoc]
  rfl

/-- The cup of a line with a strand on the left. -/
theorem turnWeight_cupRight : nestedCup (lineCupRight D) (strandCupRight X) ≫
    ((rightDualTensorIso X.X D.T).inv ⊗ₘ (turnWeight X).hom) =
      TensorCat.coevaluationTwisted θ (X.X ⊗ D.T) := by
  have h : (X.rightWeight.inv ≫ X.leftWeight.hom ⊗ₘ (lineWeight D).inv) ≫ (turnWeight X).hom =
      𝟙 _ := (turnWeight X).inv_hom_id
  rw [strandCupRight, lineCupRight, nestedCup_comp_whiskerLeft,
    ← nestedCup_coevaluationTwisted _ _ D.isRibbon,
    MonoidalCategory.tensorHom_def' _ (turnWeight X).hom, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- `ψ` on the strand and `ψ⁻¹` on the line, in the region between them. -/
def stripWeight : Aut (X.X ⊗ D.T) :=
  X.rightWeight ⊗ᵢ D.leftWeight.symm

/-- Weights of the regions beside a line pass the contraction of the strand and the line. -/
theorem strandWeight_below (x : Fin 3 → ℤ) :
    (strandWeight X x).hom ≫ X.below = X.below ≫ (strandWeight X x).hom := by
  let S : Subgroup (Aut (X.X ⊗ D.T)) :=
    { carrier := {φ | φ.hom ≫ X.below = X.below ≫ φ.hom}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at *
        change (b.hom ≫ a.hom) ≫ _ = _ ≫ b.hom ≫ a.hom
        rw [Category.assoc, ha, reassoc_of% hb]
      one_mem' := (Category.id_comp _).trans (Category.comp_id _).symm
      inv_mem' := fun {a} ha => by
        let a' : X.X ⊗ D.T ≅ X.X ⊗ D.T := a
        change a'.hom ≫ X.below = X.below ≫ a'.hom at ha
        change a'.inv ≫ X.below = X.below ≫ a'.inv
        rw [Iso.inv_comp_eq, reassoc_of% ha, Iso.hom_inv_id, Category.comp_id] }
  have h : ∀ a, strandRegion X a ∈ S := fun a => by
    fin_cases a
    · exact whiskerRight_comp_contraction D (actLeftBy_actRight X.bimodule.actLeft_actRight _)
    · exact whiskerLeft_comp_contraction D (D.actLeft_sheetWeight 1)
    · exact whiskerLeft_comp_contraction D (D.actLeft_sheetWeight 0)
  exact S.mul_mem (S.mul_mem (S.zpow_mem (h 0) _) (S.zpow_mem (h 1) _)) (S.zpow_mem (h 2) _)

/-- The region between a strand and its line has one weight. -/
theorem stripWeight_below :
    (stripWeight X).hom ≫ X.below = X.below ∧ X.below ≫ (stripWeight X).hom = X.below := by
  have h := X.rightWeight_comp X.below_below
  have h₁ : X.rightWeight.hom ▷ D.T ≫ X.below = X.below ≫ X.rightWeight.hom ▷ D.T :=
    whiskerRight_comp_contraction D
      (whiskerRight_actRightBy X.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right)
  have h₂ : X.X ◁ D.leftWeight.hom ≫ X.below = X.below ≫ X.X ◁ D.leftWeight.hom :=
    whiskerLeft_comp_contraction D D.actLeft_leftWeight
  have e : (stripWeight X).hom = X.rightWeight.hom ▷ D.T ≫ X.X ◁ D.leftWeight.inv :=
    MonoidalCategory.tensorHom_def _ _
  have e' : (stripWeight X).hom = X.X ◁ D.leftWeight.inv ≫ X.rightWeight.hom ▷ D.T :=
    MonoidalCategory.tensorHom_def' _ _
  constructor
  · rw [e', Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [e, ← reassoc_of% h₁, reassoc_of% h, reassoc_of% h₂, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The weight of a turn is that of the regions beside the line, and of the region between the
strand and the line. -/
theorem turnWeight_eq : turnWeight X = strandWeight X ![-1, 1, 1] * stripWeight X := by
  have hc : X.rightWeight.hom ≫ X.leftWeight.inv = X.leftWeight.inv ≫ X.rightWeight.hom :=
    actRightBy_naturality (actLeftBy_actRight X.bimodule.actLeft_actRight D.psi.inv) D.psi.hom
  refine Iso.ext ?_
  have h : (strandWeight X ![-1, 1, 1]).hom = (X.X ◁ (D.sheetWeight 0).hom ≫
      X.X ◁ (D.sheetWeight 1).hom) ≫ X.leftWeight.inv ▷ D.T := by
    change (strandRegion X 0 ^ (-1 : ℤ) * strandRegion X 1 ^ (1 : ℤ) *
      strandRegion X 2 ^ (1 : ℤ)).hom = _
    rw [zpow_neg_one, zpow_one, zpow_one]
    exact (Category.assoc _ _ _).symm
  change (X.leftWeight.inv ≫ X.rightWeight.hom ⊗ₘ D.leftWeight.inv ≫ (D.sheetWeight 0).hom ≫
    (D.sheetWeight 1).hom) = (X.rightWeight.hom ⊗ₘ D.leftWeight.inv) ≫
      (strandWeight X ![-1, 1, 1]).hom
  rw [h, ← hc, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def']
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]

/-- The region between a strand and its line is none of the others. -/
theorem commute_stripWeight (x : Fin 3 → ℤ) : Commute (strandWeight X x) (stripWeight X) := by
  have hc : X.rightWeight.hom ≫ X.leftWeight.hom = X.leftWeight.hom ≫ X.rightWeight.hom :=
    actRightBy_naturality (actLeftBy_actRight X.bimodule.actLeft_actRight D.psi.hom) D.psi.hom
  have hs : ∀ i, D.leftWeight.inv ≫ (D.sheetWeight i).hom =
      (D.sheetWeight i).hom ≫ D.leftWeight.inv := fun i => by
    rw [Iso.inv_comp_eq, reassoc_of% D.leftWeight_sheetWeight i, Iso.hom_inv_id, Category.comp_id]
  have h : ∀ a, Commute (strandRegion X a) (stripWeight X) := fun a => by
    refine Iso.ext ?_
    fin_cases a
    · change (X.rightWeight.hom ⊗ₘ D.leftWeight.inv) ≫ X.leftWeight.hom ▷ D.T =
        X.leftWeight.hom ▷ D.T ≫ (X.rightWeight.hom ⊗ₘ D.leftWeight.inv)
      rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, hc]
    · change (X.rightWeight.hom ⊗ₘ D.leftWeight.inv) ≫ X.X ◁ (D.sheetWeight 1).hom =
        X.X ◁ (D.sheetWeight 1).hom ≫ (X.rightWeight.hom ⊗ₘ D.leftWeight.inv)
      rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, hs]
    · change (X.rightWeight.hom ⊗ₘ D.leftWeight.inv) ≫ X.X ◁ (D.sheetWeight 0).hom =
        X.X ◁ (D.sheetWeight 0).hom ≫ (X.rightWeight.hom ⊗ₘ D.leftWeight.inv)
      rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, hs]
  exact (((h 0).zpow_left _).mul_left ((h 1).zpow_left _)).mul_left ((h 2).zpow_left _)

/-- Turns of a line have the weights of the regions beside it, after the contraction. -/
theorem turnWeight_below (n : ℤ) :
    (turnWeight X ^ n).hom ≫ X.below = (strandWeight X (n • ![-1, 1, 1])).hom ≫ X.below ∧
      X.below ≫ (turnWeight X ^ n).hom = X.below ≫ (strandWeight X (n • ![-1, 1, 1])).hom := by
  let S : Subgroup (Aut (X.X ⊗ D.T)) :=
    { carrier := {φ | φ.hom ≫ X.below = X.below ∧ X.below ≫ φ.hom = X.below}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at *
        change (b.hom ≫ a.hom) ≫ _ = _ ∧ _ ≫ b.hom ≫ a.hom = _
        exact ⟨by rw [Category.assoc, ha.1, hb.1], by rw [reassoc_of% hb.2, ha.2]⟩
      one_mem' := ⟨Category.id_comp _, Category.comp_id _⟩
      inv_mem' := fun {a} ha => by
        let a' : X.X ⊗ D.T ≅ X.X ⊗ D.T := a
        exact ⟨a'.inv_comp_eq.2 ha.1.symm, a'.comp_inv_eq.2 ha.2.symm⟩ }
  have hs := S.zpow_mem (x := stripWeight X) (stripWeight_below X) n
  let φ : Multiplicative (Fin 3 → ℤ) →* Aut (X.X ⊗ D.T) :=
    { toFun := fun x => strandWeight X x.toAdd
      map_one' := strandWeight_zero X
      map_mul' := fun _ _ => strandWeight_add X _ _ }
  have hn : strandWeight X ![-1, 1, 1] ^ n = strandWeight X (n • ![-1, 1, 1]) :=
    (map_zpow φ (.ofAdd ![-1, 1, 1]) n).symm.trans (congrArg φ (ofAdd_zsmul n _).symm)
  have h : turnWeight X ^ n = strandWeight X (n • ![-1, 1, 1]) * stripWeight X ^ n := by
    rw [turnWeight_eq, (commute_stripWeight X _).mul_zpow, hn]
  have h' := (commute_stripWeight X (n • ![-1, 1, 1])).zpow_right n
  constructor
  · rw [h, h'.eq]
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, hs.1]
  · rw [h]
    change _ ≫ _ ≫ _ = _
    rw [reassoc_of% hs.2]

section Points

variable [IsIdempotentComplete C] {X} {Y X' Y' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory

variable (f : X ⊗ Y ⟶ X' ⊗ Y') (p : Bool) (m : Fin 4 → Fin 4 → ℤ)

/-- The legs below a point absorb the contractions of their strands and lines. -/
theorem below_strandPoint : (X.below ⊗ₘ Y.below) ≫ strandPoint f p m = strandPoint f p m := by
  rw [strandPoint, strandLegs, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← strandWeight_below, ← strandWeight_below, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← Category.assoc (X.below ⊗ₘ Y.below), below_strandLabel]

/-- The legs above a point absorb the contractions of their strands and lines. -/
theorem strandPoint_below : strandPoint f p m ≫ (X'.below ⊗ₘ Y'.below) = strandPoint f p m := by
  rw [strandPoint, strandLegs, Category.assoc, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, strandWeight_below, strandWeight_below,
    ← MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc (bareLabel p f),
    strandLabel_below]

variable {p m}

/-- **Turns of the lines of a point** are powers of `ψ` at its edges. -/
theorem turnWeight_comp_strandPoint {m' : Fin 4 → Fin 4 → ℤ} (t : Fin 4 → ℤ)
    (h : ∀ x y, x < y → m' x y =
      m x y + legTotal (fun j a => faceSign p j * (t j • ![-1, 1, 1]) a) x y) :
    ((turnWeight X ^ t (cellPort p false 0)).hom ⊗ₘ
        (turnWeight Y ^ t (cellPort p false 1)).hom) ≫ strandPoint f p m' =
      strandPoint f p m ≫ ((turnWeight X' ^ t (cellPort p true 0)).hom ⊗ₘ
        (turnWeight Y' ^ t (cellPort p true 1)).hom) := by
  have e := strandWeight_comp_strandPoint (w := fun j => t j • ![-1, 1, 1]) h f
  rw [← below_strandPoint, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    (turnWeight_below _ _).1, (turnWeight_below _ _).1,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, below_strandPoint, e,
    ← strandPoint_below f p m, Category.assoc, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    (turnWeight_below _ _).2, (turnWeight_below _ _).2]

end Points

/-- The exponents of a point whose second legs are turned. -/
def closedExponent : Fin 4 → Fin 4 → ℕ := ![![0, 1, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 1], 0]

/-- The exponents of a point with one leg of each side turned, with `ψ⁴` on the region that has
gone. -/
def bentExponent (p : Bool) : Fin 4 → Fin 4 → ℕ :=
  ![![0, if p then 0 else 4, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, if p then 4 else 0], 0]

/-- The weight `ψ⁴` in a sheet of a strand. -/
theorem whiskerLeft_weightAt (Z : D.CrossingObject) (i : Fin 2) :
    Z.X ◁ (D.weightAt i ≫ D.weightAt i) =
      (strandWeight Z (if i = 0 then ![0, 0, 4] else ![0, 4, 0])).hom := by
  have h4 : ∀ φ : Aut (Z.X ⊗ D.T), φ ^ (4 : ℤ) = (φ * φ) * (φ * φ) := fun φ => by
    rw [zpow_ofNat, pow_succ, pow_succ, pow_two, mul_assoc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change _ = (strandRegion Z 0 ^ (0 : ℤ) * strandRegion Z 1 ^ (0 : ℤ) *
      strandRegion Z 2 ^ (4 : ℤ)).hom
    rw [zpow_zero, zpow_zero, one_mul, one_mul, h4, MonoidalCategory.whiskerLeft_comp,
      weightAt_eq_sheetWeight, MonoidalCategory.whiskerLeft_comp]
    rfl
  · change _ = (strandRegion Z 0 ^ (0 : ℤ) * strandRegion Z 1 ^ (4 : ℤ) *
      strandRegion Z 2 ^ (0 : ℤ)).hom
    rw [zpow_zero, zpow_zero, one_mul, mul_one, h4, MonoidalCategory.whiskerLeft_comp,
      weightAt_eq_sheetWeight, MonoidalCategory.whiskerLeft_comp]
    rfl

section Turned

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory

variable {X Y X' Y' : D.CrossingObject}

/-- A point whose second legs are turned. -/
theorem turnWeight_closedExponent (f : X ⊗ Y ⟶ X' ⊗ Y') (p : Bool) :
    (𝟙 (X.X ⊗ D.T) ⊗ₘ (turnWeight Y).inv) ≫ strandPoint f p (fun x y => closedExponent x y) =
      strandPoint f p (fun x y => vertexExponent x y) ≫
        (𝟙 (X'.X ⊗ D.T) ⊗ₘ (turnWeight Y').hom) := by
  have one : ∀ Z : D.CrossingObject, Iso.hom (1 : Aut (Z.X ⊗ D.T)) = 𝟙 _ := fun _ => rfl
  have inv : ∀ Z : D.CrossingObject, ((turnWeight Z)⁻¹).hom = (turnWeight Z).inv := fun _ => rfl
  cases p
  · have h := turnWeight_comp_strandPoint (p := false) (m := fun x y => vertexExponent x y)
      (m' := fun x y => closedExponent x y) f ![1, 0, 0, -1] (by decide)
    simpa [cellPort, one, inv] using h
  · have h := turnWeight_comp_strandPoint (p := true) (m := fun x y => vertexExponent x y)
      (m' := fun x y => closedExponent x y) f ![-1, 0, 0, 1] (by decide)
    simpa [cellPort, one, inv] using h

/-- The exponents of a point with one leg of each side turned. -/
private def halfBentExponent : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, 1], ![0, 0, 1, 0], 0, 0]

/-- A point with its first output and its second input turned. -/
theorem turnWeight_bentExponent (f : X ⊗ Y ⟶ X' ⊗ Y') (p : Bool) :
    (𝟙 (X.X ⊗ D.T) ⊗ₘ (turnWeight Y).inv) ≫ strandPoint f p (fun x y => bentExponent p x y) =
      strandPoint f p (fun x y => vertexExponent x y) ≫
        ((turnWeight X').inv ≫ X'.X ◁ (D.weightAt (if p then 0 else 1) ≫
          D.weightAt (if p then 0 else 1)) ⊗ₘ 𝟙 (Y'.X ⊗ D.T)) := by
  have one : ∀ Z : D.CrossingObject, Iso.hom (1 : Aut (Z.X ⊗ D.T)) = 𝟙 _ := fun _ => rfl
  have inv : ∀ Z : D.CrossingObject, ((turnWeight Z)⁻¹).hom = (turnWeight Z).inv := fun _ => rfl
  have h : (𝟙 (X.X ⊗ D.T) ⊗ₘ (turnWeight Y).inv) ≫ strandPoint f p halfBentExponent =
      strandPoint f p (fun x y => vertexExponent x y) ≫
        ((turnWeight X').inv ⊗ₘ 𝟙 (Y'.X ⊗ D.T)) := by
    cases p
    · simpa [cellPort, one, inv] using turnWeight_comp_strandPoint (p := false)
        (m := fun x y => vertexExponent x y) (m' := halfBentExponent) f ![0, 0, -1, -1] (by decide)
    · simpa [cellPort, one, inv] using turnWeight_comp_strandPoint (p := true)
        (m := fun x y => vertexExponent x y) (m' := halfBentExponent) f ![-1, -1, 0, 0] (by decide)
  have h' : strandPoint f p (fun x y => bentExponent p x y) = strandPoint f p halfBentExponent ≫
      (X'.X ◁ (D.weightAt (if p then 0 else 1) ≫ D.weightAt (if p then 0 else 1)) ⊗ₘ
        𝟙 (Y'.X ⊗ D.T)) := by
    rw [whiskerLeft_weightAt]
    cases p
    · simpa [cellPort, one] using strandWeight_comp_strandPoint (p := false) (m := halfBentExponent)
        (m' := fun x y => bentExponent false x y) (w := ![0, 0, ![0, 4, 0], 0]) (by decide) f
    · simpa [cellPort, one] using strandWeight_comp_strandPoint (p := true) (m := halfBentExponent)
        (m' := fun x y => bentExponent true x y) (w := ![0, ![0, 0, 4], 0, 0]) (by decide) f
  rw [h', reassoc_of% h, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- A point with its first input and its second output turned. -/
theorem turnWeight_bentExponent_not (f : X ⊗ Y ⟶ X' ⊗ Y') (p : Bool) :
    ((turnWeight X).hom ⊗ₘ 𝟙 (Y.X ⊗ D.T)) ≫ strandPoint f p (fun x y => bentExponent (!p) x y) =
      strandPoint f p (fun x y => vertexExponent x y) ≫
        (𝟙 (X'.X ⊗ D.T) ⊗ₘ (turnWeight Y').hom ≫ Y'.X ◁ (D.weightAt (if p then 1 else 0) ≫
          D.weightAt (if p then 1 else 0))) := by
  have one : ∀ Z : D.CrossingObject, Iso.hom (1 : Aut (Z.X ⊗ D.T)) = 𝟙 _ := fun _ => rfl
  have h : ((turnWeight X).hom ⊗ₘ 𝟙 (Y.X ⊗ D.T)) ≫ strandPoint f p halfBentExponent =
      strandPoint f p (fun x y => vertexExponent x y) ≫
        (𝟙 (X'.X ⊗ D.T) ⊗ₘ (turnWeight Y').hom) := by
    cases p
    · simpa [cellPort, one] using turnWeight_comp_strandPoint (p := false)
        (m := fun x y => vertexExponent x y) (m' := halfBentExponent) f ![1, 1, 0, 0] (by decide)
    · simpa [cellPort, one] using turnWeight_comp_strandPoint (p := true)
        (m := fun x y => vertexExponent x y) (m' := halfBentExponent) f ![0, 0, 1, 1] (by decide)
  have h' : strandPoint f p (fun x y => bentExponent (!p) x y) = strandPoint f p halfBentExponent ≫
      (𝟙 (X'.X ⊗ D.T) ⊗ₘ Y'.X ◁ (D.weightAt (if p then 1 else 0) ≫
        D.weightAt (if p then 1 else 0))) := by
    rw [whiskerLeft_weightAt]
    cases p
    · simpa [cellPort, one] using strandWeight_comp_strandPoint (p := false) (m := halfBentExponent)
        (m' := fun x y => bentExponent true x y) (w := ![![0, 0, 4], 0, 0, 0]) (by decide) f
    · simpa [cellPort, one] using strandWeight_comp_strandPoint (p := true) (m := halfBentExponent)
        (m' := fun x y => bentExponent false x y) (w := ![0, 0, 0, ![0, 4, 0]]) (by decide) f
  rw [h', reassoc_of% h, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

end Turned

end FurtherTheorems.GeneralisedOrbifolds
