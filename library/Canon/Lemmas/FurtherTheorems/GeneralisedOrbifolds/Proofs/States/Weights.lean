/-
The surface weights beside lines with strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.DualSlides
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Pillow
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.TurnedLines
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerLabel

/-!
# Weights at a point with strands

A line `T` with a strand `X` of `C_A` on its left has three regions beside it: the one on the left
of the strand and the two sheets.  Each of the six regions at a point of two such lines lies beside
two of its four legs, and a power of `ψ` on the region may act at either of them.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandRegion`: the weight `ψ` on a region beside a line.
* `FurtherTheorems.GeneralisedOrbifolds.strandPoint`: the label of a point with powers of `ψ`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandLegs_strandPoint`: weights on the lines of a label.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold

section Dressed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P Q P' Q' T : C}
  {b : T ⊗ Q ⟶ Q ⊗ T} {g : P ⊗ Q ⟶ P' ⊗ Q'} {v : T ⊗ T ⟶ T ⊗ T} {s : Q' ⊗ T ⟶ T ⊗ Q'}

theorem dressed_pre_fst (p : P ⟶ P) :
    p ▷ T ▷ (Q ⊗ T) ≫ dressed b g v s = dressed b (p ▷ Q ≫ g) v s := by
  have h : (p ▷ Q ≫ g) ⊗ₘ v = p ▷ Q ▷ (T ⊗ T) ≫ (g ⊗ₘ v) := by simp [MonoidalCategory.tensorHom_def]
  simp only [dressed, h]
  calc
    _ = 𝟙 _ ⊗≫ (p ▷ (T ⊗ Q) ≫ P ◁ b) ▷ T ⊗≫ (g ⊗ₘ v) ⊗≫ P' ◁ s ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem dressed_pre_line (w : T ⟶ T) :
    (P ◁ w) ▷ (Q ⊗ T) ≫ dressed b g v s = dressed (w ▷ Q ≫ b) g v s := by
  simp only [dressed]
  monoidal

theorem dressed_pre_snd (q : Q ⟶ Q) :
    (P ⊗ T) ◁ q ▷ T ≫ dressed b g v s = dressed (T ◁ q ≫ b) g v s := by
  simp only [dressed]
  monoidal

theorem dressed_pre_last (w : T ⟶ T) :
    (P ⊗ T) ◁ (Q ◁ w) ≫ dressed b g v s = dressed b g (T ◁ w ≫ v) s := by
  have h : g ⊗ₘ (T ◁ w ≫ v) = (P ⊗ Q) ◁ (T ◁ w) ≫ (g ⊗ₘ v) := by simp [← id_tensorHom]
  simp only [dressed, h]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ ((T ⊗ Q) ◁ w ≫ b ▷ T) ⊗≫ (g ⊗ₘ v) ⊗≫ P' ◁ s ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem dressed_pass_below (w : T ⟶ T) :
    dressed (b ≫ Q ◁ w) g v s = dressed b g (w ▷ T ≫ v) s := by
  have h : g ⊗ₘ (w ▷ T ≫ v) = (P ⊗ Q) ◁ (w ▷ T) ≫ (g ⊗ₘ v) := by simp [← id_tensorHom]
  simp only [dressed, h]
  monoidal

theorem dressed_post_fst (p : P' ⟶ P') :
    dressed b g v s ≫ p ▷ T ▷ (Q' ⊗ T) = dressed b (g ≫ p ▷ Q') v s := by
  have h : (g ≫ p ▷ Q') ⊗ₘ v = (g ⊗ₘ v) ≫ p ▷ Q' ▷ (T ⊗ T) := by
    simp [MonoidalCategory.tensorHom_def']
  simp only [dressed, h]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ b ▷ T ⊗≫ (g ⊗ₘ v) ⊗≫ (P' ◁ s ≫ p ▷ (T ⊗ Q')) ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem dressed_post_line (w : T ⟶ T) :
    dressed b g v s ≫ (P' ◁ w) ▷ (Q' ⊗ T) = dressed b g v (s ≫ w ▷ Q') := by
  simp only [dressed]
  monoidal

theorem dressed_post_snd (q : Q' ⟶ Q') :
    dressed b g v s ≫ (P' ⊗ T) ◁ q ▷ T = dressed b g v (s ≫ T ◁ q) := by
  simp only [dressed]
  monoidal

theorem dressed_post_last (w : T ⟶ T) :
    dressed b g v s ≫ (P' ⊗ T) ◁ (Q' ◁ w) = dressed b g (v ≫ T ◁ w) s := by
  have h : g ⊗ₘ (v ≫ T ◁ w) = (g ⊗ₘ v) ≫ (P' ⊗ Q') ◁ (T ◁ w) := by simp [← id_tensorHom]
  simp only [dressed, h]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ b ▷ T ⊗≫ (g ⊗ₘ v) ⊗≫ P' ◁ (s ▷ T ≫ (T ⊗ Q') ◁ w) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem dressed_pass_above (w : T ⟶ T) :
    dressed b g v (Q' ◁ w ≫ s) = dressed b g (v ≫ w ▷ T) s := by
  have h : g ⊗ₘ (v ≫ w ▷ T) = (g ⊗ₘ v) ≫ (P' ⊗ Q') ◁ (w ▷ T) := by simp [← id_tensorHom]
  simp only [dressed, h]
  monoidal

end Dressed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The weight `ψ` on one of the regions beside a line with the strand `X` on its left: `0` is the
one on the left of the strand, `1` and `2` are the two sheets, the upper one first. -/
def strandRegion (X : D.CrossingObject) (a : Fin 3) : Aut (X.X ⊗ D.T) :=
  ![whiskerRightIso X.leftWeight D.T, whiskerLeftIso X.X (D.sheetWeight 1),
    whiskerLeftIso X.X (D.sheetWeight 0)] a

/-- The weights of the regions commute. -/
theorem strandRegion_commute (X : D.CrossingObject) (a b : Fin 3) :
    Commute (strandRegion X a) (strandRegion X b) := by
  have h : ∀ i j : Fin 2, X.X ◁ (D.sheetWeight i).hom ≫ X.X ◁ (D.sheetWeight j).hom =
      X.X ◁ (D.sheetWeight j).hom ≫ X.X ◁ (D.sheetWeight i).hom := fun i j => by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      show (D.sheetWeight i).hom ≫ (D.sheetWeight j).hom = (D.sheetWeight j).hom ≫
        (D.sheetWeight i).hom from actRightBy_naturality (D.actAt_sheetWeight j i) _]
  refine Iso.ext ?_
  fin_cases a <;> fin_cases b <;>
    first
      | rfl
      | exact whisker_exchange _ _
      | exact (whisker_exchange _ _).symm
      | exact h _ _

/-- The weights `x` of the three regions beside a line with a strand. -/
def strandWeight (X : D.CrossingObject) (x : Fin 3 → ℤ) : Aut (X.X ⊗ D.T) :=
  strandRegion X 0 ^ x 0 * strandRegion X 1 ^ x 1 * strandRegion X 2 ^ x 2

@[simp]
theorem strandWeight_zero (X : D.CrossingObject) : strandWeight X 0 = 1 := by
  simp [strandWeight]

/-- Weights of one line multiply by adding exponents. -/
theorem strandWeight_add (X : D.CrossingObject) (x y : Fin 3 → ℤ) :
    strandWeight X (x + y) = strandWeight X x * strandWeight X y := by
  have c : ∀ a b : Fin 3, ∀ m n : ℤ,
      Commute (strandRegion X a ^ m) (strandRegion X b ^ n) := fun a b m n =>
    (strandRegion_commute X a b).zpow_zpow m n
  simp only [strandWeight, Pi.add_apply, zpow_add]
  have h1 := c 1 0 (x 1) (y 0)
  have h2 := c 2 0 (x 2) (y 0)
  have h3 := c 2 1 (x 2) (y 1)
  calc
    _ = strandRegion X 0 ^ x 0 * (strandRegion X 0 ^ y 0 * strandRegion X 1 ^ x 1) *
        (strandRegion X 1 ^ y 1 * strandRegion X 2 ^ x 2) * strandRegion X 2 ^ y 2 := by
      simp only [mul_assoc]
    _ = strandRegion X 0 ^ x 0 * (strandRegion X 1 ^ x 1 * strandRegion X 0 ^ y 0) *
        (strandRegion X 2 ^ x 2 * strandRegion X 1 ^ y 1) * strandRegion X 2 ^ y 2 := by
      rw [h1.eq, h3.eq]
    _ = strandRegion X 0 ^ x 0 * strandRegion X 1 ^ x 1 *
        (strandRegion X 0 ^ y 0 * strandRegion X 2 ^ x 2) * strandRegion X 1 ^ y 1 *
          strandRegion X 2 ^ y 2 := by
      simp only [mul_assoc]
    _ = _ := by
      rw [← h2.eq]; simp only [mul_assoc]

/-- The weights of one line commute. -/
theorem strandWeight_add_hom (X : D.CrossingObject) (x y : Fin 3 → ℤ) :
    (strandWeight X (x + y)).hom = (strandWeight X x).hom ≫ (strandWeight X y).hom := by
  rw [add_comm, strandWeight_add]
  rfl

/-- The weight of one region. -/
@[simp]
theorem strandWeight_single (X : D.CrossingObject) (a : Fin 3) :
    strandWeight X (Pi.single a 1) = strandRegion X a := by
  fin_cases a <;> simp [strandWeight]

section Label

variable {X Y} {X' Y' : D.CrossingObject} [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory

variable (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y')

omit [IsIdempotentComplete C] in
/-- The sheet that a strand leaves has the weight of the left of the strand. -/
theorem sheetWeight_crossBack :
    (D.sheetWeight i).hom ▷ Y.X ≫ D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i =
      D.T ◁ Y.leftWeight.hom ≫ D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i := by
  refine Y.sheetWeight_whiskerRight_comp i ?_
  have h : D.T ◁ Y.rightWeight.hom ≫ Y.above i = Y.above i ≫ D.T ◁ Y.rightWeight.hom :=
    whiskerLeft_comp_contraction D (actRightBy_actLeft Y.bimodule.actLeft_actRight D.psi.hom)
  rw [← reassoc_of% h, CrossingObject.above, Y.contraction_tauBar]

omit [IsIdempotentComplete C] in
/-- The other sheet stays on the line as a strand crosses back. -/
theorem sheetWeight_crossBack_rev :
    (D.sheetWeight i.rev).hom ▷ Y.X ≫ D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i =
      (D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i) ≫ Y.X ◁ (D.sheetWeight i.rev).hom := by
  have e := actRightBy_naturality (Y.isCrossingBar_tauBar i).rightOther.symm D.psi.hom
  rw [actRightBy_actSecondRight, actRightBy_actFirstRight] at e
  rw [← whisker_exchange_assoc, Category.assoc]
  exact congrArg _ e

omit [IsIdempotentComplete C] in
/-- The sheet that a strand enters has the weight of the left of the strand. -/
theorem cross_sheetWeight (j : Fin 2) :
    (Y.tau j ≫ D.T ◁ Y.rightWeight.hom) ≫ (D.sheetWeight j).hom ▷ Y.X =
      (Y.tau j ≫ D.T ◁ Y.rightWeight.hom) ≫ D.T ◁ Y.leftWeight.hom := by
  have h : D.T ◁ Y.rightWeight.hom ≫ Y.above j = Y.above j ≫ D.T ◁ Y.rightWeight.hom :=
    whiskerLeft_comp_contraction D (actRightBy_actLeft Y.bimodule.actLeft_actRight D.psi.hom)
  have e : Y.above j ≫ (D.sheetWeight j).hom ▷ Y.X = Y.above j ≫ D.T ◁ Y.leftWeight.hom :=
    contraction_actRightBy (D.actAt_mul j) Y.bimodule.mul_actLeft D.isCentralEnd_psi
  have t : Y.tau j ≫ D.T ◁ Y.rightWeight.hom =
      Y.tau j ≫ D.T ◁ Y.rightWeight.hom ≫ Y.above j := by
    rw [h, CrossingObject.above, reassoc_of% Y.tau_contraction j]
  rw [t]
  simp only [Category.assoc, e]

omit [IsIdempotentComplete C] in
/-- The other sheet stays on the line as a strand crosses. -/
theorem cross_sheetWeight_rev (j : Fin 2) :
    Y.X ◁ (D.sheetWeight j.rev).hom ≫ Y.tau j ≫ D.T ◁ Y.rightWeight.hom =
      (Y.tau j ≫ D.T ◁ Y.rightWeight.hom) ≫ (D.sheetWeight j.rev).hom ▷ Y.X := by
  have e := (Y.isCrossing_tau j).whiskerLeft_actRightBy_rev D.psi.hom
  rw [Category.assoc, whisker_exchange]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

/-- The region on the left of both first strands. -/
theorem leftWeight_strandLabel :
    X.leftWeight.hom ▷ D.T ▷ (Y.X ⊗ D.T) ≫ strandLabel i f =
      strandLabel i f ≫ X'.leftWeight.hom ▷ D.T ▷ (Y'.X ⊗ D.T) := by
  have h : X.leftWeight.hom ▷ Y.X ≫ strandCoupon f = strandCoupon f ≫ X'.leftWeight.hom ▷ Y'.X :=
    strandCoupon_leftWeight f _
  rw [strandLabel, dressed_pre_fst, dressed_post_fst, h]

/-- The region between the incoming legs. -/
theorem sheetWeight_strandLabel :
    (X.X ◁ (D.sheetWeight i).hom) ▷ (Y.X ⊗ D.T) ≫ strandLabel i f =
      (X.X ⊗ D.T) ◁ Y.leftWeight.hom ▷ D.T ≫ strandLabel i f := by
  rw [strandLabel, dressed_pre_line, dressed_pre_snd, sheetWeight_crossBack]

/-- The region between the outgoing legs. -/
theorem strandLabel_sheetWeight :
    strandLabel i f ≫ (X'.X ◁ (D.sheetWeight i.rev).hom) ▷ (Y'.X ⊗ D.T) =
      strandLabel i f ≫ (X'.X ⊗ D.T) ◁ Y'.leftWeight.hom ▷ D.T := by
  rw [strandLabel, dressed_post_line, dressed_post_snd, cross_sheetWeight]

omit [IsIdempotentComplete C] in
/-- The weights of the left region pass the vertex of a label. -/
theorem comp_weightLeft_alphaAt {w w' : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (h : w ≫ ![D.alphaBar, D.alpha] i = ![D.alphaBar, D.alpha] i ≫ w')
    (hw : w ≫ D.leftWeight.hom ▷ D.T = D.leftWeight.hom ▷ D.T ≫ w) :
    w ≫ D.weightLeft ▷ D.T ≫ ![D.alphaBar, D.alpha] i =
      (D.weightLeft ▷ D.T ≫ ![D.alphaBar, D.alpha] i) ≫ w' := by
  rw [show D.weightLeft = D.leftWeight.hom ≫ D.leftWeight.hom from rfl, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hw, reassoc_of% hw, h]

/-- The region beside the first incoming and the second outgoing leg. -/
theorem sheetWeight_strandLabel' :
    (X.X ◁ (D.sheetWeight i.rev).hom) ▷ (Y.X ⊗ D.T) ≫ strandLabel i f =
      strandLabel i f ≫ (X'.X ⊗ D.T) ◁ (Y'.X ◁ (D.sheetWeight i.rev).hom) := by
  rw [strandLabel, dressed_pre_line, dressed_post_last, sheetWeight_crossBack_rev,
    dressed_pass_below]
  refine congrArg (fun v => dressed _ _ v _)
    (comp_weightLeft_alphaAt i (sheetWeight_alphaAt' D i) ?_)
  rw [← comp_whiskerRight, ← comp_whiskerRight, D.leftWeight_sheetWeight]

/-- The region beside both second legs. -/
theorem whiskerLeft_sheetWeight_strandLabel :
    (X.X ⊗ D.T) ◁ (Y.X ◁ (D.sheetWeight i.rev).hom) ≫ strandLabel i f =
      strandLabel i f ≫ (X'.X ⊗ D.T) ◁ (Y'.X ◁ (D.sheetWeight i).hom) := by
  rw [strandLabel, dressed_pre_last, dressed_post_last]
  exact congrArg (fun v => dressed _ _ v _) (comp_weightLeft_alphaAt i
    (whiskerLeft_sheetWeight_alphaAt D i) (whisker_exchange _ _))

/-- The region beside the second incoming and the first outgoing leg. -/
theorem whiskerLeft_sheetWeight_strandLabel' :
    (X.X ⊗ D.T) ◁ (Y.X ◁ (D.sheetWeight i).hom) ≫ strandLabel i f =
      strandLabel i f ≫ (X'.X ◁ (D.sheetWeight i).hom) ▷ (Y'.X ⊗ D.T) := by
  have h := cross_sheetWeight_rev (Y := Y') i.rev
  rw [Fin.rev_rev] at h
  rw [strandLabel, dressed_pre_last, dressed_post_line, ← h, dressed_pass_above]
  exact congrArg (fun v => dressed _ _ v _) (comp_weightLeft_alphaAt i
    (whiskerLeft_sheetWeight_alphaAt' D i) (whisker_exchange _ _))

/-- The weights `n` on the lines of a coupon of a tetrahedron of sign `p`: those of the face `j` are
`n j`. -/
def strandLegs (p : Bool) (n : Fin 4 → Fin 3 → ℤ)
    (c : (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T)) :
    (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T) :=
  ((strandWeight X (n (cellPort p false 0))).hom ⊗ₘ
      (strandWeight Y (n (cellPort p false 1))).hom) ≫ c ≫
    ((strandWeight X' (n (cellPort p true 0))).hom ⊗ₘ (strandWeight Y' (n (cellPort p true 1))).hom)

omit [IsIdempotentComplete C] in
theorem strandLegs_zero (p : Bool)
    (c : (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T)) :
    strandLegs p 0 c = c := by
  simp only [strandLegs, Pi.zero_apply, strandWeight_zero]
  exact (congrArg₂ (fun x y => x ≫ c ≫ y) (id_tensorHom_id _ _) (id_tensorHom_id _ _)).trans
    (by simp)

omit [IsIdempotentComplete C] in
/-- Weights on the lines add. -/
theorem strandLegs_add (p : Bool) (n n' : Fin 4 → Fin 3 → ℤ)
    (c : (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T)) :
    strandLegs p (n + n') c = strandLegs p n (strandLegs p n' c) := by
  simp only [strandLegs, Pi.add_apply, strandWeight_add_hom X, strandWeight_add_hom Y,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rw [add_comm (n (cellPort p true 0)), add_comm (n (cellPort p true 1)), strandWeight_add_hom,
    strandWeight_add_hom, ← MonoidalCategory.tensorHom_comp_tensorHom]

/-- The total of the exponents at an edge of a tetrahedron over its faces. -/
def legTotal (n : Fin 4 → Fin 3 → ℤ) (x y : Fin 4) : ℤ :=
  ∑ j, ∑ a, if edgeStart j a = x ∧ edgeEnd j a = y then n j a else 0

theorem legTotal_apply (n : Fin 4 → Fin 3 → ℤ) :
    legTotal n 0 1 = n 2 1 + n 3 1 ∧ legTotal n 0 2 = n 1 1 + n 3 0 ∧
    legTotal n 0 3 = n 1 0 + n 2 0 ∧ legTotal n 1 2 = n 0 1 + n 3 2 ∧
    legTotal n 1 3 = n 0 0 + n 2 2 ∧ legTotal n 2 3 = n 0 2 + n 1 2 := by
  simp only [legTotal, Fin.sum_univ_four, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (decide := true) only [if_true, if_false, zero_add, add_zero]

/-- The label of a point with strands. -/
abbrev bareLabel (p : Bool) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T) :=
  strandLabel (if p then 0 else 1) f

/-- **The six laws**: both faces at an edge may bear its weight. -/
theorem strandLegs_single (p : Bool) :
    strandLegs p (Pi.single 1 (Pi.single 0 1)) (bareLabel p f) =
      strandLegs p (Pi.single 2 (Pi.single 0 1)) (bareLabel p f) ∧
    strandLegs p (Pi.single 1 (Pi.single 1 1)) (bareLabel p f) =
      strandLegs p (Pi.single 3 (Pi.single 0 1)) (bareLabel p f) ∧
    strandLegs p (Pi.single 1 (Pi.single 2 1)) (bareLabel p f) =
      strandLegs p (Pi.single 0 (Pi.single 2 1)) (bareLabel p f) ∧
    strandLegs p (Pi.single 3 (Pi.single 1 1)) (bareLabel p f) =
      strandLegs p (Pi.single 2 (Pi.single 1 1)) (bareLabel p f) ∧
    strandLegs p (Pi.single 3 (Pi.single 2 1)) (bareLabel p f) =
      strandLegs p (Pi.single 0 (Pi.single 1 1)) (bareLabel p f) ∧
    strandLegs p (Pi.single 0 (Pi.single 0 1)) (bareLabel p f) =
      strandLegs p (Pi.single 2 (Pi.single 2 1)) (bareLabel p f) := by
  have one : ∀ Z : C, Iso.hom (1 : Aut Z) = 𝟙 Z := fun _ => rfl
  cases p <;>
    simp [strandLegs, cellPort, bareLabel, strandRegion, -Fin.isValue] <;>
    simp only [one, tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp,
      Category.comp_id]
  · exact ⟨leftWeight_strandLabel 1 f, sheetWeight_strandLabel 1 f, sheetWeight_strandLabel' 1 f,
      whiskerLeft_sheetWeight_strandLabel' 1 f, whiskerLeft_sheetWeight_strandLabel 1 f,
      (strandLabel_sheetWeight 1 f).symm⟩
  · exact ⟨(leftWeight_strandLabel 0 f).symm, strandLabel_sheetWeight 0 f,
      (whiskerLeft_sheetWeight_strandLabel' 0 f).symm, (sheetWeight_strandLabel' 0 f).symm,
      (whiskerLeft_sheetWeight_strandLabel 0 f).symm, (sheetWeight_strandLabel 0 f).symm⟩

/-- A label reads only the totals of the weights on its lines. -/
theorem strandLegs_bareLabel (p : Bool) {n n' : Fin 4 → Fin 3 → ℤ}
    (h : ∀ x y, x < y → legTotal n x y = legTotal n' x y) :
    strandLegs p n (bareLabel p f) = strandLegs p n' (bareLabel p f) := by
  let S : AddSubgroup (Fin 4 → Fin 3 → ℤ) :=
    { carrier := {n | strandLegs p n (bareLabel p f) = bareLabel p f}
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at *
        rw [strandLegs_add, hb, ha]
      zero_mem' := strandLegs_zero p _
      neg_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at *
        have e := strandLegs_add p (-a) a (bareLabel p f)
        rwa [neg_add_cancel, strandLegs_zero, ha, eq_comm] at e }
  have key : ∀ {a b : Fin 4 → Fin 3 → ℤ},
      strandLegs p a (bareLabel p f) = strandLegs p b (bareLabel p f) → a - b ∈ S := by
    intro a b e
    show strandLegs p (a - b) (bareLabel p f) = _
    rw [sub_eq_neg_add, strandLegs_add, e, ← strandLegs_add, neg_add_cancel, strandLegs_zero]
  obtain ⟨e03, e02, e23, e01, e12, e13⟩ := strandLegs_single f p
  have h03 := S.zsmul_mem (key e03) (n 1 0 - n' 1 0)
  have h02 := S.zsmul_mem (key e02) (n 1 1 - n' 1 1)
  have h23 := S.zsmul_mem (key e23) (n 1 2 - n' 1 2)
  have h01 := S.zsmul_mem (key e01) (n 3 1 - n' 3 1)
  have h12 := S.zsmul_mem (key e12) (n 3 2 - n' 3 2)
  have h13 := S.zsmul_mem (key e13) (n 0 0 - n' 0 0)
  have hS := S.add_mem (S.add_mem (S.add_mem h03 h02) (S.add_mem h23 h01)) (S.add_mem h12 h13)
  have hd : n - n' ∈ S := by
    convert hS using 1
    have t03 := h 0 3 (by decide)
    have t02 := h 0 2 (by decide)
    have t23 := h 2 3 (by decide)
    have t01 := h 0 1 (by decide)
    have t12 := h 1 2 (by decide)
    have t13 := h 1 3 (by decide)
    obtain ⟨a01, a02, a03, a12, a13, a23⟩ := legTotal_apply n
    obtain ⟨b01, b02, b03, b12, b13, b23⟩ := legTotal_apply n'
    funext j a
    fin_cases j <;> fin_cases a <;> simp <;> omega
  have e : strandLegs p (n' + (n - n')) (bareLabel p f) = _ := strandLegs_add p _ _ _
  rw [add_sub_cancel] at e
  exact e.trans (congrArg _ hd)

/-- **The label of a point with strands**, `ᾱ` for `p = true` and `α` for `p = false`, with the
powers `m` of `ψ` at the edges of its tetrahedron. -/
def strandPoint (p : Bool) (m : Fin 4 → Fin 4 → ℤ) :
    (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T) :=
  strandLegs p ![![m 1 3, 0, 0], ![m 0 3, m 0 2, m 2 3], 0, ![0, m 0 1, m 1 2]] (bareLabel p f)

/-- **Weights on the lines of a label** are powers at its edges. -/
theorem strandLegs_strandPoint (p : Bool) (n : Fin 4 → Fin 3 → ℤ) (m : Fin 4 → Fin 4 → ℤ) :
    strandLegs p n (strandPoint f p m) = strandPoint f p (m + legTotal n) := by
  rw [strandPoint, ← strandLegs_add]
  refine strandLegs_bareLabel f p fun x y h => ?_
  generalize hk : n + ![![m 1 3, 0, 0], ![m 0 3, m 0 2, m 2 3], 0, ![0, m 0 1, m 1 2]] = k
  generalize hk' : ![![(m + legTotal n) 1 3, 0, 0], ![(m + legTotal n) 0 3, (m + legTotal n) 0 2,
    (m + legTotal n) 2 3], 0, ![0, (m + legTotal n) 0 1, (m + legTotal n) 1 2]] = k'
  obtain ⟨a01, a02, a03, a12, a13, a23⟩ := legTotal_apply n
  obtain ⟨b01, b02, b03, b12, b13, b23⟩ := legTotal_apply k
  obtain ⟨c01, c02, c03, c12, c13, c23⟩ := legTotal_apply k'
  subst hk hk'
  fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> simp at * <;> omega

/-- A point reads the exponents at increasing pairs only. -/
theorem strandPoint_congr (p : Bool) {m m' : Fin 4 → Fin 4 → ℤ}
    (h : ∀ x y, x < y → m x y = m' x y) : strandPoint f p m = strandPoint f p m' := by
  simp only [strandPoint]
  rw [h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
    h _ _ (by decide), h _ _ (by decide)]

/-- A point without powers. -/
theorem strandPoint_zero (p : Bool) : strandPoint f p 0 = bareLabel p f := by
  refine Eq.trans ?_ (strandLegs_zero p _)
  refine congrArg (fun n => strandLegs p n _) ?_
  funext j a
  fin_cases j <;> fin_cases a <;> rfl

end Label

end FurtherTheorems.GeneralisedOrbifolds

end
