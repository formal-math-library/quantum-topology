/-
The foams of steps at a brick and their colour matrices.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEuler

/-!
# Step foams at a brick

Raising or lowering the height of one brick by `m` is done by the foam with a membrane of thickness
`m` on that brick.  Its colour matrix connects a family with the families that differ from it by
one at that brick for `m` pigments.  There it is the decoration at these pigments times a weight
whose square is known from the legs of the brick.

* `GlFoam.Brick.brickRaise`, `GlFoam.Brick.brickLower`: the foams.
* `GlFoam.Brick.stepNumerator`: the decoration at the moved pigments.
* `GlFoam.Brick.colourMatrix_brickRaise_eq_zero`, `GlFoam.Brick.exists_weight_brickRaise`,
  `GlFoam.Brick.degree_brickRaise` and those for `brickLower`: the colour matrices and degrees.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)
open MvPolynomial (X)
open FoamBetween

variable {N : ℕ} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {m : ℕ}

/-- The foam that raises a brick by `m`, with the decoration `D` on its membrane. -/
noncomputable def brickRaise (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (hm : 0 < m)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
    FoamBetween (web H) (web (H + single p (m : ℤ))) :=
  .polygonStep (isPolygonStep_raise H p hm) D

/-- The foam that lowers a brick by `m`, with the decoration `D` on its membrane. -/
noncomputable def brickLower (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (hm : 0 < m)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
    FoamBetween (web H) (web (H + single p (-(m : ℤ)))) :=
  .polygonStep (isPolygonStep_lower H p hm) D

/-- The decoration at the pigments whose heights differ at the brick, and `0` if they are not as
many as the thickness of the membrane. -/
noncomputable def stepNumerator (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) : MvPolynomial (Fin N) ℤ :=
  if h : (Finset.univ.filter fun x => a x p ≠ b x p).card = m then
    MvPolynomial.rename ((Finset.univ.filter fun x => a x p ≠ b x p).orderEmbOfFin h) D.1
  else 0

/-- A step moves the heights of some pigments by one at the brick. -/
theorem isStep_iff {b a : Fin N → ℤ × ℤ →₀ ℤ} :
    (IsStep p b a ↔ ∀ x, a x = b x + single p (if a x p ≠ b x p then 1 else 0)) ∧
      (IsStep p a b ↔ ∀ x, a x = b x + single p (if a x p ≠ b x p then -1 else 0)) := by
  constructor <;> refine ⟨fun h x => Finsupp.ext fun q => ?_, fun h x => ⟨fun q hq => ?_, ?_⟩⟩
  · rcases eq_or_ne q p with rfl | hq
    · rcases (h x).2 with e | e <;> simp [e]
    · simp [(h x).1 q hq, hq]
  · rw [h x]; simp [hq]
  · have := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (h x)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    split_ifs at this <;> omega
  · rcases eq_or_ne q p with rfl | hq
    · rcases (h x).2 with e | e <;> simp [e]
    · simp [(h x).1 q hq, hq]
  · rw [h x]; simp [hq]
  · have := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (h x)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    split_ifs at this <;> omega

/-- The moved pigments are as many as the height changes by. -/
theorem card_moved {ε : ℤ} (hε : ε ≠ 0) (b : HeightFamily H N)
    (a : HeightFamily (H + single p (ε * m)) N)
    (hx : ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0)) :
    (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m := by
  have h : ∑ x, a.1 x p = ∑ x, (b.1 x p + if a.1 x p ≠ b.1 x p then ε else 0) :=
    Finset.sum_congr rfl fun x _ => by
      conv_lhs => rw [hx x]
      simp
  rw [a.2.sum_apply, Finset.sum_add_distrib, b.2.sum_apply, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul] at h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, add_right_inj] at h
  exact_mod_cast (mul_left_cancel₀ hε (h.trans (mul_comm _ ε))).symm

open Classical in
/-- The sides of a brick on the curves of two pigments less the corners on them are minus half its
legs. -/
theorem card_sides_sub_corners {P : Fin 6 → ℝ × ℝ}
    (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev) {b : Fin N → ℤ × ℤ →₀ ℤ}
    (hb : IsHeightFamily H b) (i j : Fin N) :
    (((web H).bichromePairs (familyColouring H b) i j ∩ polygonSides P).card : ℤ) -
        (Finset.univ.filter fun k => P k ∈
          pairEnds ((web H).bichromePairs (familyColouring H b) i j)).card =
      -(legCount (b i - b j) p / 2 : ℕ) := by
  have key : polygonSides P = Finset.univ.image (fun k => s(hexPoint p k, hexPoint p (k + 1))) ∧
      ∀ U : Finset (ℝ × ℝ), (Finset.univ.filter fun k => P k ∈ U).card =
        (Finset.univ.filter fun k => hexPoint p k ∈ U).card := by
    rcases hrev with rfl | rfl
    · exact ⟨rfl, fun _ => rfl⟩
    refine ⟨?_, fun U => Finset.card_equiv Fin.revPerm fun k => by simp⟩
    have hσ : Function.Involutive fun k : Fin 6 => Fin.rev k - 1 := fun k => by
      revert k; decide
    have hk : ∀ k : Fin 6, Fin.rev (k + 1) = Fin.rev k - 1 ∧ Fin.rev k - 1 + 1 = Fin.rev k := by
      decide
    rw [polygonSides]
    conv_rhs => rw [← Finset.image_univ_of_surjective hσ.surjective, Finset.image_image]
    refine Finset.image_congr fun k _ => ?_
    simp only [Function.comp_apply, (hk k).1, (hk k).2]
    exact Sym2.eq_swap
  have e := two_mul_card_corners hb i j p
  rw [key.1, key.2]
  omega

section Core

variable {P : Fin 6 → ℝ × ℝ} {C : ℝ × ℝ} {ε : ℤ} (h : IsPolygonStep (web H) (web H') m P C)
  (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
  (hP : ∀ g u v, (web (g + single p ε)).netFlow u v = (web g).netFlow u v + polygonTurns P u v)
  (hε : ε ≠ 0) (b : HeightFamily H N) (a : HeightFamily H' N)

include hP hε in
/-- A coloured step moves by `ε` the heights of the pigments of the membrane. -/
theorem step_moved (c : Colouring N h.foam)
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) :
    c.1 h.membraneFacet = Finset.univ.filter (fun x => a.1 x p ≠ b.1 x p) ∧
      ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0) := by
  have hs := h.isPigmentStep D c
  rw [hb, ha] at hs
  have hs' := (isPigmentStep_iff b.2 a.2 p _ hP).1 hs
  have hiff : ∀ x, x ∈ c.1 h.membraneFacet ↔ a.1 x p ≠ b.1 x p := fun x => by
    conv_rhs => rw [hs' x]
    by_cases hx : x ∈ c.1 h.membraneFacet <;> simp [hx, hε]
  refine ⟨Finset.ext fun x => by simp [hiff], fun x => ?_⟩
  conv_lhs => rw [hs' x]
  simp only [hiff]

include hP in
/-- Families that differ by `ε` at the brick for `m` pigments are joined by one coloured step. -/
theorem exists_step (hcard : (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m)
    (hx : ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0)) :
    ∃ c : Colouring N h.foam,
      (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1 ∧
      (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1 ∧
      colourMatrix N (FoamBetween.polygonStep h D) (familyColouring H b.1)
          (familyColouring H' a.1) =
        algebraMap (MvPolynomial (Fin N) ℤ) _ (stepNumerator p b.1 a.1 D) *
          transferWeight (FoamBetween.polygonStep h D) c := by
  obtain ⟨c, hb, ha, hS⟩ := h.exists_colouring D b.2.isColouring a.2.isColouring hcard
    ((isPigmentStep_iff b.2 a.2 p _ hP).2 fun x => by
      conv_lhs => rw [hx x]
      simp)
  refine ⟨c, hb, ha, ?_⟩
  have key : ∀ S (hc : S.card = m), S = Finset.univ.filter (fun x => a.1 x p ≠ b.1 x p) →
      MvPolynomial.rename (S.orderEmbOfFin hc) D.1 = stepNumerator p b.1 a.1 D := by
    intro S hc e
    subst e
    rw [stepNumerator, dif_pos hc]
  rw [← key _ (h.card_membrane c) hS, ← hb, ← ha]
  exact h.colourMatrix_eq D c

include hP hε in
/-- The Euler characteristics of the surfaces of a coloured step. -/
theorem eulerChar_step (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev) (c : Colouring N h.foam)
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) (i j : Fin N) :
    eulerChar (FoamBetween.polygonStep h D).vertex (c.bichrome i j) =
      stepEuler p b.1 a.1 i j := by
  classical
  rw [h.eulerChar_bichrome D c i j, (step_moved h D hP hε b a c hb ha).1, hb, stepEuler]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
  split_ifs
  · rfl
  · linarith [card_sides_sub_corners hrev b.2 i j]

include hP hε in
/-- The square of the weight of a coloured step. -/
theorem squareWeight_step (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev)
    (c : Colouring N h.foam)
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) :
    c.squareWeight = stepSquare p b.1 a.1 := by
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← eulerChar_step h D hP hε b a hrev c hb ha]
  rfl

include hP hε in
/-- The colour matrix of a step at families that differ by `ε` for `m` pigments. -/
theorem exists_weight_step (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev)
    (hcard : (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m)
    (hx : ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0)) :
    ∃ w, colourMatrix N (FoamBetween.polygonStep h D) (familyColouring H b.1)
        (familyColouring H' a.1) =
        algebraMap (MvPolynomial (Fin N) ℤ) _ (stepNumerator p b.1 a.1 D) * w ∧
      (IsFillable (Γ := web H) (familyColouring H b.1) →
        w ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
          stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1)) ∧
      (IsFillable (Γ := web H) (familyColouring H b.1) →
        IsFillable (Γ := web H') (familyColouring H' a.1) → w ≠ 0) := by
  obtain ⟨c, hb, ha, hM⟩ := exists_step h D hP b a hcard hx
  refine ⟨_, hM, fun hf => ?_, fun hf hf' => ?_⟩
  · rw [← squareWeight_step h D hP hε b a hrev c hb ha, ← hb, ← ha]
    exact transferWeight_sq (FoamBetween.polygonStep h D) c (hb.symm ▸ hf)
  · exact transferWeight_ne_zero (FoamBetween.polygonStep h D) c (hb.symm ▸ hf) (ha.symm ▸ hf')

include hP hε in
/-- The degree of a step between fillable families. -/
theorem degree_step (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev)
    (hcard : (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m)
    (hx : ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0))
    (hf : IsFillable (Γ := web H) (familyColouring H b.1))
    (hf' : IsFillable (Γ := web H') (familyColouring H' a.1)) :
    (FoamBetween.polygonStep h D).toDecoratedFoam.degree N =
      -∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2 + 2 * (D.1.totalDegree : ℤ) := by
  obtain ⟨c, hb, ha, -⟩ := exists_step h D hP b a hcard hx
  have k := sum_eulerChar_bichrome_of_fillable (N := N) (FoamBetween.polygonStep h D) c
    (hb.symm ▸ hf) (ha.symm ▸ hf')
  rw [Finset.sum_congr rfl fun x _ => eulerChar_step h D hP hε b a hrev c hb ha x.1 x.2] at k
  rw [h.degree_polygonStep D, k, neg_neg]
  rfl

end Core

variable (hm : 0 < m) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
  (b : HeightFamily H N)

section Raise

variable (a : HeightFamily (H + single p (m : ℤ)) N)

/-- The flows of a step upwards, and the number of the moved pigments. -/
theorem card_moved_raise (hs : IsStep p b.1 a.1) :
    (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m := by
  exact card_moved one_ne_zero b ⟨a.1, by rw [one_mul]; exact a.2⟩ (isStep_iff.1.1 hs)

/-- A step upwards is induced by a colouring of the foam. -/
theorem exists_colouring_brickRaise (hs : IsStep p b.1 a.1) :
    ∃ c : Colouring N (brickRaise H p hm D).toFoam,
      (brickRaise H p hm D).bottomPigments c = familyColouring H b.1 ∧
        (brickRaise H p hm D).topPigments c = familyColouring _ a.1 := by
  obtain ⟨c, hb, ha, -⟩ := exists_step (isPolygonStep_raise H p hm) D
    (fun g u v => (netFlow_add_single g p u v).1) b a (card_moved_raise b a hs)
    (isStep_iff.1.1 hs)
  exact ⟨c, hb, ha⟩

/-- The colour matrix of a raising foam lives on the steps. -/
theorem colourMatrix_brickRaise_eq_zero (hs : ¬ IsStep p b.1 a.1) :
    colourMatrix N (brickRaise H p hm D) (familyColouring H b.1) (familyColouring _ a.1) = 0 :=
  IsPolygonStep.colourMatrix_eq_zero _ D fun c hb ha => hs (isStep_iff.1.2
    (step_moved (isPolygonStep_raise H p hm) D (fun g u v => (netFlow_add_single g p u v).1)
      one_ne_zero b a c hb ha).2)

/-- **The colour matrix of a raising foam**: at a step the decoration at the moved pigments times a
weight with the square of the step. -/
theorem exists_weight_brickRaise (hs : IsStep p b.1 a.1) :
    ∃ w, colourMatrix N (brickRaise H p hm D) (familyColouring H b.1) (familyColouring _ a.1) =
        algebraMap (MvPolynomial (Fin N) ℤ) _ (stepNumerator p b.1 a.1 D) * w ∧
      (IsFillable (Γ := web H) (familyColouring H b.1) →
        w ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) = stepSquare p b.1 a.1 *
          webSquare (Γ := web (H + single p (m : ℤ))) (familyColouring _ a.1)) ∧
      (IsFillable (Γ := web H) (familyColouring H b.1) →
        IsFillable (Γ := web (H + single p (m : ℤ))) (familyColouring _ a.1) → w ≠ 0) :=
  exists_weight_step (isPolygonStep_raise H p hm) D (fun g u v => (netFlow_add_single g p u v).1)
    one_ne_zero b a (Or.inl rfl) (card_moved_raise b a hs) (isStep_iff.1.1 hs)

/-- The degree of a raising foam. -/
theorem degree_brickRaise (hs : IsStep p b.1 a.1)
    (hf : IsFillable (Γ := web H) (familyColouring H b.1))
    (hf' : IsFillable (Γ := web (H + single p (m : ℤ))) (familyColouring _ a.1)) :
    (brickRaise H p hm D).toDecoratedFoam.degree N =
      -∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2 + 2 * (D.1.totalDegree : ℤ) :=
  degree_step (isPolygonStep_raise H p hm) D (fun g u v => (netFlow_add_single g p u v).1)
    one_ne_zero b a (Or.inl rfl) (card_moved_raise b a hs) (isStep_iff.1.1 hs) hf hf'

end Raise

section Lower

variable (a : HeightFamily (H + single p (-(m : ℤ))) N)

/-- The number of the pigments moved downwards. -/
theorem card_moved_lower (hs : IsStep p a.1 b.1) :
    (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m :=
  card_moved (ε := -1) (by decide) b ⟨a.1, by rw [neg_one_mul]; exact a.2⟩ (isStep_iff.2.1 hs)

/-- A step downwards is induced by a colouring of the foam. -/
theorem exists_colouring_brickLower (hs : IsStep p a.1 b.1) :
    ∃ c : Colouring N (brickLower H p hm D).toFoam,
      (brickLower H p hm D).bottomPigments c = familyColouring H b.1 ∧
        (brickLower H p hm D).topPigments c = familyColouring _ a.1 := by
  obtain ⟨c, hb, ha, -⟩ := exists_step (isPolygonStep_lower H p hm) D
    (fun g u v => (netFlow_add_single g p u v).2) b a (card_moved_lower b a hs)
    (isStep_iff.2.1 hs)
  exact ⟨c, hb, ha⟩

/-- The colour matrix of a lowering foam lives on the steps. -/
theorem colourMatrix_brickLower_eq_zero (hs : ¬ IsStep p a.1 b.1) :
    colourMatrix N (brickLower H p hm D) (familyColouring H b.1) (familyColouring _ a.1) = 0 :=
  IsPolygonStep.colourMatrix_eq_zero _ D fun c hb ha => hs (isStep_iff.2.2
    (step_moved (isPolygonStep_lower H p hm) D (fun g u v => (netFlow_add_single g p u v).2)
      (by decide) b a c hb ha).2)

/-- **The colour matrix of a lowering foam.** -/
theorem exists_weight_brickLower (hs : IsStep p a.1 b.1) :
    ∃ w, colourMatrix N (brickLower H p hm D) (familyColouring H b.1) (familyColouring _ a.1) =
        algebraMap (MvPolynomial (Fin N) ℤ) _ (stepNumerator p b.1 a.1 D) * w ∧
      (IsFillable (Γ := web H) (familyColouring H b.1) →
        w ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) = stepSquare p b.1 a.1 *
          webSquare (Γ := web (H + single p (-(m : ℤ)))) (familyColouring _ a.1)) ∧
      (IsFillable (Γ := web H) (familyColouring H b.1) →
        IsFillable (Γ := web (H + single p (-(m : ℤ)))) (familyColouring _ a.1) → w ≠ 0) :=
  exists_weight_step (isPolygonStep_lower H p hm) D (fun g u v => (netFlow_add_single g p u v).2)
    (by decide) b a (Or.inr rfl) (card_moved_lower b a hs) (isStep_iff.2.1 hs)

/-- The degree of a lowering foam. -/
theorem degree_brickLower (hs : IsStep p a.1 b.1)
    (hf : IsFillable (Γ := web H) (familyColouring H b.1))
    (hf' : IsFillable (Γ := web (H + single p (-(m : ℤ)))) (familyColouring _ a.1)) :
    (brickLower H p hm D).toDecoratedFoam.degree N =
      -∑ x ∈ pigmentPairs N, stepEuler p b.1 a.1 x.1 x.2 + 2 * (D.1.totalDegree : ℤ) :=
  degree_step (isPolygonStep_lower H p hm) D (fun g u v => (netFlow_add_single g p u v).2)
    (by decide) b a (Or.inr rfl) (card_moved_lower b a hs) (isStep_iff.2.1 hs) hf hf'

end Lower

/-- A raising or lowering foam with a homogeneous decoration is homogeneous. -/
theorem isHomogeneous_brick {d : ℕ} (hD : D.1.IsHomogeneous d) :
    (brickRaise H p hm D).toDecoratedFoam.IsHomogeneous ∧
      (brickLower H p hm D).toDecoratedFoam.IsHomogeneous :=
  ⟨IsPolygonStep.isHomogeneous_polygonStep _ D hD, IsPolygonStep.isHomogeneous_polygonStep _ D hD⟩

/-- The decoration by a power of the product of all variables gives the power of the moved
variables. -/
theorem algebraMap_stepNumerator_prod {b a : Fin N → ℤ × ℤ →₀ ℤ} (t : ℕ)
    (hD : D.1 = ∏ k, X k ^ t) (hcard : (Finset.univ.filter fun x => a x p ≠ b x p).card = m) :
    algebraMap (MvPolynomial (Fin N) ℤ) _ (stepNumerator p b a D) = stepPower p b a t := by
  rw [stepNumerator, dif_pos hcard, hD, stepPower, map_prod, map_prod]
  simp only [map_pow, MvPolynomial.rename_X]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ _ hcard]
  rw [Finset.prod_image (fun _ _ _ _ e => (Finset.orderEmbOfFin _ hcard).injective e)]

end Brick

end GlFoam
