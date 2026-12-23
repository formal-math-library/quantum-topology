/-
Axes of hyperbolic elements of a cocompact Fuchsian group and their linking.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linked axes

An element of `SL₂(ℝ)` with an eigenvalue of absolute value above `1` has an axis frame, in which
it multiplies the slopes by the square of that eigenvalue, and fixes the slopes `∞` and `0`.  The
arc from the repelling to the attracting point is that of positive slopes.  For a discrete
cocompact group some translate of the two ends lies in this arc, in the same order, and before the
translate of its first point by a power of the element.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_isAxisFrame_of_mem`: every endpoint is attracting in
  some axis frame.
* `GarsideBaxter.HigherTeichmuller.isInPositiveOrder_axis_or`: the two arcs of an axis.
* `GarsideBaxter.HigherTeichmuller.IsAxisFrame.exists_pow_smul`: powers push any point of the arc
  beyond any other.
* `GarsideBaxter.HigherTeichmuller.IsAxisFrame.exists_linking`: linking.
-/

open Matrix FockGoncharov Projectivization Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

open Anosov

/-- The diagonal matrix with entries `l` and `l⁻¹`. -/
def axisMatrix (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![l, 0; 0, l⁻¹]

/-- `P` is an **axis frame** of `M` with multiplier `lam`: it carries the diagonal matrix of
`lam` and `lam⁻¹`, where `|lam| > 1`, to `M`.  The attracting point of `M` is `P • ∞` and the
repelling one `P • 0`. -/
def IsAxisFrame (M P : SL(2, ℝ)) (lam : ℝ) : Prop :=
  1 < |lam| ∧ (M : Matrix (Fin 2) (Fin 2) ℝ) * P = (P : Matrix (Fin 2) (Fin 2) ℝ) * axisMatrix lam

variable {M P : SL(2, ℝ)} {lam : ℝ}

/-- Every point of the projective line is the point of infinite slope or one of finite slope. -/
theorem eq_slopeInfty_or_eq_slopePoint (x : ℙ ℝ (Fin 2 → ℝ)) :
    x = slopeInfty ∨ ∃ t, x = slopePoint t := by
  induction x using Projectivization.ind with
  | h v hv =>
    by_cases h : v 1 = 0
    · refine .inl (mk_eq_of_eq_smul hv _ (v 0) (funext fun i => ?_))
      fin_cases i <;> simp [h]
    · refine .inr ⟨v 0 / v 1, mk_eq_of_eq_smul hv _ (v 1) (funext fun i => ?_)⟩
      fin_cases i <;> simp [mul_div_cancel₀, h]

/-- A point of finite slope is not the point of infinite slope. -/
theorem slopePoint_ne_slopeInfty (t : ℝ) : slopePoint t ≠ slopeInfty := fun h => by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
  simpa using congrFun hc 1

/-- A slope determines its point. -/
theorem slopePoint_injective : Function.Injective slopePoint := fun s t h => by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have h1 : c = 1 := by simpa using congrFun hc 1
  simpa [h1] using (congrFun hc 0).symm

/-- An element of `SL₂(ℝ)` with a lower right entry that is not zero moves slope zero to the slope
of its second column. -/
theorem smul_slopePoint_zero (L : SL(2, ℝ)) (h : (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0) :
    L • slopePoint 0 = slopePoint
      ((L : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1) := by
  rw [slopePoint, smul_mk_eq]
  refine mk_eq_of_eq_smul _ _ ((L : Matrix (Fin 2) (Fin 2) ℝ) 1 1) (funext fun i => ?_)
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀, h]

/-- An element of `SL₂(ℝ)` with a lower left entry that is not zero moves the infinite slope to
the slope of its first column. -/
theorem smul_slopeInfty (L : SL(2, ℝ)) (h : (L : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    L • slopeInfty = slopePoint
      ((L : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (L : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  rw [slopeInfty, smul_mk_eq]
  refine mk_eq_of_eq_smul _ _ ((L : Matrix (Fin 2) (Fin 2) ℝ) 1 0) (funext fun i => ?_)
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀, h]

/-- An element of `SL₂(ℝ)` fixes slope zero exactly when its upper right entry vanishes. -/
theorem smul_slopePoint_zero_eq_self_iff (L : SL(2, ℝ)) :
    L • slopePoint 0 = slopePoint 0 ↔ (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
  rw [slopePoint, smul_mk_eq, mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc 0).symm
  · intro h
    refine ⟨(L : Matrix (Fin 2) (Fin 2) ℝ) 1 1, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]

/-- An element of `SL₂(ℝ)` fixes the infinite slope exactly when its lower left entry vanishes. -/
theorem smul_slopeInfty_eq_self_iff (L : SL(2, ℝ)) :
    L • slopeInfty = slopeInfty ↔ (L : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  rw [slopeInfty, smul_mk_eq, mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc 1).symm
  · intro h
    refine ⟨(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]

/-- The first column of an element of `SL₂(ℝ)` that moves the infinite slope to a given line is a
non-zero multiple of any vector of that line. -/
theorem exists_smul_eq_col (L : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : L • slopeInfty = mk ℝ v hv) :
    ∃ c : ℝ, c ≠ 0 ∧ (fun i => (L : Matrix (Fin 2) (Fin 2) ℝ) i 0) = c • v := by
  rw [slopeInfty, smul_mk_eq, mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun hc0 => mulVec_ne_zero L (v := ![1, 0]) ?_ (by rw [← hc, hc0, zero_smul]),
    funext fun i => ?_⟩
  · exact fun h => one_ne_zero (α := ℝ) (congrFun h 0)
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc i).symm

/-- An eigenline of eigenvalue above `1` in absolute value is the attracting point of an axis
frame. -/
theorem exists_isAxisFrame {v : Fin 2 → ℝ} (hv : v ≠ 0) (hlam : 1 < |lam|)
    (hMv : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) :
    ∃ P, IsAxisFrame M P lam ∧ P • slopeInfty = mk ℝ v hv := by
  obtain ⟨P, l, hl, hD⟩ := exists_frame_diagonal M (two_lt_abs_trace_of_eigenvalue hv hMv hlam)
  rcases eq_fixed_of_mulVec hl hD hv hMv with ⟨hP, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨P, ⟨hl, ?_⟩, hP.symm⟩
    rw [axisMatrix, ← one_div, ← hD, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc P⁻¹, mul_inv_cancel_left]
  · rw [abs_div, abs_one, one_lt_div (one_pos.trans hl)] at hlam
    linarith

namespace IsAxisFrame

/-- The multiplier is not zero. -/
theorem ne_zero (h : IsAxisFrame M P lam) : lam ≠ 0 := fun h0 => by
  have := h.1
  rw [h0, abs_zero] at this
  linarith

/-- The square of the multiplier is above `1`. -/
theorem one_lt_sq (h : IsAxisFrame M P lam) : 1 < lam ^ 2 := by
  nlinarith [h.1, abs_mul_abs_self lam]

/-- The element multiplies the slopes in its frame by the square of the multiplier. -/
theorem smul_slopePoint (h : IsAxisFrame M P lam) (t : ℝ) :
    M • (P • slopePoint t) = P • slopePoint (lam ^ 2 * t) := by
  rw [slopePoint, smul_mk_eq, smul_mk_eq, slopePoint, smul_mk_eq]
  refine mk_eq_of_eq_smul _ _ lam⁻¹ ?_
  rw [Matrix.mulVec_mulVec, h.2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  have := h.ne_zero
  ext i
  fin_cases i <;> simp [axisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp

/-- The element fixes the attracting point. -/
theorem smul_infty (h : IsAxisFrame M P lam) : M • (P • slopeInfty) = P • slopeInfty := by
  rw [slopeInfty, smul_mk_eq, smul_mk_eq]
  refine mk_eq_of_eq_smul _ _ lam ?_
  rw [Matrix.mulVec_mulVec, h.2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext i
  fin_cases i <;> simp [axisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Its fixed points are the two ends of the axis. -/
theorem eq_of_smul_eq (h : IsAxisFrame M P lam) {x : ℙ ℝ (Fin 2 → ℝ)} (hx : M • x = x) :
    x = P • slopeInfty ∨ x = P • slopePoint 0 := by
  rcases eq_slopeInfty_or_eq_slopePoint (P⁻¹ • x) with hy | ⟨t, hy⟩
  · exact .inl (inv_smul_eq_iff.1 hy)
  · rw [inv_smul_eq_iff] at hy
    subst hy
    rw [h.smul_slopePoint] at hx
    have ht : lam ^ 2 * t = t := slopePoint_injective (MulAction.injective P hx)
    obtain rfl : t = 0 := by nlinarith [h.one_lt_sq]
    exact .inr rfl

/-- A power multiplies the slopes by the power of the square of the multiplier. -/
theorem pow_smul_slopePoint (h : IsAxisFrame M P lam) (t : ℝ) (n : ℕ) :
    M ^ n • (P • slopePoint t) = P • slopePoint ((lam ^ 2) ^ n * t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, h.smul_slopePoint, pow_succ' (lam ^ 2), mul_assoc]

/-- The powers of an element, in its frame. -/
theorem coe_pow_mul (h : IsAxisFrame M P lam) (n : ℕ) :
    ((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * P =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * axisMatrix (lam ^ n) := by
  induction n with
  | zero => simp [axisMatrix, ← Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, mul_assoc, h.2, ← mul_assoc, ih, mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, mul_comm]

/-- The powers of the inverse, in the frame. -/
theorem coe_inv_pow_mul (h : IsAxisFrame M P lam) (n : ℕ) :
    (((M⁻¹) ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * P =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * axisMatrix (lam ^ n)⁻¹ := by
  have e : axisMatrix (lam ^ n) * axisMatrix (lam ^ n)⁻¹ = 1 := by
    have := pow_ne_zero n h.ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two, this]
  calc (((M⁻¹) ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * P
      = ((M⁻¹) ^ n : SL(2, ℝ)) *
          (((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * P * axisMatrix (lam ^ n)⁻¹) := by
        rw [h.coe_pow_mul n, mul_assoc (P : Matrix (Fin 2) (Fin 2) ℝ), e, mul_one]
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_pow, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- The inverse has the frame turned by a quarter, with the two ends exchanged. -/
theorem inv (h : IsAxisFrame M P lam) :
    ∃ W : SL(2, ℝ), IsAxisFrame M⁻¹ (P * W) lam ∧ (P * W) • slopeInfty = P • slopePoint 0 ∧
      (P * W) • slopePoint 0 = P • slopeInfty := by
  let W : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  refine ⟨W, ⟨h.1, ?_⟩, ?_, ?_⟩
  · have e := h.coe_inv_pow_mul 1
    rw [pow_one, pow_one] at e
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, e, mul_assoc, mul_assoc]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, axisMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_smul, smul_slopeInfty W (by simp [W])]
    simp [W]
  · rw [mul_smul]
    congr 1
    rw [slopePoint, slopeInfty, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _ (-1) (funext fun i => ?_)
    fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end IsAxisFrame

/-- Infinity, zero and increasing positive slopes are in cyclic order. -/
theorem isInPositiveOrder_slopes (P : SL(2, ℝ)) {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    (hpos : ∀ i, 0 < t i) : IsInPositiveOrder (Fin.cons (P • slopeInfty)
      (Fin.cons (P • slopePoint 0) fun i => P • slopePoint (t i))) := by
  have h : IsInPositiveOrder (Fin.cons slopeInfty
      (Fin.cons (slopePoint 0) fun i => slopePoint (t i))) := by
    refine (isInPositiveOrder_iff _).2
      ⟨Fin.cons ![-1, 0] (Fin.cons ![0, 1] fun i => ![t i, 1]), ?_, ?_⟩
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
      · refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
        exact mk_eq_of_eq_smul _ _ (-1) (funext fun i => by fin_cases i <;> simp)
      · exact ⟨fun h => one_ne_zero (α := ℝ) (congrFun h 1), rfl⟩
      · exact ⟨fun h => one_ne_zero (α := ℝ) (congrFun h 1), rfl⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => induction j using Fin.cases <;> simp [crossValue]
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          rw [Fin.succ_lt_succ_iff] at hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j => simpa [crossValue] using hpos j
          | succ i =>
            induction j using Fin.cases with
            | zero => exact absurd hij (Fin.not_lt_zero _)
            | succ j =>
              rw [Fin.succ_lt_succ_iff] at hij
              simp [crossValue, ht hij]
  convert IsInPositiveOrder.smul h P using 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i <;> simp

/-- A point in cyclic order after infinity and zero has a positive slope. -/
theorem exists_slopePoint_of_isInPositiveOrder (P : SL(2, ℝ)) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x]) :
    ∃ t, 0 < t ∧ x = P • slopePoint t := by
  have h : IsInPositiveOrder ![slopeInfty, slopePoint 0, P⁻¹ • x] := by
    convert IsInPositiveOrder.smul hx P⁻¹ using 1
    funext i
    fin_cases i <;> simp
  obtain ⟨w, hw, hcross⟩ := (isInPositiveOrder_iff _).1 h
  obtain ⟨h0, e0⟩ := hw 0
  obtain ⟨h1, e1⟩ := hw 1
  obtain ⟨h2, e2⟩ := hw 2
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ h0 _).1 e0.symm
  obtain ⟨d, hd⟩ := (mk_eq_mk_iff' ℝ _ _ h1 _).1 e1.symm
  have c01 := hcross 0 1 (by decide)
  have c02 := hcross 0 2 (by decide)
  have c12 := hcross 1 2 (by decide)
  simp [crossValue, ← hc, ← hd] at c01 c02 c12
  have hne : w 2 1 ≠ 0 := fun h => by simp [h] at c02
  refine ⟨w 2 0 / w 2 1, ?_, inv_smul_eq_iff.1 (e2.trans
    (mk_eq_of_eq_smul _ _ (w 2 1) (funext fun i => ?_)))⟩
  · rcases lt_trichotomy c 0 with hc' | rfl | hc'
    · have hd' : 0 < d := by nlinarith
      have : 0 < w 2 1 := by nlinarith
      have : 0 < w 2 0 := by nlinarith
      positivity
    · simp at c01
    · have hd' : d < 0 := by nlinarith
      exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · fin_cases i <;> simp [mul_div_cancel₀, hne]

namespace IsAxisFrame

/-- The element pushes the points of the arc towards its attracting point. -/
theorem isInPositiveOrder_smul (h : IsAxisFrame M P lam) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x]) :
    IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x, M • x] := by
  obtain ⟨t, ht, rfl⟩ := exists_slopePoint_of_isInPositiveOrder P hx
  rw [h.smul_slopePoint]
  have h2 := h.one_lt_sq
  convert isInPositiveOrder_slopes P (t := ![t, lam ^ 2 * t]) ?_ ?_ using 1
  · funext i
    fin_cases i <;> rfl
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp; nlinarith
  · intro i
    fin_cases i <;> simp <;> nlinarith

/-- A power of the element pushes any point of the arc beyond any other. -/
theorem exists_pow_smul (h : IsAxisFrame M P lam) {x y : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x])
    (hy : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, y]) :
    ∃ N : ℕ, IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x, M ^ N • y] := by
  obtain ⟨s, hs, rfl⟩ := exists_slopePoint_of_isInPositiveOrder P hx
  obtain ⟨t, ht, rfl⟩ := exists_slopePoint_of_isInPositiveOrder P hy
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (s / t) h.one_lt_sq
  rw [div_lt_iff₀ ht] at hN
  refine ⟨N, ?_⟩
  rw [h.pow_smul_slopePoint]
  convert isInPositiveOrder_slopes P (t := ![s, (lam ^ 2) ^ N * t]) ?_ ?_ using 1
  · funext i
    fin_cases i <;> rfl
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using hN
  · intro i
    fin_cases i <;> simp <;> linarith

end IsAxisFrame

/-- A point that is neither end of an axis lies on one of the two arcs. -/
theorem isInPositiveOrder_axis_or {x : ℙ ℝ (Fin 2 → ℝ)}
    (h1 : x ≠ P • slopeInfty) (h2 : x ≠ P • slopePoint 0) :
    IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, x] ∨
      IsInPositiveOrder ![P • slopePoint 0, P • slopeInfty, x] := by
  rcases eq_slopeInfty_or_eq_slopePoint (P⁻¹ • x) with hy | ⟨t, hy⟩
  · exact absurd (inv_smul_eq_iff.1 hy) h1
  rw [inv_smul_eq_iff] at hy
  subst hy
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine .inr ?_
    have h : IsInPositiveOrder ![slopePoint 0, slopeInfty, slopePoint t] := by
      refine (isInPositiveOrder_iff _).2 ⟨![![0, 1], ![1, 0], ![-t, -1]], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨fun h => one_ne_zero (α := ℝ) (congrFun h 1), rfl⟩
        · exact ⟨fun h => one_ne_zero (α := ℝ) (congrFun h 0), rfl⟩
        · exact ⟨fun h => by simpa using congrFun h 1,
            mk_eq_of_eq_smul _ _ (-1) (funext fun i => by fin_cases i <;> simp)⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [crossValue] at hij ⊢
        linarith
    convert IsInPositiveOrder.smul h P using 1
    funext i
    fin_cases i <;> rfl
  · exact absurd rfl h2
  · refine .inl ?_
    convert isInPositiveOrder_slopes P (t := ![t]) ?_ ?_ using 1
    · funext i
      fin_cases i <;> rfl
    · exact Subsingleton.strictMono _
    · intro i
      fin_cases i
      simpa using ht

namespace IsAxisFrame

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}

/-- The attracting point of an axis of a lift is an endpoint. -/
theorem infty_mem (h : IsAxisFrame M P lam) {η : Γ} (hM : (M : PSL(2, ℝ)) = ρ₀ η) :
    P • slopeInfty ∈ geodesicEndpoints ρ₀ := by
  have ha := isAttracting_frameInfty h.1 hM (l := lam) (by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, mul_assoc, h.2,
      ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, axisMatrix, one_div])
  exact ⟨η, ha.ne_one, ha⟩

/-- The repelling point of an axis of a lift is an endpoint. -/
theorem zero_mem (h : IsAxisFrame M P lam) {η : Γ} (hM : (M : PSL(2, ℝ)) = ρ₀ η) :
    P • slopePoint 0 ∈ geodesicEndpoints ρ₀ := by
  obtain ⟨W, hW, h0, -⟩ := h.inv
  rw [← h0]
  refine hW.infty_mem (η := η⁻¹) ?_
  rw [map_inv, ← hM]
  rfl

/-- In a discrete group, a lift that fixes the attracting point of an axis fixes the repelling
one. -/
theorem smul_zero_of_smul_infty (h₀ : IsDiscreteFaithful ρ₀) (h : IsAxisFrame M P lam) {η : Γ}
    (hM : (M : PSL(2, ℝ)) = ρ₀ η) {δ : Γ} {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ δ)
    (hfix : N • (P • slopeInfty) = P • slopeInfty) :
    N • (P • slopePoint 0) = P • slopePoint 0 := by
  set Q : SL(2, ℝ) := P⁻¹ * N * P with hQ
  have hfixQ : Q • slopeInfty = slopeInfty := by rw [hQ, mul_smul, mul_smul, hfix, inv_smul_smul]
  have hQ10 := (smul_slopeInfty_eq_self_iff Q).1 hfixQ
  suffices hQ01 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 by
    have e := (smul_slopePoint_zero_eq_self_iff Q).2 hQ01
    rwa [hQ, mul_smul, mul_smul, inv_smul_eq_iff] at e
  set x := (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hdetQ : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
    have hd : (Q : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := Q.2
    rw [Matrix.det_fin_two, hQ10, mul_zero, sub_zero] at hd
    exact hd
  set U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    !![(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0, s; 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1] with hU
  let U' : ℝ → SL(2, ℝ) := fun s => ⟨U s, by simp [hU, Matrix.det_fin_two_of, hdetQ]⟩
  let T : ℝ → SL(2, ℝ) := fun s => P * U' s * P⁻¹
  have hU' : Continuous U := continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hU] <;> fun_prop
  have hU'' : Continuous U' := Continuous.subtype_mk hU' _
  have hT : Continuous T := by
    show Continuous fun s => P * U' s * P⁻¹
    exact (continuous_const.mul hU'').mul continuous_const
  have hTP : ∀ s, (T s : Matrix (Fin 2) (Fin 2) ℝ) * P =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * U s := fun s => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, show T s * P = P * U' s by simp [T],
      Matrix.SpecialLinearGroup.coe_mul]
  have hl0 : ∀ k : ℕ, lam ^ k ≠ 0 := fun k => pow_ne_zero k h.ne_zero
  have hlift : ∀ k, (M⁻¹) ^ k * N * M ^ k = T (x / (lam ^ k) ^ 2) := by
    intro k
    refine mul_right_cancel (b := P) ?_
    refine Subtype.ext ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, hTP]
    have eN : (N : Matrix (Fin 2) (Fin 2) ℝ) * P = (P : Matrix (Fin 2) (Fin 2) ℝ) * Q := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hQ]
      simp [mul_assoc]
    rw [mul_assoc, h.coe_pow_mul, mul_assoc, ← mul_assoc (N : Matrix (Fin 2) (Fin 2) ℝ), eN,
      mul_assoc, ← mul_assoc ((M⁻¹ ^ k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ), h.coe_inv_pow_mul,
      mul_assoc]
    congr 1
    have := hl0 k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hU, axisMatrix, Matrix.mul_apply, Fin.sum_univ_two, hQ10] <;> field_simp
    rfl
  have hfin := finite_setOf_exists_lift h₀ ((isCompact_Icc (a := -|x|) (b := |x|)).image hT)
  have hmaps : Set.MapsTo (fun k : ℕ => (η⁻¹) ^ k * δ * η ^ k) Set.univ
      {γ : Γ | ∃ M' ∈ T '' Set.Icc (-|x|) |x|, (M' : PSL(2, ℝ)) = ρ₀ γ} := by
    intro k _
    refine ⟨_, ⟨x / (lam ^ k) ^ 2, ?_, rfl⟩, ?_⟩
    · have h1 : 1 ≤ (lam ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact one_le_pow₀ h.one_lt_sq.le
      have hle : |x / (lam ^ k) ^ 2| ≤ |x| := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (lam ^ k) ^ 2 by linarith)]
        exact div_le_self (abs_nonneg x) h1
      exact ⟨(abs_le.1 hle).1, (abs_le.1 hle).2⟩
    · rw [← hlift, map_mul, map_mul, map_pow, map_pow, map_inv, ← hM, ← hN]
      rfl
  obtain ⟨i, -, j, -, hij, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmaps hfin
  have hz : ((T (x / (lam ^ i) ^ 2) : SL(2, ℝ)) : PSL(2, ℝ)) = T (x / (lam ^ j) ^ 2) := by
    have e := congrArg ρ₀ he
    simp only [map_mul, map_pow, map_inv, ← hM, ← hN] at e
    rw [← hlift, ← hlift]
    exact e
  rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff] at hz
  obtain ⟨r, -, hr⟩ := hz
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hr
  have e : U (x / (lam ^ j) ^ 2) = r • U (x / (lam ^ i) ^ 2) := by
    have e1 : ((T (x / (lam ^ j) ^ 2) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * P =
        r • (((T (x / (lam ^ i) ^ 2) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * P) := by
      conv_lhs => rw [← mul_inv_cancel_left (T (x / (lam ^ i) ^ 2)) (T (x / (lam ^ j) ^ 2)),
        Matrix.SpecialLinearGroup.coe_mul, ← hr]
      simp
    rw [hTP, hTP, ← Matrix.mul_smul] at e1
    have e2 := congrArg (((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * ·) e1
    simpa only [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul] using e2
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp [hU] at e00 e01
  have hr1 : r = 1 := (mul_left_eq_self₀.1 e00.symm).resolve_right
    (left_ne_zero_of_mul_eq_one hdetQ)
  rw [hr1, one_mul] at e01
  by_contra hx
  have hne : (lam ^ 2) ^ i ≠ (lam ^ 2) ^ j := fun hp =>
    hij (pow_right_injective₀ (by linarith [h.one_lt_sq]) h.one_lt_sq.ne' hp)
  have hli := hl0 i
  have hlj := hl0 j
  rw [← pow_mul, ← pow_mul, mul_comm 2 i, mul_comm 2 j, pow_mul, pow_mul] at hne
  field_simp at e01
  exact hne e01

end IsAxisFrame

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}

/-- Every endpoint is the attracting point of an axis of a lift. -/
theorem exists_isAxisFrame_of_mem {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀) :
    ∃ (η : Γ) (M P : SL(2, ℝ)) (lam : ℝ),
      (M : PSL(2, ℝ)) = ρ₀ η ∧ IsAxisFrame M P lam ∧ P • slopeInfty = x := by
  obtain ⟨η, -, M, lam, v, hv, hM, hlam, hMv, rfl⟩ := hx
  obtain ⟨P, hP, hPx⟩ := exists_isAxisFrame hv hlam hMv
  exact ⟨η, M, P, lam, hM, hP, hPx⟩

/-- **Linking.**  For a discrete cocompact group, some lift `L` carries the two ends `b`, `a` of
an axis and an endpoint `z` between them into the arc from `b` to `a` in this order, and `L • a`
lies before the translate of `L • b` by a power of the element of the axis. -/
theorem IsAxisFrame.exists_linking (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (h : IsAxisFrame M P lam) :
    ∃ (δ : Γ) (L : SL(2, ℝ)), (L : PSL(2, ℝ)) = ρ₀ δ ∧ ∃ z ∈ geodesicEndpoints ρ₀,
      IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, z] ∧ ∃ N : ℕ,
        IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, L • (P • slopePoint 0), L • z,
          L • (P • slopeInfty), M ^ N • (L • (P • slopePoint 0))] := by
  have key : ∀ lo hi : ℝ, lo < hi → ∃ (η : Γ) (M' P' : SL(2, ℝ)) (lam' p r : ℝ),
      (M' : PSL(2, ℝ)) = ρ₀ η ∧ IsAxisFrame M' P' lam' ∧
        ((P⁻¹ * P' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = p ∧
        ((P⁻¹ * P' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = r ∧
        r ≠ 0 ∧ lo < p / r ∧ p / r < hi := by
    intro lo hi hlh
    obtain ⟨v, hv, hmem, hv1, hlo, hhi⟩ := exists_endpoint_slope hC hcov P hlh
    obtain ⟨η, M', P', lam', hM', hP', hx⟩ := exists_isAxisFrame_of_mem hmem
    obtain ⟨c, hc, hcol⟩ := exists_smul_eq_col (P⁻¹ * P') (mulVec_ne_zero P⁻¹ hv)
      (by rw [mul_smul, hx, smul_mk_eq])
    refine ⟨η, M', P', lam', _, _, hM', hP', congrFun hcol 0, congrFun hcol 1, ?_, ?_, ?_⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul]
    · exact mul_ne_zero hc hv1
    · rwa [mul_div_mul_left _ _ hc]
    · rwa [mul_div_mul_left _ _ hc]
  obtain ⟨η₁, M₁, P₁, l₁, p₁, r₁, hM₁, hP₁, hp₁, hr₁, hr₁0, ht₁, -⟩ := key 1 2 one_lt_two
  obtain ⟨η₂, M₂, P₂, l₂, p₂, r₂, hM₂, hP₂, hp₂, hr₂, hr₂0, -, ht₂⟩ :=
    key (-2) (-1) (by norm_num)
  have hne : P₁ • slopeInfty ≠ P₂ • slopeInfty := fun he => by
    have e1 := smul_slopeInfty (P⁻¹ * P₁) (by rwa [hr₁])
    have e2 := smul_slopeInfty (P⁻¹ * P₂) (by rwa [hr₂])
    rw [mul_smul, hp₁, hr₁, he, ← mul_smul, e2, hp₂, hr₂] at e1
    have := slopePoint_injective e1
    linarith
  have hne0 : P₁ • slopePoint 0 ≠ P₂ • slopePoint 0 := fun he => by
    obtain ⟨W₁, hW₁, a₁, b₁⟩ := hP₁.inv
    obtain ⟨W₂, hW₂, a₂, b₂⟩ := hP₂.inv
    have hM₁' : ((M₁⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ η₁⁻¹ := by rw [map_inv, ← hM₁]; rfl
    have hM₂' : ((M₂⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ η₂⁻¹ := by rw [map_inv, ← hM₂]; rfl
    have hfix := hW₁.smul_zero_of_smul_infty h₀ hM₁' hM₂'
      (by rw [a₁, he, ← a₂, hW₂.smul_infty])
    rw [b₁] at hfix
    rcases hW₂.eq_of_smul_eq hfix with hc | hc
    · rw [a₂, ← he] at hc
      exact slopePoint_ne_slopeInfty 0 (MulAction.injective P₁ hc).symm
    · rw [b₂] at hc
      exact hne hc
  set Q₁ : Matrix (Fin 2) (Fin 2) ℝ := ((P⁻¹ * P₁ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  set Q₂ : Matrix (Fin 2) (Fin 2) ℝ := ((P₂⁻¹ * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) with hQ₂
  set X : Matrix (Fin 2) (Fin 2) ℝ := ((P₁⁻¹ * P₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  have hX : X 0 1 ≠ 0 := fun hX => hne0 <| by
    have e := (smul_slopePoint_zero_eq_self_iff (P₁⁻¹ * P₂)).2 hX
    rw [mul_smul, inv_smul_eq_iff] at e
    exact e.symm
  set K : ℕ → SL(2, ℝ) := fun n => P⁻¹ * (M₁ ^ n * (M₂⁻¹) ^ n) * P
  have hK : ∀ n i j, (l₁ ^ n * l₂ ^ n)⁻¹ * (K n : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Q₁ i 0 * X 0 0 * Q₂ 0 j * ((l₂ ^ 2)⁻¹) ^ n + Q₁ i 0 * X 0 1 * Q₂ 1 j +
        Q₁ i 1 * X 1 0 * Q₂ 0 j * (((l₁ ^ 2)⁻¹) ^ n * ((l₂ ^ 2)⁻¹) ^ n) +
          Q₁ i 1 * X 1 1 * Q₂ 1 j * ((l₁ ^ 2)⁻¹) ^ n := by
    intro n i j
    have e : (K n : Matrix (Fin 2) (Fin 2) ℝ) =
        Q₁ * axisMatrix (l₁ ^ n) * (X * axisMatrix (l₂ ^ n)⁻¹) * Q₂ := by
      have e₀ : K n = P⁻¹ * (M₁ ^ n * P₁) * ((P₁⁻¹ * ((M₂⁻¹) ^ n * P₂)) * (P₂⁻¹ * P)) := by
        simp [K, mul_assoc]
      rw [e₀]
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      rw [hP₁.coe_pow_mul, hP₂.coe_inv_pow_mul]
      simp only [Q₁, X, hQ₂, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
    have := pow_ne_zero n hP₁.ne_zero
    have := pow_ne_zero n hP₂.ne_zero
    have hp : ∀ l : ℝ, ((l ^ 2)⁻¹) ^ n = ((l ^ n) ^ 2)⁻¹ := fun l => by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [e, hp l₁, hp l₂]
    generalize l₁ ^ n = a at *
    generalize l₂ ^ n = b at *
    simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  have hlim : ∀ i j, Tendsto (fun n => (l₁ ^ n * l₂ ^ n)⁻¹ * (K n : Matrix (Fin 2) (Fin 2) ℝ) i j)
      atTop (𝓝 (Q₁ i 0 * X 0 1 * Q₂ 1 j)) := by
    intro i j
    simp only [hK]
    have d : ∀ {l : ℝ}, 1 < l ^ 2 → Tendsto (fun n : ℕ => ((l ^ 2)⁻¹) ^ n) atTop (𝓝 0) :=
      fun hl => tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (sq_nonneg _))
        (inv_lt_one_of_one_lt₀ hl)
    simpa using (((d hP₂.one_lt_sq).const_mul (Q₁ i 0 * X 0 0 * Q₂ 0 j)).add_const
      (Q₁ i 0 * X 0 1 * Q₂ 1 j) |>.add (((d hP₁.one_lt_sq).mul (d hP₂.one_lt_sq)).const_mul
        (Q₁ i 1 * X 1 0 * Q₂ 0 j))).add ((d hP₁.one_lt_sq).const_mul (Q₁ i 1 * X 1 1 * Q₂ 1 j))
  have hq0 : Q₂ 1 0 = -r₂ ∧ Q₂ 1 1 = p₂ := by
    rw [hQ₂, show P₂⁻¹ * P = (P⁻¹ * P₂)⁻¹ by simp, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ← hp₂, ← hr₂]
    simp
  have hs₁ : 0 < p₁ * r₁ := by
    have e : p₁ * r₁ = p₁ / r₁ * r₁ ^ 2 := by field_simp
    rw [e]
    exact mul_pos (by linarith) (by positivity)
  have hs₂ : p₂ * r₂ < 0 := by
    have e : p₂ * r₂ = p₂ / r₂ * r₂ ^ 2 := by field_simp
    rw [e]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have hr' : Q₁ 1 0 = r₁ := hr₁
  have hp' : Q₁ 0 0 = p₁ := hp₁
  have hp₂0 : p₂ ≠ 0 := left_ne_zero_of_mul hs₂.ne
  have g₁ : 0 < Q₁ 0 0 * X 0 1 * Q₂ 1 1 * (Q₁ 1 0 * X 0 1 * Q₂ 1 1) := by
    rw [hp', hr', show p₁ * X 0 1 * Q₂ 1 1 * (r₁ * X 0 1 * Q₂ 1 1) =
      p₁ * r₁ * (X 0 1 * Q₂ 1 1) ^ 2 by ring, hq0.2]
    exact mul_pos hs₁ (by positivity)
  have g₂ : 0 < Q₁ 1 0 * X 0 1 * Q₂ 1 0 * (Q₁ 1 0 * X 0 1 * Q₂ 1 1) := by
    rw [hr', hq0.1, hq0.2,
      show r₁ * X 0 1 * -r₂ * (r₁ * X 0 1 * p₂) = -(p₂ * r₂) * (r₁ * X 0 1) ^ 2 by ring]
    exact mul_pos (neg_pos.2 hs₂) (by positivity)
  obtain ⟨n, hn₁, hn₂⟩ := ((((hlim 0 1).mul (hlim 1 1)).eventually (lt_mem_nhds g₁)).and
    (((hlim 1 0).mul (hlim 1 1)).eventually (lt_mem_nhds g₂))).exists
  rw [mul_mul_mul_comm] at hn₁ hn₂
  have hL₁ := pos_of_mul_pos_right hn₁ (mul_self_nonneg _)
  have hL₂ := pos_of_mul_pos_right hn₂ (mul_self_nonneg _)
  set A : Matrix (Fin 2) (Fin 2) ℝ := (K n : Matrix (Fin 2) (Fin 2) ℝ)
  have hA11 : A 1 1 ≠ 0 := right_ne_zero_of_mul hL₁.ne'
  have hA10 : A 1 0 ≠ 0 := left_ne_zero_of_mul hL₂.ne'
  have hlt : A 0 1 / A 1 1 < A 0 0 / A 1 0 := by
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact (K n).2
    rw [← sub_pos, show A 0 0 / A 1 0 - A 0 1 / A 1 1 = (A 1 0 * A 1 1)⁻¹ by
      field_simp; linear_combination hd]
    exact inv_pos.2 hL₂
  have hpos : 0 < A 0 1 / A 1 1 := by
    rw [show A 0 1 / A 1 1 = A 0 1 * A 1 1 / A 1 1 ^ 2 by field_simp]
    exact div_pos hL₁ (by positivity)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (A 0 0 / A 1 0 / (A 0 1 / A 1 1)) h.one_lt_sq
  rw [div_lt_iff₀ hpos] at hN
  obtain ⟨v, hv, hz, hv1, hlo, hhi⟩ := exists_endpoint_slope hC hcov P one_lt_two
  set v' := ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v with hv'
  have hzc : mk ℝ v hv = P • slopePoint (v' 0 / v' 1) := by
    rw [← inv_smul_eq_iff, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _ (v' 1) (funext fun i => ?_)
    rw [← hv', Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · exact (mul_div_cancel₀ _ hv1).symm
    · exact (mul_one _).symm
  generalize v' 0 / v' 1 = c at hlo hhi hzc
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact (K n).2
  have hden : 0 < (A 1 0 * c + A 1 1) * A 1 1 := by
    rw [show (A 1 0 * c + A 1 1) * A 1 1 = A 1 0 * A 1 1 * c + A 1 1 ^ 2 by ring]
    have : 0 < A 1 1 ^ 2 := by positivity
    nlinarith
  have hden' : 0 < (A 1 0 * c + A 1 1) * A 1 0 := by
    rw [show (A 1 0 * c + A 1 1) * A 1 0 = A 1 0 ^ 2 * c + A 1 0 * A 1 1 by ring]
    have : 0 < A 1 0 ^ 2 * c := mul_pos (by positivity) (by linarith)
    linarith
  have hden0 : A 1 0 * c + A 1 1 ≠ 0 := left_ne_zero_of_mul hden.ne'
  set u := (A 0 0 * c + A 0 1) / (A 1 0 * c + A 1 1) with hu
  have hu₁ : A 0 1 / A 1 1 < u := by
    rw [← sub_pos, show u - A 0 1 / A 1 1 = c / ((A 1 0 * c + A 1 1) * A 1 1) by
      rw [hu, div_sub_div _ _ hden0 hA11]; congr 1; linear_combination c * hd]
    exact div_pos (by linarith) hden
  have hu₂ : u < A 0 0 / A 1 0 := by
    rw [← sub_pos, show A 0 0 / A 1 0 - u = ((A 1 0 * c + A 1 1) * A 1 0)⁻¹ by
      rw [hu, div_sub_div _ _ hA10 hden0, inv_eq_one_div, mul_comm (A 1 0 * c + A 1 1)]
      congr 1
      linear_combination hd]
    exact inv_pos.2 hden'
  refine ⟨η₁ ^ n * (η₂⁻¹) ^ n, M₁ ^ n * (M₂⁻¹) ^ n, ?_, _, hz, ?_, N, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_inv, ← hM₁, ← hM₂]
    rfl
  · rw [hzc]
    convert isInPositiveOrder_slopes P (t := ![c]) (Subsingleton.strictMono _) ?_ using 1
    · funext i
      fin_cases i <;> rfl
    · intro i
      fin_cases i
      show 0 < c
      linarith
  have eK : ∀ y : ℙ ℝ (Fin 2 → ℝ), (M₁ ^ n * (M₂⁻¹) ^ n) • (P • y) = P • (K n • y) := fun y => by
    simp only [K, ← mul_smul, mul_assoc, mul_inv_cancel_left]
  have hKc : K n • slopePoint c = slopePoint u := by
    rw [slopePoint, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _ (A 1 0 * c + A 1 1) (funext fun i => ?_)
    fin_cases i <;>
      simp [A, hu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀, hden0]
  rw [hzc, eK, eK, eK, smul_slopePoint_zero (K n) hA11, smul_slopeInfty (K n) hA10, hKc,
    h.pow_smul_slopePoint]
  convert isInPositiveOrder_slopes P
    (t := ![A 0 1 / A 1 1, u, A 0 0 / A 1 0, (lam ^ 2) ^ N * (A 0 1 / A 1 1)]) ?_ ?_ using 1
  · funext i
    fin_cases i <;> rfl
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i <;> simp <;> linarith

end GarsideBaxter.HigherTeichmuller
