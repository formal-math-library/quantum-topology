import Canon.Lemmas.FreeFermion.Localizer
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spin matrices on the window

The window `-j, …, j` carries the spin-`j` matrices. In the eigenbasis of the first spin matrix the
other two become ladder matrices. The top eigenvector is the binomial vector.
-/

namespace FreeFermion

open Matrix Finset

variable (j : ℕ)

/-- The weight of the step between two adjacent sites. -/
noncomputable def ladder (i l : ℤ) : ℝ :=
  Real.sqrt (((j : ℝ) - (min i l : ℤ)) * ((j : ℝ) + (max i l : ℤ)))

/-- The raising matrix in the position basis. -/
noncomputable def spinUp : Matrix (Site j) (Site j) ℂ :=
  Matrix.of fun i l => if i.pos = l.pos + 1 then (ladder j i.pos l.pos : ℂ) else 0

/-- The position matrix. -/
noncomputable def spinZ : Matrix (Site j) (Site j) ℂ := diagonal fun i => (i.pos : ℂ)

/-- The first spin matrix. -/
noncomputable def spinX : Matrix (Site j) (Site j) ℂ := (1 / 2 : ℂ) • (spinUp j + (spinUp j)ᴴ)

/-- The second spin matrix, times `i`. -/
noncomputable def spinY : Matrix (Site j) (Site j) ℂ := (1 / 2 : ℂ) • (spinUp j - (spinUp j)ᴴ)

/-- The raising matrix for the first spin matrix. -/
noncomputable def spinPlus : Matrix (Site j) (Site j) ℂ := spinZ j - spinY j

/-- The lowering matrix for the first spin matrix. -/
noncomputable def spinMinus : Matrix (Site j) (Site j) ℂ := spinZ j + spinY j

/-- The step weight is symmetric. -/
lemma ladder_comm (i l : ℤ) : ladder j i l = ladder j l i := by
  simp [ladder, min_comm, max_comm]

/-- The step weight is even. -/
lemma ladder_neg (i l : ℤ) : ladder j (-i) (-l) = ladder j i l := by
  simp only [ladder, min_neg_neg, max_neg_neg]
  push_cast
  congr 1
  ring

/-- The square of a step weight. -/
lemma ladder_sq (i : ℤ) (hi : -(j : ℤ) ≤ i) (hi' : i ≤ j) :
    (ladder j (i + 1) i : ℂ) * ladder j (i + 1) i = ((j : ℂ) - i) * ((j : ℂ) + i + 1) := by
  rw [← Complex.ofReal_mul, ladder, Real.mul_self_sqrt]
  · rw [min_eq_right (by omega), max_eq_left (by omega)]
    push_cast
    ring
  · rw [min_eq_right (by omega), max_eq_left (by omega)]
    have h1 : (i : ℝ) ≤ j := by exact_mod_cast hi'
    have h2 : -(j : ℝ) ≤ i := by exact_mod_cast hi
    push_cast
    exact mul_nonneg (by linarith) (by linarith)

/-- The entries of the adjoint of the raising matrix. -/
lemma spinUp_conjTranspose_apply (i l : Site j) :
    (spinUp j)ᴴ i l = if l.pos = i.pos + 1 then (ladder j l.pos i.pos : ℂ) else 0 := by
  simp only [conjTranspose_apply, spinUp, of_apply]
  split_ifs <;> simp

/-- Position and raising. -/
lemma spinZ_mul_spinUp : spinZ j * spinUp j - spinUp j * spinZ j = spinUp j := by
  ext i l
  simp only [spinZ, Matrix.sub_apply, diagonal_mul, mul_diagonal, spinUp, of_apply]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

/-- Position and lowering. -/
lemma spinZ_mul_spinDown :
    spinZ j * (spinUp j)ᴴ - (spinUp j)ᴴ * spinZ j = -(spinUp j)ᴴ := by
  ext i l
  simp only [spinZ, Matrix.sub_apply, Matrix.neg_apply, diagonal_mul, mul_diagonal,
    spinUp_conjTranspose_apply]
  split_ifs with h
  · rw [h]; push_cast; ring
  · simp

/-- Raising and lowering. -/
lemma spinUp_commutator :
    spinUp j * (spinUp j)ᴴ - (spinUp j)ᴴ * spinUp j = (2 : ℂ) • spinZ j := by
  ext i l
  have hi := Finset.mem_Icc.1 i.2
  simp only [Matrix.sub_apply, Matrix.smul_apply, spinZ, diagonal_apply, mul_apply,
    spinUp_conjTranspose_apply, smul_eq_mul]
  simp only [spinUp, of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hil : i = l
  · subst hil
    simp only [if_true]
    have e1 : ∑ x : Site j, (if i.pos = x.pos + 1 then
        (if i.pos = x.pos + 1 then (ladder j i.pos x.pos : ℂ) * (ladder j i.pos x.pos : ℂ) else 0)
        else 0) = ((j : ℂ) - i.pos + 1) * ((j : ℂ) + i.pos) := by
      by_cases h : -(j : ℤ) < i.pos
      · rw [sum_eq_single ⟨i.pos - 1, Finset.mem_Icc.2 ⟨by omega, by simp only [Site.pos] at *; omega⟩⟩
          (fun x _ hx => if_neg fun hx' => hx (Subtype.ext (by simp only [Site.pos] at *; omega)))
          (by simp)]
        simp only [Site.pos, sub_add_cancel, if_true]
        have := ladder_sq j (i.pos - 1) (by omega) (by simp only [Site.pos] at *; omega)
        simp only [Site.pos, sub_add_cancel] at this
        rw [this]; push_cast; ring
      · rw [sum_eq_zero fun x _ => if_neg fun hx' => h (by
          have := Finset.mem_Icc.1 x.2; simp only [Site.pos] at *; omega)]
        have : i.pos = -(j : ℤ) := by simp only [Site.pos] at *; omega
        rw [this]; push_cast; ring
    have e2 : ∑ x : Site j, (if x.pos = i.pos + 1 then
        (if x.pos = i.pos + 1 then (ladder j x.pos i.pos : ℂ) * (ladder j x.pos i.pos : ℂ) else 0)
        else 0) = ((j : ℂ) - i.pos) * ((j : ℂ) + i.pos + 1) := by
      by_cases h : i.pos < (j : ℤ)
      · rw [sum_eq_single ⟨i.pos + 1, Finset.mem_Icc.2 ⟨by simp only [Site.pos] at *; omega, by omega⟩⟩
          (fun x _ hx => if_neg fun hx' => hx (Subtype.ext hx'))
          (by simp)]
        simp only [Site.pos, if_true]
        exact ladder_sq j i.pos hi.1 hi.2
      · rw [sum_eq_zero fun x _ => if_neg fun hx' => h (by
          have := Finset.mem_Icc.1 x.2; simp only [Site.pos] at *; omega)]
        have : i.pos = (j : ℤ) := by simp only [Site.pos] at *; omega
        rw [this]; push_cast; ring
    simp only [Site.pos] at e1 e2 ⊢
    rw [e1, e2]
    ring
  · simp only [if_neg hil]
    rw [sum_eq_zero fun x _ => ?_, sum_eq_zero fun x _ => ?_, sub_zero]
    all_goals
      refine ite_eq_right_iff.2 fun h1 => ite_eq_right_iff.2 fun h2 => ?_
      exact absurd (Subtype.ext (show i.pos = l.pos by omega)) hil

/-- The lowering matrix is the adjoint of the raising one. -/
lemma spinMinus_conjTranspose : (spinMinus j)ᴴ = spinPlus j := by
  have : (spinZ j)ᴴ = spinZ j := by
    simp [spinZ, diagonal_conjTranspose]
  simp only [spinMinus, spinPlus, spinY, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, this]
  rw [show star (1 / 2 : ℂ) = 1 / 2 by simp]
  module

/-- The position matrix from the ladder matrices. -/
lemma spinZ_eq : spinZ j = (1 / 2 : ℂ) • (spinPlus j + spinMinus j) := by
  simp only [spinPlus, spinMinus]; module

/-- The second spin matrix from the ladder matrices. -/
lemma spinY_eq : spinY j = (1 / 2 : ℂ) • (spinMinus j - spinPlus j) := by
  simp only [spinPlus, spinMinus]; module

/-- The first spin matrix lowers. -/
lemma spinX_mul_spinMinus : spinX j * spinMinus j - spinMinus j * spinX j = -spinMinus j := by
  have h1 := spinZ_mul_spinUp j
  have h2 := spinZ_mul_spinDown j
  have h3 := spinUp_commutator j
  simp only [spinX, spinMinus, spinY, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_add,
    add_mul, smul_sub, smul_add, smul_smul]
  linear_combination (norm := module) (-(1 / 2) : ℂ) • h1 + (-(1 / 2) : ℂ) • h2 + (-(1 / 2) : ℂ) • h3

/-- The commutator of the ladder matrices. -/
lemma spinPlus_mul_spinMinus :
    spinPlus j * spinMinus j = spinMinus j * spinPlus j + (2 : ℂ) • spinX j := by
  have h1 := spinZ_mul_spinUp j
  have h2 := spinZ_mul_spinDown j
  simp only [spinX, spinPlus, spinMinus, spinY, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    mul_add, add_mul, smul_sub, smul_add, smul_smul]
  linear_combination (norm := module) h1 - h2

/-- The binomial vector. -/
noncomputable def topVec (i : Site j) : ℂ :=
  ((Real.sqrt ((2 * j).choose ((j : ℤ) + i.pos).toNat) / 2 ^ j : ℝ) : ℂ)

/-- The binomial identity behind the top eigenvector. -/
lemma ladder_mul_choose (k : ℕ) (hk : k < 2 * j) :
    ladder j ((k : ℤ) + 1 - j) ((k : ℤ) - j) * Real.sqrt ((2 * j).choose k) =
        ((k : ℝ) + 1) * Real.sqrt ((2 * j).choose (k + 1)) ∧
      ladder j ((k : ℤ) + 1 - j) ((k : ℤ) - j) * Real.sqrt ((2 * j).choose (k + 1)) =
        (2 * j - k : ℝ) * Real.sqrt ((2 * j).choose k) := by
  have hk' : (k : ℝ) ≤ 2 * j := by exact_mod_cast hk.le
  have hc : ((2 * j).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      ((2 * j).choose k : ℝ) * (2 * j - k) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq (2 * j) k)
    push_cast [Nat.cast_sub hk.le] at this
    exact this
  have hl : ladder j ((k : ℤ) + 1 - j) ((k : ℤ) - j) = Real.sqrt ((2 * j - k) * ((k : ℝ) + 1)) := by
    rw [ladder, min_eq_right (by omega), max_eq_left (by omega)]; congr 1; push_cast; ring
  constructor
  · rw [hl, ← Real.sqrt_mul (by nlinarith), show ((2 * (j : ℝ) - k) * ((k : ℝ) + 1)) *
        ((2 * j).choose k : ℝ) = ((k : ℝ) + 1) ^ 2 * ((2 * j).choose (k + 1) : ℝ) by
      linear_combination -((k : ℝ) + 1) * hc,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  · rw [hl, ← Real.sqrt_mul (by nlinarith), show ((2 * (j : ℝ) - k) * ((k : ℝ) + 1)) *
        ((2 * j).choose (k + 1) : ℝ) = (2 * j - k : ℝ) ^ 2 * ((2 * j).choose k : ℝ) by
      linear_combination (2 * (j : ℝ) - k) * hc,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

/-- The binomial vector under the raising matrix and its adjoint. -/
lemma spinUp_mulVec_topVec (i : Site j) :
    (spinUp j *ᵥ topVec j) i = ((j : ℂ) + i.pos) * topVec j i ∧
      ((spinUp j)ᴴ *ᵥ topVec j) i = ((j : ℂ) - i.pos) * topVec j i := by
  have hi := Finset.mem_Icc.1 i.2
  constructor
  · simp only [mulVec, dotProduct, spinUp, of_apply, ite_mul, zero_mul]
    by_cases h : -(j : ℤ) < i.pos
    · rw [sum_eq_single ⟨i.pos - 1, Finset.mem_Icc.2 ⟨by omega, by simp only [Site.pos] at *; omega⟩⟩
        (fun x _ hx => if_neg fun hx' => hx (Subtype.ext (by simp only [Site.pos] at *; omega)))
        (by simp)]
      simp only [Site.pos, sub_add_cancel, if_true, topVec]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (i : ℤ) = (k : ℤ) + 1 - j :=
        ⟨((i : ℤ) + j - 1).toNat, by simp only [Site.pos] at *; omega⟩
      have hkj : k < 2 * j := by omega
      rw [hk, show ((k : ℤ) + 1 - j - 1) = (k : ℤ) - j by ring,
        show ((j : ℤ) + ((k : ℤ) - j)).toNat = k by omega,
        show ((j : ℤ) + ((k : ℤ) + 1 - j)).toNat = k + 1 by omega]
      rw [← Complex.ofReal_mul, show ((j : ℂ) + (((k : ℤ) + 1 - j : ℤ) : ℂ)) = (((k : ℝ) + 1 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_mul, mul_div_assoc', (ladder_mul_choose j k hkj).1,
        mul_div_assoc]
    · have : i.pos = -(j : ℤ) := by simp only [Site.pos] at *; omega
      rw [sum_eq_zero fun x _ => if_neg fun hx' => h (by
        have := Finset.mem_Icc.1 x.2; simp only [Site.pos] at *; omega), this]
      simp
  · simp only [mulVec, dotProduct, spinUp_conjTranspose_apply, ite_mul, zero_mul]
    by_cases h : i.pos < (j : ℤ)
    · rw [sum_eq_single ⟨i.pos + 1, Finset.mem_Icc.2 ⟨by simp only [Site.pos] at *; omega, by omega⟩⟩
        (fun x _ hx => if_neg fun hx' => hx (Subtype.ext hx')) (by simp)]
      simp only [Site.pos, if_true, topVec]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (i : ℤ) = (k : ℤ) - j :=
        ⟨((i : ℤ) + j).toNat, by simp only [Site.pos] at *; omega⟩
      have hkj : k < 2 * j := by simp only [Site.pos] at *; omega
      rw [hk, show ((k : ℤ) - j + 1) = (k : ℤ) + 1 - j by ring,
        show ((j : ℤ) + ((k : ℤ) - j)).toNat = k by omega,
        show ((j : ℤ) + ((k : ℤ) + 1 - j)).toNat = k + 1 by omega]
      rw [← Complex.ofReal_mul, show ((j : ℂ) - (((k : ℤ) - j : ℤ) : ℂ)) = ((2 * j - k : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_mul, mul_div_assoc', (ladder_mul_choose j k hkj).2,
        mul_div_assoc]
    · have : i.pos = (j : ℤ) := by simp only [Site.pos] at *; omega
      rw [sum_eq_zero fun x _ => if_neg fun hx' => h (by
        have := Finset.mem_Icc.1 x.2; simp only [Site.pos] at *; omega), this]
      simp

/-- The binomial vector is the top eigenvector. -/
lemma spinX_topVec : spinX j *ᵥ topVec j = (j : ℂ) • topVec j := by
  funext i
  simp only [spinX, smul_mulVec, add_mulVec, Pi.smul_apply, Pi.add_apply,
    (spinUp_mulVec_topVec j i).1, (spinUp_mulVec_topVec j i).2, smul_eq_mul]
  ring

/-- The raising matrix kills the binomial vector. -/
lemma spinPlus_topVec : spinPlus j *ᵥ topVec j = 0 := by
  funext i
  simp only [spinPlus, spinY, smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
    (spinUp_mulVec_topVec j i).1, (spinUp_mulVec_topVec j i).2, smul_eq_mul, spinZ, mulVec_diagonal]
  ring

/-- The binomial vector has length one. -/
lemma topVec_norm : star (topVec j) ⬝ᵥ topVec j = 1 := by
  have h : ∑ i : Site j, (((2 * j).choose ((j : ℤ) + i.pos).toNat : ℕ) : ℂ) = (2 : ℂ) ^ (2 * j) := by
    suffices h' : ∑ i : Site j, (2 * j).choose ((j : ℤ) + i.pos).toNat = 2 ^ (2 * j) by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℂ)) h'
    rw [← Nat.sum_range_choose (2 * j)]
    refine sum_nbij' (fun i : Site j => ((j : ℤ) + i.pos).toNat)
      (fun k => if hk : k ∈ range (2 * j + 1) then
        ⟨(k : ℤ) - j, Finset.mem_Icc.2 ⟨by omega, by simp at hk; omega⟩⟩ else
        ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩)
      (fun i _ => by have := Finset.mem_Icc.1 i.2; simp only [Site.pos, mem_range]; omega)
      (fun _ _ => mem_univ _) (fun i _ => ?_) (fun k hk => ?_) fun i _ => rfl
    · have := Finset.mem_Icc.1 i.2
      rw [dif_pos (by simp only [Site.pos, mem_range]; omega)]
      exact Subtype.ext (by simp only [Site.pos]; omega)
    · rw [dif_pos hk]; simp only [Site.pos]; omega
  simp only [dotProduct, Pi.star_apply, topVec, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  rw [show (fun i : Site j => ((Real.sqrt ((2 * j).choose ((j : ℤ) + i.pos).toNat) / 2 ^ j *
      (Real.sqrt ((2 * j).choose ((j : ℤ) + i.pos).toNat) / 2 ^ j) : ℝ) : ℂ)) =
      fun i => (((2 * j).choose ((j : ℤ) + i.pos).toNat : ℕ) : ℂ) / (2 : ℂ) ^ (2 * j) from
    funext fun i => by
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      push_cast; ring, ← sum_div, h, div_self (by simp)]

/-- The eigenvectors of the first spin matrix. -/
noncomputable def spinVec : ℕ → Site j → ℂ
  | 0 => topVec j
  | k + 1 => ((Real.sqrt (((k : ℝ) + 1) * (2 * j - k)))⁻¹ : ℂ) • spinMinus j *ᵥ spinVec k

/-- The reflection anticommutes with the lowering matrix. -/
lemma siteMat_mul_spinMinus :
    siteMat j (-1) * spinMinus j = -(spinMinus j * siteMat j (-1)) := by
  have hm : ∀ (A : Matrix (Site j) (Site j) ℂ) i l,
      (siteMat j (-1) * A) i l = A (siteAct (-1) i) l := fun A i l => by
    simp [mul_apply, siteMat]
  have hm' : ∀ (A : Matrix (Site j) (Site j) ℂ) i l,
      (A * siteMat j (-1)) i l = A i (siteAct (-1) l) := fun A i l => by
    have : ∀ x : Site j, l = siteAct (-1) x ↔ x = siteAct (-1) l := fun x =>
      ⟨fun h => by rw [h, siteAct_siteAct], fun h => by rw [h, siteAct_siteAct]⟩
    simp [mul_apply, siteMat, this]
  have hp : ∀ x : Site j, (siteAct (-1) x).pos = -x.pos := fun x => by simp [siteAct_pos]
  ext i l
  rw [hm, Matrix.neg_apply, hm']
  simp only [spinMinus, spinZ, spinY, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    diagonal_apply, spinUp_conjTranspose_apply, smul_eq_mul]
  simp only [spinUp, of_apply, hp]
  have e0 : siteAct (-1) i = l ↔ i = siteAct (-1) l :=
    ⟨fun h => by rw [← h, siteAct_siteAct], fun h => by rw [h, siteAct_siteAct]⟩
  have hlad : ∀ a b : ℤ, ladder j (-a) b = ladder j a (-b) := fun a b => by
    rw [← ladder_neg, neg_neg]
  have k1 := hlad i.pos l.pos
  have k2 : ladder j l.pos (-i.pos) = ladder j (-l.pos) i.pos := (hlad l.pos i.pos).symm
  simp only [e0, show (-i.pos = l.pos + 1) ↔ (-l.pos = i.pos + 1) from ⟨by omega, by omega⟩,
    show (l.pos = -i.pos + 1) ↔ (i.pos = -l.pos + 1) from ⟨by omega, by omega⟩, k1, k2]
  rw [ladder_comm j (-l.pos) i.pos]
  split_ifs <;> push_cast <;> ring

/-- The properties of the eigenvectors of the first spin matrix. -/
lemma spinVec_spec : ∀ k ≤ 2 * j,
    spinX j *ᵥ spinVec j k = ((j : ℂ) - k) • spinVec j k ∧
      spinPlus j *ᵥ (spinMinus j *ᵥ spinVec j k) =
        (((k : ℂ) + 1) * (2 * j - k)) • spinVec j k ∧
      star (spinVec j k) ⬝ᵥ spinVec j k = 1 ∧
      siteMat j (-1) *ᵥ spinVec j k = (-1 : ℂ) ^ k • spinVec j k ∧
      ∀ i, (starRingEnd ℂ) (spinVec j k i) = spinVec j k i := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [spinVec, spinX_topVec], ?_, topVec_norm j, ?_, fun i => Complex.conj_ofReal _⟩
    · rw [mulVec_mulVec, spinPlus_mul_spinMinus, add_mulVec, ← mulVec_mulVec, smul_mulVec]
      simp [spinVec, spinPlus_topVec, spinX_topVec, smul_smul]
    · funext i
      have hc : (2 * j).choose ((j : ℤ) + (siteAct (-1) i).pos).toNat =
          (2 * j).choose ((j : ℤ) + i.pos).toNat := by
        have := Finset.mem_Icc.1 i.2
        rw [show ((j : ℤ) + (siteAct (-1) i).pos).toNat = 2 * j - ((j : ℤ) + i.pos).toNat by
          simp only [siteAct_pos, Site.pos, Units.val_neg, Units.val_one] at *; omega,
          Nat.choose_symm (by simp only [Site.pos] at *; omega)]
      simp [siteAct_pos] at hc
      simp [spinVec, mulVec, dotProduct, siteMat, topVec, hc]
  | succ k ih =>
    intro hk
    obtain ⟨hX, hPM, hn, hR, hre⟩ := ih (by omega)
    set c : ℝ := ((k : ℝ) + 1) * (2 * j - k) with hc
    have hc0 : 0 < c := by
      have : ((k : ℝ) + 1) ≤ 2 * j := by exact_mod_cast hk
      rw [hc]; exact mul_pos (by positivity) (by linarith)
    have hcC : (c : ℂ) = ((k : ℂ) + 1) * (2 * j - k) := by rw [hc]; push_cast; ring
    set s : ℂ := ((Real.sqrt c)⁻¹ : ℂ) with hs
    have hss : s * s * (c : ℂ) = 1 := by
      rw [hs, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
        inv_mul_cancel₀ (by exact_mod_cast hc0.ne')]
    have hdef : spinVec j (k + 1) = s • spinMinus j *ᵥ spinVec j k := rfl
    have hsc : (starRingEnd ℂ) s = s := by simp [hs]
    refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
    · rw [hdef, mulVec_smul, mulVec_mulVec, sub_eq_iff_eq_add.1 (spinX_mul_spinMinus j),
        add_mulVec, ← mulVec_mulVec, hX, neg_mulVec, mulVec_smul]
      push_cast
      module
    · rw [mulVec_mulVec, spinPlus_mul_spinMinus, add_mulVec, ← mulVec_mulVec, smul_mulVec,
        show spinX j *ᵥ spinVec j (k + 1) = ((j : ℂ) - (k + 1 : ℕ)) • spinVec j (k + 1) by
          rw [hdef, mulVec_smul, mulVec_mulVec, sub_eq_iff_eq_add.1 (spinX_mul_spinMinus j),
            add_mulVec, ← mulVec_mulVec, hX, neg_mulVec, mulVec_smul]
          push_cast
          module,
        hdef, mulVec_smul, hPM, mulVec_smul, mulVec_smul]
      push_cast
      module
    · rw [hdef, star_smul, smul_dotProduct, dotProduct_smul, star_mulVec, spinMinus_conjTranspose,
        ← dotProduct_mulVec, hPM, dotProduct_smul, hn]
      simp only [smul_eq_mul, Complex.star_def, hsc, mul_one, ← hcC]
      linear_combination hss
    · rw [hdef, mulVec_smul, mulVec_mulVec, siteMat_mul_spinMinus, neg_mulVec, ← mulVec_mulVec, hR,
        mulVec_smul, pow_succ]
      module
    · have hreal : ∀ i l, (starRingEnd ℂ) (spinMinus j i l) = spinMinus j i l := fun i l => by
        simp only [spinMinus, spinZ, spinY, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          diagonal_apply, spinUp_conjTranspose_apply, smul_eq_mul]
        simp only [spinUp, of_apply]
        split_ifs <;> simp [map_ofNat]
      simp [hdef, mulVec, dotProduct, map_sum, hsc, hre, hreal]

end FreeFermion
