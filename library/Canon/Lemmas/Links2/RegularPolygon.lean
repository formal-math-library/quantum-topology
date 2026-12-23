/-
The cones over the edges of a regular polygon tile the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The fan of a regular polygon

The cones from the centre of a regular polygon over its edges tile the plane.  So every complex
number is, in exactly one way, a combination with nonnegative coefficients of the two ends of an
edge.
-/

open Complex Real

namespace Published2.Links.RegularPolygon

variable {n : ℕ}

/-- The corner number `i` of the regular polygon with `n` corners in the unit circle. -/
noncomputable def corner (i : Fin n) : ℂ := exp ((2 * π / n * (i : ℕ) : ℝ) * I)

/-- Nonnegative weights of the corners that vanish outside the two ends of an edge. -/
structure IsEdgeWeight (u : Fin n → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  exists_edge : ∃ i, ∀ k, k ≠ i → k ≠ finRotate n i → u k = 0

theorem exp_eq_corner [NeZero n] (k : ℤ) (i : Fin n) (h : ((i : ℕ) : ℤ) = k % n) :
    exp ((2 * π / n * k : ℝ) * I) = corner i := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨k / n, ?_⟩
  have h1 : (k : ℂ) = (i : ℕ) + n * (k / n : ℤ) := by
    exact_mod_cast h ▸ (Int.emod_add_mul_ediv k n).symm
  push_cast
  rw [h1]
  field_simp

theorem corner_finRotate (i : Fin n) :
    corner (finRotate n i) = exp ((2 * π / n : ℝ) * I) * corner i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [← exp_eq_corner ((i : ℕ) + 1) _ (by simp [Fin.val_add]), corner, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A combination of two neighbouring corners lies in the sector between them. -/
theorem exists_angle {α a b : ℝ} (hα : α ∈ Set.Ioo 0 π) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ r : ℝ, 0 < r ∧ ∃ t ∈ Set.Ico 0 α, (a + b * exp (α * I) : ℂ) = r * exp (t * I) := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_mem_Ioo hα
  set w : ℂ := a + b * exp (α * I) with hw
  have h1 : w.im = b * Real.sin α := by
    simp [hw, Complex.exp_ofReal_mul_I_im]
  have h2 : ‖w‖ * Real.sin (arg w - α) = -(a * Real.sin α) := by
    have h3 : (w * exp (-α * I)).im = -(a * Real.sin α) := by
      have : w * exp (-α * I) = a * exp ((-α : ℝ) * I) + b := by
        rw [hw, add_mul, mul_assoc, ← Complex.exp_add]
        simp
      rw [this, add_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, ofReal_im]
      ring
    rw [← h3]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, im_ofReal_mul]
    rw [show (arg w : ℂ) + -α = ((arg w - α : ℝ) : ℂ) by push_cast; ring, exp_ofReal_mul_I_im]
  have h4 : 0 < ‖w‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [h] at h2
    simp only [norm_zero, zero_mul] at h2
    nlinarith [mul_pos ha hs]
  have h5 : 0 ≤ arg w := arg_nonneg_iff.mpr (h1 ▸ mul_nonneg hb hs.le)
  refine ⟨‖w‖, h4, arg w, ⟨h5, ?_⟩, (norm_mul_exp_arg_mul_I w).symm⟩
  by_contra h
  have h6 : 0 ≤ Real.sin (arg w - α) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [arg_le_pi w, hα.1])
  nlinarith [mul_pos ha hs, mul_nonneg h4.le h6]

/-- The sectors between neighbouring corners do not overlap. -/
theorem eq_of_corner_mul_eq (hn : n ≠ 0) {i j : Fin n} {r s t u : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : t ∈ Set.Ico 0 (2 * π / n)) (hu : u ∈ Set.Ico 0 (2 * π / n))
    (h : corner i * (r * exp (t * I)) = corner j * (s * exp (u * I))) : i = j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hα : 0 < 2 * π / n := by positivity
  have h1 : r = s := by
    have := congrArg norm h
    simpa only [corner, norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_of_nonneg hr.le,
      norm_of_nonneg hs.le, one_mul, mul_one] using this
  subst h1
  have h2 : exp ((2 * π / n * (i : ℕ) + t : ℝ) * I) = exp ((2 * π / n * (j : ℕ) + u : ℝ) * I) := by
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    refine mul_left_cancel₀ hr' ?_
    rw [ofReal_add, add_mul, Complex.exp_add, ofReal_add, add_mul, Complex.exp_add]
    rw [corner, corner] at h
    linear_combination h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have h3 : 2 * π / n * (i : ℕ) + t = 2 * π / n * (j : ℕ) + u + m * (2 * π) := by
    have := congrArg Complex.im hm
    simpa using this
  have h4 : 2 * π / n * (((i : ℕ) : ℤ) - (j : ℕ) - m * n : ℤ) = u - t := by
    push_cast
    field_simp
    field_simp at h3
    linarith
  have h5 : (((i : ℕ) : ℤ) - (j : ℕ) - m * n : ℤ) = 0 := by
    rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one]
    rw [← mul_lt_mul_iff_right₀ hα, mul_one, ← abs_of_pos hα, ← abs_mul, abs_of_pos hα, h4, abs_lt]
    exact ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.1]⟩
  have h6 : (i : ℕ) = (j : ℕ) := by
    have hi := i.isLt
    have hj := j.isLt
    have h7 : ((i : ℕ) : ℤ) % n = ((j : ℕ) : ℤ) % n := by
      rw [show ((i : ℕ) : ℤ) = (j : ℕ) + m * n by linarith, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h7
    exact_mod_cast h7
  exact Fin.ext h6

theorem sum_mul_corner (hn : 2 ≤ n) {u : Fin n → ℝ} {i : Fin n}
    (h : ∀ k, k ≠ i → k ≠ finRotate n i → u k = 0) :
    ∑ k, u k * corner k =
      corner i * (u i + u (finRotate n i) * exp ((2 * π / n : ℝ) * I)) := by
  have hne : i ≠ finRotate n i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp
  rw [Fintype.sum_eq_add i (finRotate n i) hne fun k hk => by rw [h k hk.1 hk.2, ofReal_zero,
    zero_mul], corner_finRotate]
  ring

/-- A nonzero weight has a first corner. -/
theorem IsEdgeWeight.exists_pos {u : Fin n → ℝ} (hu : IsEdgeWeight u) (h0 : u ≠ 0) :
    ∃ i, 0 < u i ∧ ∀ k, k ≠ i → k ≠ finRotate n i → u k = 0 := by
  obtain ⟨i, hi⟩ := hu.exists_edge
  rcases (hu.nonneg i).eq_or_lt with h | h
  · refine ⟨finRotate n i, (hu.nonneg _).lt_of_ne fun h' => h0 (funext fun k => ?_),
      fun k hk _ => ?_⟩
    · by_cases h1 : k = i
      · exact h1 ▸ h.symm
      · by_cases h2 : k = finRotate n i
        · exact h2 ▸ h'.symm
        · exact hi k h1 h2
    · by_cases h1 : k = i
      · exact h1 ▸ h.symm
      · exact hi k h1 hk
  · exact ⟨i, h, hi⟩

/-- Every complex number is a combination of two neighbouring corners with nonnegative coefficients,
in exactly one way. -/
theorem existsUnique_isEdgeWeight (hn : 3 ≤ n) (z : ℂ) :
    ∃! u : Fin n → ℝ, IsEdgeWeight u ∧ ∑ k, u k * corner k = z := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have : NeZero n := ⟨by omega⟩
  have hα : 2 * π / n ∈ Set.Ioo 0 π := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hn', mul_comm π]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_lt_mul_of_pos_right (by linarith) pi_pos
  have hs : 0 < Real.sin (2 * π / n) := Real.sin_pos_of_mem_Ioo hα
  refine existsUnique_of_exists_of_unique ?_ fun u v hu hv => ?_
  · set k : ℤ := ⌊arg z / (2 * π / n)⌋ with hk
    set t : ℝ := arg z - k * (2 * π / n) with ht
    have ht0 : 0 ≤ t := sub_nonneg.mpr ((le_div_iff₀ hα.1).mp (Int.floor_le _))
    have ht1 : t < 2 * π / n := by
      have := (div_lt_iff₀ hα.1).mp (Int.lt_floor_add_one (arg z / (2 * π / n)))
      rw [← hk] at this
      linarith
    have hk0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
    have hk1 : k % n < n := Int.emod_lt_of_pos k (by omega)
    set i : Fin n := ⟨(k % n).toNat, by omega⟩ with hi
    have hne : i ≠ finRotate n i := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp
    have ha : 0 ≤ Real.sin (2 * π / n - t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα.2])
    have hb : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [hα.2])
    let u : Fin n → ℝ := fun j =>
      if j = i then ‖z‖ * Real.sin (2 * π / n - t) / Real.sin (2 * π / n)
      else if j = finRotate n i then ‖z‖ * Real.sin t / Real.sin (2 * π / n) else 0
    have hi' : ∀ j, j ≠ i → j ≠ finRotate n i → u j = 0 := fun j h1 h2 =>
      (if_neg h1).trans (if_neg h2)
    refine ⟨u, ⟨fun j => ?_, i, hi'⟩, ?_⟩
    · simp only [u]
      split_ifs <;> positivity
    · rw [sum_mul_corner (by omega) hi', ← exp_eq_corner k i (by simp [hi, hk0])]
      have h1 : ((‖z‖ * Real.sin (2 * π / n - t) / Real.sin (2 * π / n) : ℝ) +
          (‖z‖ * Real.sin t / Real.sin (2 * π / n) : ℝ) * exp ((2 * π / n : ℝ) * I) : ℂ) =
          ‖z‖ * exp (t * I) := by
        refine Complex.ext ?_ ?_
        · rw [add_re, ofReal_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re,
            exp_ofReal_mul_I_re, Real.sin_sub]
          field_simp
          ring
        · rw [add_im, ofReal_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im,
            exp_ofReal_mul_I_im]
          field_simp
          ring
      simp only [u, if_true, if_neg hne.symm]
      rw [h1, mul_left_comm, ← Complex.exp_add]
      conv_rhs => rw [← norm_mul_exp_arg_mul_I z]
      congr 2
      rw [← add_mul, ht]
      push_cast
      ring
  · have key {w : Fin n → ℝ} (hw : IsEdgeWeight w) (h0 : w ≠ 0) :
        ∃ i, (∀ k, k ≠ i → k ≠ finRotate n i → w k = 0) ∧ ∃ r : ℝ, 0 < r ∧
          ∃ t ∈ Set.Ico 0 (2 * π / n), ∑ k, w k * corner k = corner i * (r * exp (t * I)) := by
      obtain ⟨i, hi, h⟩ := hw.exists_pos h0
      obtain ⟨r, hr, t, ht, e⟩ := exists_angle hα hi (hw.nonneg (finRotate n i))
      exact ⟨i, h, r, hr, t, ht, (sum_mul_corner (by omega) h).trans (congrArg _ e)⟩
    have key0 {w : Fin n → ℝ} (hw : IsEdgeWeight w) (h0 : ∑ k, w k * corner k = 0) : w = 0 := by
      by_contra h
      obtain ⟨i, -, r, hr, t, -, e⟩ := key hw h
      rw [h0] at e
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.mpr hr.ne')
        (Complex.exp_ne_zero _))
        e.symm
    by_cases hz : z = 0
    · rw [key0 hu.1 (hu.2.trans hz), key0 hv.1 (hv.2.trans hz)]
    · obtain ⟨i, hi, r, hr, t, ht, e⟩ := key hu.1 (fun h => hz (by simpa [h] using hu.2.symm))
      obtain ⟨j, hj, s, hs', t', ht', e'⟩ := key hv.1 (fun h => hz (by simpa [h] using hv.2.symm))
      obtain rfl := eq_of_corner_mul_eq (by omega) hr hs' ht ht'
        (e.symm.trans (hu.2.trans (hv.2.symm.trans e')))
      have h1 := (sum_mul_corner (by omega) hi).symm.trans
        (hu.2.trans (hv.2.symm.trans (sum_mul_corner (by omega) hj)))
      have h2 := mul_left_cancel₀ (Complex.exp_ne_zero _) h1
      have h3 : u (finRotate n i) = v (finRotate n i) := by
        have := congrArg Complex.im h2
        rw [add_im, add_im, ofReal_im, ofReal_im, im_ofReal_mul, im_ofReal_mul,
          exp_ofReal_mul_I_im, zero_add, zero_add] at this
        exact mul_right_cancel₀ hs.ne' this
      have h4 : u i = v i := by
        rw [h3] at h2
        exact_mod_cast add_right_cancel h2
      funext k
      by_cases hk : k = i
      · rw [hk, h4]
      · by_cases hk' : k = finRotate n i
        · rw [hk', h3]
        · rw [hi k hk hk', hj k hk hk']

end Published2.Links.RegularPolygon
