/-
The relations of the matrices of Wenzl's representations.
-/
import Canon.Lemmas.Links.Young.AdmissibleTableau
import Canon.Published.Hecke.WenzlMatrix
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Module

/-!
# The relations of the matrices of Wenzl's representations

For `r > 2` the matrices of the idempotent generators in Wenzl's representations at
`q = e^{±2πi/r}` are idempotent, they commute if their numbers are not neighbours, and neighbours
satisfy the relation `e f e - κ e = f e f - κ f` with `κ = [2]⁻² = 1 / (4 cos² (π/r))`.
-/

namespace Published.Hecke

section Idempotent

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {q κ : K} {e f : A}

/-- An idempotent `e` gives an element `g = q - (1 + q) e` with `g ^ 2 = (q - 1) g + q`. -/
theorem mul_self_of_idempotent (he : e * e = e) :
    (q • 1 - (1 + q) • e) * (q • 1 - (1 + q) • e) =
      (q - 1) • (q • 1 - (1 + q) • e) + algebraMap K A q := by
  simp only [mul_sub, sub_mul, smul_mul_smul_comm, one_mul, mul_one, he,
    Algebra.algebraMap_eq_smul_one]
  module

/-- Two idempotents with the relation of neighbours in the Hecke algebra give two elements with the
braid relation. -/
theorem braid_of_idempotent (hκ : κ * (1 + q) ^ 2 = q) (he : e * e = e) (hf : f * f = f)
    (h : e * f * e - κ • e = f * e * f - κ • f) :
    (q • 1 - (1 + q) • e) * (q • 1 - (1 + q) • f) * (q • 1 - (1 + q) • e) =
      (q • 1 - (1 + q) • f) * (q • 1 - (1 + q) • e) * (q • 1 - (1 + q) • f) := by
  simp only [mul_sub, sub_mul, smul_mul_smul_comm, one_mul, mul_one, he, hf]
  linear_combination (norm := module) (-(1 + q) ^ 3) • h + ((1 + q) * hκ) • (f - e)

/-- Two commuting elements give two commuting elements. -/
theorem comm_of_idempotent (h : e * f = f * e) :
    (q • 1 - (1 + q) • e) * (q • 1 - (1 + q) • f) =
      (q • 1 - (1 + q) • f) * (q • 1 - (1 + q) • e) := by
  simp only [mul_sub, sub_mul, smul_mul_smul_comm, one_mul, mul_one, h]
  module

end Idempotent

open Real Young OrthogonalForm

variable {k r : ℕ} {μ : YoungDiagram} {n : ℕ}

theorem sin_mul_pi_div_ne_zero (hr : 2 < r) {d : ℤ} (hd : ¬ (r : ℤ) ∣ d) :
    sin (d * π / r) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h
  have hr' : (r : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hr', mul_right_comm] at hm
  have h' := mul_right_cancel₀ pi_ne_zero hm
  exact hd ⟨m, by exact_mod_cast (h'.symm.trans (mul_comm _ _))⟩

theorem sin_mul_pi_div_eq_zero (hr : 2 < r) {d : ℤ} (hd : (r : ℤ) ∣ d) :
    sin (d * π / r) = 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hr' : (r : ℝ) ≠ 0 := by positivity
  refine sin_eq_zero_iff.2 ⟨m, ?_⟩
  push_cast
  field_simp

theorem cos_pi_div_pos (hr : 2 < r) : 0 < cos (π / r) := by
  have hr' : (2 : ℝ) < r := by exact_mod_cast hr
  have h : 0 < π / r := by positivity
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], div_lt_div_of_pos_left pi_pos two_pos hr'⟩

/-- The two diagonal coefficients of a block have the sum `1`. -/
theorem wenzlCoefficient_add_neg (hr : 2 < r) {d : ℤ} (hd : ¬ (r : ℤ) ∣ d) :
    wenzlCoefficient r d + wenzlCoefficient r (-d) = 1 := by
  have h := sin_mul_pi_div_ne_zero hr hd
  have hc := (cos_pi_div_pos hr).ne'
  unfold wenzlCoefficient
  have h1 : ((d + 1) * π / r : ℝ) = d * π / r + π / r := by ring
  have h2 : ((((-d : ℤ) : ℝ) + 1) * π / r : ℝ) = -(d * π / r - π / r) := by push_cast; ring
  have h3 : ((-d : ℤ) * π / r : ℝ) = -(d * π / r) := by push_cast; ring
  rw [h1, h2, h3, sin_neg, sin_neg, sin_add, sin_sub]
  field_simp
  ring

/-- The identity of the diagonal coefficients behind the relation of two neighbours. -/
theorem wenzlCoefficient_mul_add (hr : 2 < r) {d e : ℤ} (hd : ¬ (r : ℤ) ∣ d) (he : ¬ (r : ℤ) ∣ e)
    (hde : ¬ (r : ℤ) ∣ d + e) :
    wenzlCoefficient r d * wenzlCoefficient r e +
        wenzlCoefficient r (-d) * wenzlCoefficient r (d + e) =
      1 / (4 * cos (π / r) ^ 2) + wenzlCoefficient r e * wenzlCoefficient r (d + e) := by
  have h := sin_mul_pi_div_ne_zero hr hd
  have h' := sin_mul_pi_div_ne_zero hr he
  have h'' := sin_mul_pi_div_ne_zero hr hde
  have hc := (cos_pi_div_pos hr).ne'
  unfold wenzlCoefficient
  have h1 (d : ℤ) : ((d + 1) * π / r : ℝ) = d * π / r + π / r := by ring
  have h2 : ((-d : ℤ) * π / r : ℝ) = -(d * π / r) := by push_cast; ring
  have h3 : ((d + e : ℤ) * π / r : ℝ) = d * π / r + e * π / r := by push_cast; ring
  rw [h3] at h''
  rw [h1, h1, h1, h1, h2, h3, sin_neg]
  generalize (d * π / r : ℝ) = x at *
  generalize (e * π / r : ℝ) = y at *
  generalize (π / r : ℝ) = z at *
  field_simp
  simp only [sin_add, cos_add, sin_neg, cos_neg]
  linear_combination 4 * sin x * sin y * (sin x * cos y + cos x * sin y) * sin_sq_add_cos_sq z

theorem wenzlCoefficient_nonneg (hr : 2 < r) {d : ℤ} (hd : |d| < r) : 0 ≤ wenzlCoefficient r d := by
  have hr' : (0 : ℝ) < r := by positivity
  have hc := cos_pi_div_pos hr
  have hs {m : ℤ} (h0 : 0 ≤ m) (hm : m ≤ r) : 0 ≤ sin (m * π / r) := by
    have h0 : (0 : ℝ) ≤ m := by exact_mod_cast h0
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hm
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ((div_le_iff₀ hr').2 ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hm pi_pos.le
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  unfold wenzlCoefficient
  rcases le_or_gt 0 d with h | h
  · have := hs (m := d + 1) (by omega) (by omega)
    have := hs h h2.le
    push_cast at *
    positivity
  · have e1 : sin ((d + 1) * π / r) = -sin ((-(d + 1) : ℤ) * π / r) := by
      rw [← sin_neg]; congr 1; push_cast; ring
    have e2 : sin (d * π / r) = -sin ((-d : ℤ) * π / r) := by
      rw [← sin_neg]; congr 1; push_cast; ring
    have h3 := hs (m := -(d + 1)) (by omega) (by omega)
    have h4 := hs (m := -d) (by omega) (by omega)
    rw [e1, e2, mul_neg, neg_div_neg_eq]
    positivity

/-- The off-diagonal entry of a block. -/
theorem wenzlCoefficient_mul_neg (hr : 2 < r) {d : ℤ} (hd : ¬ (r : ℤ) ∣ d) (hd' : |d| < r) :
    √(wenzlCoefficient r d * (1 - wenzlCoefficient r d)) ^ 2 =
      wenzlCoefficient r d * wenzlCoefficient r (-d) := by
  rw [← wenzlCoefficient_add_neg hr hd, add_sub_cancel_left, sq_sqrt]
  exact mul_nonneg (wenzlCoefficient_nonneg hr hd')
    (wenzlCoefficient_nonneg hr (by rwa [abs_neg]))

theorem sqrt_wenzlCoefficient_neg (hr : 2 < r) (d : ℤ) :
    √(wenzlCoefficient r (-d) * (1 - wenzlCoefficient r (-d))) =
      √(wenzlCoefficient r d * (1 - wenzlCoefficient r d)) := by
  by_cases hd : (r : ℤ) ∣ d
  · rw [wenzlCoefficient, wenzlCoefficient, sin_mul_pi_div_eq_zero hr hd,
      sin_mul_pi_div_eq_zero hr (hd.neg_right)]
    simp
  · rw [← wenzlCoefficient_add_neg hr hd]
    ring_nf

theorem sqrt_wenzlCoefficient_eq_zero (hr : 2 < r) {d : ℤ}
    (hd : (r : ℤ) ∣ d - 1 ∨ (r : ℤ) ∣ d + 1) :
    √(wenzlCoefficient r d * (1 - wenzlCoefficient r d)) = 0 := by
  have h (e : ℤ) (he : (r : ℤ) ∣ e + 1) : wenzlCoefficient r e = 0 := by
    have := sin_mul_pi_div_eq_zero hr he
    push_cast at this
    rw [wenzlCoefficient, this, zero_div]
  have hd' : ¬ (r : ℤ) ∣ d := by
    intro h
    rcases hd with hd | hd
    · have := Int.le_of_dvd one_pos ((dvd_sub_right h).1 hd)
      omega
    · have := Int.le_of_dvd one_pos ((dvd_add_right h).1 hd)
      omega
  rcases hd with hd | hd
  · have h0 := h (-d) (by rw [neg_add_eq_sub, ← neg_sub]; exact hd.neg_right)
    rw [← wenzlCoefficient_add_neg hr hd', h0]
    simp
  · rw [h d hd]
    simp

variable (μ n)

/-- The matrices of Wenzl's representations are in orthogonal form. -/
theorem wenzlMatrix_eq (i : Fin (n - 1)) :
    wenzlMatrix k r μ n i = OrthogonalForm.matrix (fun x : μ.cells => content x)
      (wenzlCoefficient r) (fun d => √(wenzlCoefficient r d * (1 - wenzlCoefficient r d)))
      (fun u : AdmissibleTableau k r μ n => u.1.1) i :=
  rfl

theorem admissibleTableau_injective :
    Function.Injective fun u : AdmissibleTableau k r μ n => u.1.1 :=
  Subtype.val_injective.comp Subtype.val_injective

variable {μ n}

theorem not_dvd_difference (hr : 2 < r) (i : Fin (n - 1)) (u : AdmissibleTableau k r μ n) :
    ¬ (r : ℤ) ∣ difference (fun x : μ.cells => content x) i u.1.1 := by
  obtain ⟨h, h'⟩ := u.2.difference_lt hr i
  exact fun hd => h (Int.eq_zero_of_abs_lt_dvd hd h')

/-- The matrices of Wenzl's representations are idempotent. -/
theorem wenzlMatrix_mul_self (hr : 2 < r) (i : Fin (n - 1)) :
    wenzlMatrix k r μ n i * wenzlMatrix k r μ n i = wenzlMatrix k r μ n i := by
  rw [wenzlMatrix_eq]
  exact matrix_mul_self (admissibleTableau_injective μ n) (sqrt_wenzlCoefficient_neg hr)
    (fun _ u hu => sqrt_wenzlCoefficient_eq_zero hr (u.2.dvd_of_exchange_notMem hu)) i
    (fun u => wenzlCoefficient_add_neg hr (not_dvd_difference hr i u))
    fun u => wenzlCoefficient_mul_neg hr (not_dvd_difference hr i u) (u.2.difference_lt hr i).2

/-- The matrices of Wenzl's representations commute if their numbers are not neighbours. -/
theorem wenzlMatrix_comm (hr : 2 < r) {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    wenzlMatrix k r μ n i * wenzlMatrix k r μ n j =
      wenzlMatrix k r μ n j * wenzlMatrix k r μ n i := by
  rw [wenzlMatrix_eq, wenzlMatrix_eq]
  exact matrix_comm (admissibleTableau_injective μ n) (sqrt_wenzlCoefficient_neg hr)
    (fun _ u hu => sqrt_wenzlCoefficient_eq_zero hr (u.2.dvd_of_exchange_notMem hu)) h

/-- The relation of two neighbours among the matrices of Wenzl's representations. -/
theorem wenzlMatrix_braid (hr : 2 < r) {i j : Fin (n - 1)} (h : j.val = i.val + 1) :
    wenzlMatrix k r μ n i * wenzlMatrix k r μ n j * wenzlMatrix k r μ n i -
        (1 / (4 * cos (π / r) ^ 2)) • wenzlMatrix k r μ n i =
      wenzlMatrix k r μ n j * wenzlMatrix k r μ n i * wenzlMatrix k r μ n j -
        (1 / (4 * cos (π / r) ^ 2)) • wenzlMatrix k r μ n j := by
  rw [wenzlMatrix_eq, wenzlMatrix_eq]
  refine matrix_braid (admissibleTableau_injective μ n) (sqrt_wenzlCoefficient_neg hr)
    (fun _ u hu => sqrt_wenzlCoefficient_eq_zero hr (u.2.dvd_of_exchange_notMem hu)) _ h
    (fun i u => wenzlCoefficient_mul_neg hr (not_dvd_difference hr i u)
      (u.2.difference_lt hr i).2) fun u => ?_
  have hi := not_dvd_difference hr i u
  have hj := not_dvd_difference hr j u
  have hij := u.2.not_dvd_add hr h
  refine ⟨wenzlCoefficient_mul_add hr hi hj hij, ?_⟩
  have := wenzlCoefficient_mul_add hr hj hi (by rwa [add_comm])
  rwa [mul_comm (wenzlCoefficient r (difference _ j _)), add_comm (difference _ j _)] at this

/-- Two numbers at the distance `1` or `-1` have the coefficients `1` and `0`. -/
theorem wenzlCoefficient_one (hr : 2 < r) :
    wenzlCoefficient r 1 = 1 ∧ wenzlCoefficient r (-1) = 0 := by
  have h0 : wenzlCoefficient r (-1) = 0 := by simp [wenzlCoefficient]
  have h := wenzlCoefficient_add_neg hr (d := 1) fun h => by
    have := Int.le_of_dvd one_pos h
    omega
  exact ⟨by rwa [h0, add_zero] at h, h0⟩

/-- If `i` and `i + 1` are in the same row of `t`, then the idempotent sends `v_t` to `0`. -/
theorem wenzlMatrix_of_row (i : Fin (n - 1)) (s t : AdmissibleTableau k r μ n)
    (h : (t.1.1.symm ⟨i, by omega⟩).1.1 = (t.1.1.symm ⟨i + 1, by omega⟩).1.1) :
    wenzlMatrix k r μ n i s t = 0 := by
  have h1 : wenzlCoefficient r (-1) = 0 := by simp [wenzlCoefficient]
  have e := difference_of_fst_eq t.1 h
  simp only [OrthogonalForm.difference] at e
  simp [wenzlMatrix, e, h1]

/-- If `i` and `i + 1` are in the same column of `t`, then the idempotent fixes `v_t`. -/
theorem wenzlMatrix_of_column (hr : 2 < r) (i : Fin (n - 1)) (s t : AdmissibleTableau k r μ n)
    (h : (t.1.1.symm ⟨i, by omega⟩).1.2 = (t.1.1.symm ⟨i + 1, by omega⟩).1.2) :
    wenzlMatrix k r μ n i s t = if s = t then 1 else 0 := by
  have e := difference_of_snd_eq t.1 h
  simp only [OrthogonalForm.difference] at e
  simp [wenzlMatrix, e, (wenzlCoefficient_one hr).1]

/-- The matrices are symmetric, so the representations are unitary for the standard inner product.
-/
theorem transpose_wenzlMatrix (hr : 2 < r) (i : Fin (n - 1)) :
    (wenzlMatrix k r μ n i).transpose = wenzlMatrix k r μ n i := by
  ext s t
  rw [Matrix.transpose_apply, wenzlMatrix_eq]
  simp only [matrix]
  by_cases h : t = s
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h' : t.1.1 = exchange i s.1.1
    · rw [if_pos h', if_pos (by rw [h', exchange_exchange]), h',
        difference_exchange, sqrt_wenzlCoefficient_neg hr]
    · rw [if_neg h', if_neg fun e => h' (by rw [e, exchange_exchange])]

/-- The number `κ = [2]⁻²` for `q = e^{±2πi/r}`. -/
theorem inv_sq_mul_sq {q : ℂ} (hr : 2 < r)
    (hq : q = Complex.exp (2 * π * Complex.I / r) ∨ q = Complex.exp (-(2 * π * Complex.I / r))) :
    ((1 / (4 * cos (π / r) ^ 2) : ℝ) : ℂ) * (1 + q) ^ 2 = q := by
  have hc : (cos (π / r) : ℂ) ≠ 0 := by exact_mod_cast (cos_pi_div_pos hr).ne'
  have key (z : ℂ) (hz : (cos (π / r) : ℂ) = Complex.cos z)
      (hq : q = Complex.exp (2 * z * Complex.I)) :
      ((1 / (4 * cos (π / r) ^ 2) : ℝ) : ℂ) * (1 + q) ^ 2 = q := by
    have h1 : 1 + q = 2 * Complex.cos z * Complex.exp (z * Complex.I) := by
      rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add, hq, add_comm]
      congr 2 <;> ring_nf
      simp
    have h2 : q = Complex.exp (z * Complex.I) ^ 2 := by
      rw [hq, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hz] at hc
    rw [h1, mul_pow, ← h2]
    push_cast [hz]
    field_simp
    norm_num
  rcases hq with hq | hq
  · exact key (π / r) (by push_cast; rfl) (by rw [hq]; ring_nf)
  · exact key (-(π / r)) (by rw [Complex.cos_neg]; push_cast; rfl) (by rw [hq]; ring_nf)

/-- The generators in Wenzl's representations satisfy the quadratic relation. -/
theorem wenzlGenerator_mul_self {q : ℂ} (hr : 2 < r) (i : Fin (n - 1)) :
    (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) *
        (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) =
      (q - 1) • (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) +
        algebraMap ℂ _ q :=
  mul_self_of_idempotent <| (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
    (congrArg Complex.ofRealHom.mapMatrix (wenzlMatrix_mul_self hr i))

/-- The generators in Wenzl's representations satisfy the braid relation. -/
theorem wenzlGenerator_braid {q : ℂ} (hr : 2 < r)
    (hq : q = Complex.exp (2 * π * Complex.I / r) ∨ q = Complex.exp (-(2 * π * Complex.I / r)))
    {i j : Fin (n - 1)} (h : j.val = i.val + 1) :
    (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) *
          (q • 1 - (1 + q) • (wenzlMatrix k r μ n j).map Complex.ofReal) *
        (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) =
      (q • 1 - (1 + q) • (wenzlMatrix k r μ n j).map Complex.ofReal) *
          (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) *
        (q • 1 - (1 + q) • (wenzlMatrix k r μ n j).map Complex.ofReal) := by
  have e (i : Fin (n - 1)) := (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
    (congrArg Complex.ofRealHom.mapMatrix (wenzlMatrix_mul_self (k := k) (μ := μ) hr i))
  refine braid_of_idempotent (inv_sq_mul_sq hr hq) (e i) (e j) ?_
  have h := congrArg Complex.ofRealHom.mapMatrix (wenzlMatrix_braid (k := k) (μ := μ) hr h)
  have hs (c : ℝ) (M : Matrix (AdmissibleTableau k r μ n) (AdmissibleTableau k r μ n) ℝ) :
      Complex.ofRealHom.mapMatrix (c • M) = (c : ℂ) • Complex.ofRealHom.mapMatrix M := by
    ext
    simp
  rwa [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hs, hs] at h

/-- The generators in Wenzl's representations commute if their numbers are not neighbours. -/
theorem wenzlGenerator_comm {q : ℂ} (hr : 2 < r) {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) *
        (q • 1 - (1 + q) • (wenzlMatrix k r μ n j).map Complex.ofReal) =
      (q • 1 - (1 + q) • (wenzlMatrix k r μ n j).map Complex.ofReal) *
        (q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal) :=
  comm_of_idempotent <| (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans <|
    (congrArg Complex.ofRealHom.mapMatrix (wenzlMatrix_comm hr h)).trans (map_mul _ _ _)

end Published.Hecke
