/-
The allowed parameters from the lengths of the first column and the first row.
-/
import Canon.KazhdanWenzl.FusionParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transpose
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The allowed parameters

The conclusions of `TubaWenzl.Column` for the first column, and for the transposed parameters
for the first row, put in the form of the classification: for an orthogonal or symplectic group
`q` is `±1` or not a root of unity and `(q, r, d)` is one of the two families; when both the
column and the row stop, `(q, r)` is a parameter pair of a fusion category.

* `TubaWenzl.Param.eq_orth_or_neg`, `TubaWenzl.Param.eq_symp`: the families.
* `TubaWenzl.Param.isFusionParameter_orthogonal` and its two companions.
-/

namespace TubaWenzl

namespace Param

variable {k : Type*} [Field k]

/-- If no quantum integer vanishes, `q` is `±1` or not a root of unity. -/
theorem q_generic (P : Param k) (h : ∀ j : ℕ, 1 ≤ j → P.qz j ≠ 0) :
    P.q = 1 ∨ P.q = -1 ∨ ¬IsOfFinOrder (P.q : k) := by
  refine or_iff_not_imp_left.2 fun h1 => or_iff_not_imp_left.2 fun h2 hf => ?_
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  have e := P.eta_mul_qz n
  rw [zpow_neg, zpow_natCast, he, inv_one, sub_self, mul_eq_zero] at e
  rcases mul_self_eq_one_iff.1 (P.sq_q_of_eta_eq_zero (e.resolve_right (h n hn))) with h' | h'
  · exact h1 (Units.ext h')
  · exact h2 (Units.ext (by rw [h', Units.val_neg, Units.val_one]))

/-- For `N ≥ 1` the number `qz (N - 1)` is the quantum integer of `N - 1`. -/
theorem qz_natCast_sub_one (P : Param k) {N : ℕ} (hN : 1 ≤ N) :
    P.qz ((N : ℤ) - 1) = qInt P.q (N - 1) := by
  rw [← qz_natCast, Nat.cast_sub hN, Nat.cast_one]

variable [CharZero k] {P : Param k}

/-- **An orthogonal column**: `(q, r, d)` is in the family of the orthogonal group, up to
negation when `N` is odd. -/
theorem eq_orth_or_neg {N : ℕ} (C : Column P N) (h2 : P.qz 2 ≠ 0) (h1 : P.shifted 1 ≠ 0)
    (hs : C.side N = 0) :
    (∃ h, P = Param.orth N P.q h) ∨ Odd N ∧ ∃ h, P = (Param.orth N (-P.q) h).neg := by
  have hN : 1 ≤ N := one_le_two.trans C.two_le
  obtain ⟨s, hsgn, hr, hd⟩ := C.orthogonal_bound h2 h1 hs
  rw [qz_natCast_sub_one P hN] at hd
  have hr' : (P.r : k) = s * (P.q : k) ^ (N - 1) := by
    rw [hr, ← zpow_natCast (P.q : k) (N - 1), Nat.cast_sub hN, Nat.cast_one]
  rcases hsgn with rfl | ⟨rfl, ho⟩
  · rw [one_mul] at hd
    refine Or.inl ⟨hd ▸ P.d_ne, Param.eq_of_values rfl (Units.ext ?_) hd⟩
    change (P.r : k) = ((P.q ^ (N - 1) : kˣ) : k)
    rw [hr', one_mul, Units.val_pow_eq_pow_val]
  · have he : Even (N - 1) := Nat.Odd.sub_odd ho odd_one
    have hd' : P.d = 1 + qInt (-P.q) (N - 1) := by
      rw [qInt_neg, he.neg_one_pow, hd]
    refine Or.inr ⟨ho, hd' ▸ P.d_ne, Param.eq_of_values (neg_neg _).symm (Units.ext ?_) hd'⟩
    change (P.r : k) = ((-((-P.q) ^ (N - 1)) : kˣ) : k)
    rw [hr', Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, he.neg_pow]
    ring

/-- **A symplectic column**: `(q, r, d)` is in the family of the symplectic group. -/
theorem eq_symp {N : ℕ} (C : Column P N) (h2 : P.qz 2 ≠ 0) (h1 : P.shifted 1 ≠ 0)
    (ho : C.out N = 0) (hs : C.side N ≠ 0) : ∃ h, P = Param.symp N P.q h := by
  obtain ⟨hr, hd, -⟩ := C.symplectic_bound h2 h1 ho hs
  rw [show 2 * (N : ℤ) + 1 = ((2 * N + 1 : ℕ) : ℤ) by push_cast; rfl] at hr hd
  rw [qz_natCast] at hd
  refine ⟨hd ▸ P.d_ne, Param.eq_of_values rfl (Units.ext ?_) hd⟩
  change (P.r : k) = ((-(P.q ^ (2 * N + 1)) : kˣ) : k)
  rw [hr, zpow_natCast, Units.val_neg, Units.val_pow_eq_pow_val]

/-- An orthogonal column with at least three boxes gives `[y - 1] ≠ 0`. -/
theorem transpose_shifted_one_ne_of_orthogonal {N : ℕ} (C : Column P N) (hN : 3 ≤ N)
    (h2 : P.qz 2 ≠ 0) (h1 : P.shifted 1 ≠ 0) (hs : C.side N = 0) :
    P.transpose.shifted 1 ≠ 0 := by
  obtain ⟨s, hsgn, -, hE⟩ :=
    P.exists_sign_of_shifted_eq_zero (C.shifted_eq_zero_of_orthogonal h2 h1 hs)
  rw [transpose_shifted, hE]
  have h := C.qz_ne_zero h2 h1 (j := N - 2) (by omega) (by omega)
  rw [show -(1 : ℤ) - (1 - N) = ((N - 2 : ℕ) : ℤ) by omega]
  rcases hsgn with rfl | rfl <;> simpa using h

/-- A symplectic column gives `[y - 1] ≠ 0`. -/
theorem transpose_shifted_one_ne_of_symplectic {N : ℕ} (C : Column P N) (h2 : P.qz 2 ≠ 0)
    (h1 : P.shifted 1 ≠ 0) (ho : C.out N = 0) (hs : C.side N ≠ 0) :
    P.transpose.shifted 1 ≠ 0 := by
  obtain ⟨hr, hd, hq⟩ := C.symplectic_bound h2 h1 ho hs
  have := C.two_le
  have h0 : P.shifted (-(2 * (N : ℤ) + 1)) = 0 := by
    rw [shifted, hd, hr, qz_neg, zpow_neg, inv_neg]
    ring
  obtain ⟨s, hsgn, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h0
  rw [transpose_shifted, hE,
    show -(1 : ℤ) - -(2 * N + 1) = ((2 * N : ℕ) : ℤ) by push_cast; ring]
  have h := hq (2 * N) (by omega) (by omega)
  rcases hsgn with rfl | rfl <;> simpa using h

/-- If rows of every length occur, no quantum integer vanishes. -/
theorem qz_ne_zero_of_rows (h2 : P.qz 2 ≠ 0) (h1 : P.transpose.shifted 1 ≠ 0)
    (R : ∀ M, 3 ≤ M → Nonempty (Column P.transpose M)) (j : ℕ) (hj : 1 ≤ j) : P.qz j ≠ 0 := by
  obtain ⟨C⟩ := R (j + 3) (by omega)
  intro h
  refine C.qz_ne_zero (P.qz_transpose_ne h2) h1 hj (by omega) ?_
  rw [transpose_qz, h, mul_zero, neg_zero]

/-! ### Both the column and the row stop -/

/-- A vanishing quantum integer of positive index: `q` is a root of unity other than `±1`. -/
theorem root_of_qz_eq_zero {L : ℕ} (hL : 1 ≤ L) (h : P.qz L = 0) :
    IsOfFinOrder (P.q : k) ∧ (P.q : k) ≠ 1 ∧ (P.q : k) ≠ -1 ∧ P.eta ≠ 0 := by
  have hη : P.eta ≠ 0 := fun h0 => by
    have e := P.qz_of_eta_eq_zero h0 L
    rw [h, eq_comm, mul_eq_zero, Int.cast_natCast, Nat.cast_eq_zero] at e
    exact e.elim (fun hL0 => by omega) (zpow_ne_zero _ P.q.ne_zero)
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨L + L, by omega, ?_⟩, ?_, ?_, hη⟩
  · rw [← zpow_natCast, Nat.cast_add, zpow_add₀ P.q.ne_zero, P.zpow_mul_zpow_of_qz_eq_zero h]
  all_goals
    intro h'
    exact hη (by rw [eta, h']; norm_num)

omit [CharZero k] in
/-- With `q ≠ ±1`, the bounds on the vanishing quantum integers bound the order of `q ^ 2`. -/
theorem le_orderOf {n : ℕ} (hf : IsOfFinOrder (P.q : k)) (hη : P.eta ≠ 0)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → P.qz j ≠ 0) : n < orderOf ((P.q : k) ^ 2) := by
  by_contra hle
  push Not at hle
  have hpos := (hf.pow (n := 2)).orderOf_pos
  refine h _ hpos hle ((mul_eq_zero.1 ?_).resolve_left hη)
  have e := pow_orderOf_eq_one ((P.q : k) ^ 2)
  rw [← pow_mul, two_mul, pow_add] at e
  rw [eta_mul_qz, zpow_neg, zpow_natCast, sub_eq_zero]
  exact eq_inv_of_mul_eq_one_left e

omit [CharZero k] in
/-- For `η ≠ 0` the loop value is `(r - r⁻¹) / (q - q⁻¹) + 1`. -/
theorem loop_formula (hη : P.eta ≠ 0) :
    ((P.r : k) - (P.r : k)⁻¹) / ((P.q : k) - (P.q : k)⁻¹) + 1 = P.d := by
  rw [P.skein, mul_div_cancel_left₀ _ (show (P.q : k) - (P.q : k)⁻¹ ≠ 0 from hη)]
  ring

/-- The length of an orthogonal row in terms of the parameters of the column. -/
theorem shifted_eq_zero_of_orthogonal_row {M : ℕ} (R : Column P.transpose M)
    (h2 : P.qz 2 ≠ 0) (h1 : P.transpose.shifted 1 ≠ 0) (hs : R.side M = 0) :
    P.shifted ((M : ℤ) - 1) = 0 := by
  have h := R.shifted_eq_zero_of_orthogonal (P.qz_transpose_ne h2) h1 hs
  rw [transpose_shifted, neg_sub, mul_eq_zero] at h
  exact h.resolve_left (zpow_ne_zero _ (by norm_num))

/-- The length of a symplectic row in terms of the parameters of the column. -/
theorem shifted_eq_zero_of_symplectic_row {M : ℕ} (R : Column P.transpose M)
    (h2 : P.qz 2 ≠ 0) (h1 : P.transpose.shifted 1 ≠ 0) (ho : R.out M = 0) (hs : R.side M ≠ 0) :
    P.shifted (2 * (M : ℤ) + 1) = 0 := by
  obtain ⟨hr, hd, -⟩ := R.symplectic_bound (P.qz_transpose_ne h2) h1 ho hs
  have h : P.transpose.shifted (-(2 * (M : ℤ) + 1)) = 0 := by
    rw [shifted, hd, hr, qz_neg, zpow_neg, inv_neg]
    ring
  rw [transpose_shifted, neg_neg, mul_eq_zero] at h
  exact h.resolve_left (zpow_ne_zero _ (by norm_num))

/-- A first row that stops the orthogonal way after `M` boxes gives `-r⁻¹ = q ^ (M - 1)`, or its
negative for odd `M`. -/
theorem row_r_orthogonal {M : ℕ} (hM : 1 ≤ M) (R : Column P.transpose M)
    (h2 : P.qz 2 ≠ 0) (h1 : P.transpose.shifted 1 ≠ 0) (hs : R.side M = 0) :
    -(P.r : k)⁻¹ = (P.q : k) ^ (M - 1) ∨ Odd M ∧ -(P.r : k)⁻¹ = -(P.q : k) ^ (M - 1) := by
  obtain ⟨s, hsgn, hr, -⟩ := R.orthogonal_bound (P.qz_transpose_ne h2) h1 hs
  have hr' : (P.r : k) = s * ((-1) ^ (M - 1) * ((P.q : k) ^ (M - 1))⁻¹) := by
    rw [show (P.r : k) = (P.transpose.r : k) from rfl, hr, transpose_zpow,
      show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  rcases hsgn with rfl | ⟨rfl, ho⟩
  · rcases M.even_or_odd with he | ho
    · refine Or.inl ?_
      rw [hr', (Nat.Even.sub_odd hM he odd_one).neg_one_pow]
      simp [inv_neg]
    · refine Or.inr ⟨ho, ?_⟩
      rw [hr', (Nat.Odd.sub_odd ho odd_one).neg_one_pow]
      simp
  · refine Or.inl ?_
    rw [hr', (Nat.Odd.sub_odd ho odd_one).neg_one_pow]
    simp [inv_neg]

/-- A first column that stops the orthogonal way after `N` boxes gives `r = q ^ (N - 1)`, or its
negative for odd `N`. -/
theorem column_r_orthogonal {N : ℕ} (C : Column P N) (h2 : P.qz 2 ≠ 0)
    (h1 : P.shifted 1 ≠ 0) (hs : C.side N = 0) :
    (P.r : k) = (P.q : k) ^ (N - 1) ∨ Odd N ∧ (P.r : k) = -(P.q : k) ^ (N - 1) := by
  obtain ⟨s, hsgn, hr, -⟩ := C.orthogonal_bound h2 h1 hs
  have := C.two_le
  rw [show (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) by omega, zpow_natCast] at hr
  rcases hsgn with rfl | ⟨rfl, ho⟩
  · exact Or.inl (by rw [hr, one_mul])
  · exact Or.inr ⟨ho, by rw [hr, neg_one_mul]⟩

/-- A first row that stops the symplectic way after `M` boxes gives `-r⁻¹ = -q ^ (2 M + 1)`. -/
theorem row_r_symplectic {M : ℕ} (R : Column P.transpose M) (h2 : P.qz 2 ≠ 0)
    (h1 : P.transpose.shifted 1 ≠ 0) (ho : R.out M = 0) (hs : R.side M ≠ 0) :
    -(P.r : k)⁻¹ = -(P.q : k) ^ (2 * M + 1) := by
  obtain ⟨hr, -, -⟩ := R.symplectic_bound (P.qz_transpose_ne h2) h1 ho hs
  rw [show 2 * (M : ℤ) + 1 = ((2 * M + 1 : ℕ) : ℤ) by push_cast; rfl, transpose_zpow,
    zpow_natCast, zpow_natCast, (odd_two_mul_add_one M).neg_one_pow] at hr
  rw [show (P.r : k) = (P.transpose.r : k) from rfl, hr]
  simp

section Fusion

variable {P : Param ℂ}

/-- **Both restrictions of orthogonal type.** -/
theorem isFusionParameter_orthogonal {N M : ℕ} (C : Column P N) (R : Column P.transpose M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (h2 : P.qz 2 ≠ 0) (hC : C.side N = 0) (hR : R.side M = 0) :
    IsFusionParameter (orthogonalLabels N M) P.q P.r ∧ IsOfFinOrder (P.q : ℂ) ∧
      (P.q : ℂ) ≠ 1 ∧ (P.q : ℂ) ≠ -1 ∧
        ∃ n : ℤ, (P.r : ℂ) = (P.q : ℂ) ^ n ∨ (P.r : ℂ) = -(P.q : ℂ) ^ n := by
  have h1 := P.shifted_one_ne R hM h2
  have h1' := transpose_shifted_one_ne_of_orthogonal C hN h2 h1 hC
  obtain ⟨s, hs, -, hE⟩ :=
    P.exists_sign_of_shifted_eq_zero (C.shifted_eq_zero_of_orthogonal h2 h1 hC)
  have hz : P.qz ((N + M - 2 : ℕ) : ℤ) = 0 := by
    have h := shifted_eq_zero_of_orthogonal_row R h2 h1' hR
    rw [hE, show (M : ℤ) - 1 - (1 - N) = ((N + M - 2 : ℕ) : ℤ) by omega] at h
    rcases hs with rfl | rfl <;> simpa using h
  obtain ⟨hf, hq1, hqn1, hη⟩ := root_of_qz_eq_zero (by omega) hz
  have hc := column_r_orthogonal C h2 h1 hC
  refine ⟨⟨orderOf ((P.q : ℂ) ^ 2), N, M, IsPrimitiveRoot.orderOf _,
    (loop_formula hη).symm ▸ P.d_ne, Or.inl ⟨rfl, ⟨by omega, ?_, hc⟩,
      ⟨by omega, ?_, row_r_orthogonal (by omega) R h2 h1' hR⟩⟩⟩, hf, hq1, hqn1,
    ⟨((N - 1 : ℕ) : ℤ), ?_⟩⟩
  · exact (le_orderOf hf hη fun j hj hjN => C.qz_ne_zero h2 h1 hj hjN).le
  · refine (le_orderOf hf hη fun j hj hjM h => ?_).le
    exact R.qz_ne_zero (P.qz_transpose_ne h2) h1' hj hjM
      (by rw [transpose_qz, h, mul_zero, neg_zero])
  · rw [zpow_natCast]
    exact hc.imp id And.right

/-- **Orthogonal restriction of the columns, symplectic of the rows.** -/
theorem isFusionParameter_orthoSymplectic {N M : ℕ} (C : Column P N) (R : Column P.transpose M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (h2 : P.qz 2 ≠ 0) (hC : C.side N = 0)
    (hRo : R.out M = 0) (hR : R.side M ≠ 0) :
    IsFusionParameter (orthoSymplecticLabels N M) P.q P.r ∧ IsOfFinOrder (P.q : ℂ) ∧
      (P.q : ℂ) ≠ 1 ∧ (P.q : ℂ) ≠ -1 ∧
        ∃ n : ℤ, (P.r : ℂ) = (P.q : ℂ) ^ n ∨ (P.r : ℂ) = -(P.q : ℂ) ^ n := by
  have h1 := P.shifted_one_ne R hM h2
  have h1' := transpose_shifted_one_ne_of_orthogonal C hN h2 h1 hC
  obtain ⟨s, hs, -, hE⟩ :=
    P.exists_sign_of_shifted_eq_zero (C.shifted_eq_zero_of_orthogonal h2 h1 hC)
  have hz : P.qz ((N + 2 * M : ℕ) : ℤ) = 0 := by
    have h := shifted_eq_zero_of_symplectic_row R h2 h1' hRo hR
    rw [hE, show 2 * (M : ℤ) + 1 - (1 - N) = ((N + 2 * M : ℕ) : ℤ) by omega] at h
    rcases hs with rfl | rfl <;> simpa using h
  obtain ⟨hf, hq1, hqn1, hη⟩ := root_of_qz_eq_zero (by omega) hz
  have hc := column_r_orthogonal C h2 h1 hC
  obtain ⟨-, -, hqR⟩ := R.symplectic_bound (P.qz_transpose_ne h2) h1' hRo hR
  refine ⟨⟨orderOf ((P.q : ℂ) ^ 2), N, M, IsPrimitiveRoot.orderOf _,
    (loop_formula hη).symm ▸ P.d_ne, Or.inr (Or.inl ⟨rfl, ⟨by omega, ?_, hc⟩,
      ⟨?_, row_r_symplectic R h2 h1' hRo hR⟩⟩)⟩, hf, hq1, hqn1, ⟨((N - 1 : ℕ) : ℤ), ?_⟩⟩
  · exact (le_orderOf hf hη fun j hj hjN => C.qz_ne_zero h2 h1 hj hjN).le
  · refine le_orderOf hf hη fun j hj hjM h => hqR j hj hjM ?_
    rw [transpose_qz, h, mul_zero, neg_zero]
  · rw [zpow_natCast]
    exact hc.imp id And.right

/-- **Both restrictions of symplectic type.** -/
theorem isFusionParameter_symplectic {N M : ℕ} (C : Column P N) (R : Column P.transpose M)
    (hM : 3 ≤ M) (h2 : P.qz 2 ≠ 0) (hCo : C.out N = 0) (hC : C.side N ≠ 0)
    (hRo : R.out M = 0) (hR : R.side M ≠ 0) :
    IsFusionParameter (symplecticLabels N M) P.q P.r ∧ IsOfFinOrder (P.q : ℂ) ∧
      (P.q : ℂ) ≠ 1 ∧ (P.q : ℂ) ≠ -1 ∧
        ∃ n : ℤ, (P.r : ℂ) = (P.q : ℂ) ^ n ∨ (P.r : ℂ) = -(P.q : ℂ) ^ n := by
  have h1 := P.shifted_one_ne R hM h2
  have h1' := transpose_shifted_one_ne_of_symplectic C h2 h1 hCo hC
  obtain ⟨hr, hd, hqC⟩ := C.symplectic_bound h2 h1 hCo hC
  have h0 : P.shifted (-(2 * (N : ℤ) + 1)) = 0 := by
    rw [shifted, hd, hr, qz_neg, zpow_neg, inv_neg]
    ring
  obtain ⟨s, hs, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h0
  have hz : P.qz ((2 * (N + M + 1) : ℕ) : ℤ) = 0 := by
    have h := shifted_eq_zero_of_symplectic_row R h2 h1' hRo hR
    rw [hE, show 2 * (M : ℤ) + 1 - -(2 * N + 1) = ((2 * (N + M + 1) : ℕ) : ℤ) by
      push_cast; ring] at h
    rcases hs with rfl | rfl <;> simpa using h
  obtain ⟨hf, hq1, hqn1, hη⟩ := root_of_qz_eq_zero (by omega) hz
  obtain ⟨-, -, hqR⟩ := R.symplectic_bound (P.qz_transpose_ne h2) h1' hRo hR
  refine ⟨⟨orderOf ((P.q : ℂ) ^ 2), N, M, IsPrimitiveRoot.orderOf _,
    (loop_formula hη).symm ▸ P.d_ne, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨le_orderOf hf hη hqC, ?_⟩,
      ⟨?_, row_r_symplectic R h2 h1' hRo hR⟩⟩))⟩, hf, hq1, hqn1,
    ⟨((2 * N + 1 : ℕ) : ℤ), Or.inr ?_⟩⟩
  · rw [hr, show 2 * (N : ℤ) + 1 = ((2 * N + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  · refine le_orderOf hf hη fun j hj hjM h => hqR j hj hjM ?_
    rw [transpose_qz, h, mul_zero, neg_zero]
  · rw [hr]
    push_cast
    rfl

end Fusion

end Param

end TubaWenzl
