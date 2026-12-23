/-
The connections of the representations of quantum `SU(2)` are biunitary.
-/
import Canon.Lemmas.Links2.Paragroup.EssentialPath
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Lemmas.Links2.Paragroup.SixJHalf
import Canon.Published2.Paragroup.SpinConnection

/-!
# The connections of the representations of quantum `SU(2)` are biunitary
-/

open scoped ComplexConjugate
open QuantumGroup.SixJHalf

namespace Published2.Paragroup.SpinConnection

/-- The condition that `V_c` occurs in `V_k ⊗ V_a`. -/
abbrev IsEdge (n k a c : ℕ) : Prop :=
  Even (a + c + k) ∧ a ≤ c + k ∧ c ≤ a + k ∧ k ≤ a + c ∧ a + c + k + 2 ≤ 2 * n

/-- The three labels of an edge from three natural numbers. -/
theorem IsEdge.exists_eq {n k a c : ℕ} (h : IsEdge n k a c) :
    ∃ p q r, k = p + q ∧ a = p + r ∧ c = q + r ∧ p + q + r < n := by
  obtain ⟨⟨s, hs⟩, h1, h2, h3, h4⟩ := h
  exact ⟨s - c, s - a, s - k, by omega, by omega, by omega, by omega⟩

theorem spinWeight_eq (n : ℕ) (i : Fin n) : spinWeight n i = sineInt (n + 1) (i + 1) := by
  rw [spinWeight, sineInt]
  push_cast
  rw [mul_comm]

theorem spinConnection_eq {n : ℕ} {k a b c d : Fin n} (u : Fin ((spinSquare n k).upper.adj a b))
    (l : (spinSquare n k).Edge a c) (r : (spinSquare n k).Edge b d)
    (m : Fin ((spinSquare n k).lower.adj c d)) :
    spinConnection n k u l r m = (cell (n + 1) k a b c d : ℂ) := by
  rw [spinConnection, cell, spinWeight_eq, spinWeight_eq]

/-- A sum over the neighbours of a vertex of `A_n`. -/
theorem sum_adj {R : Type*} [Semiring R] {n : ℕ} (a : Fin n) (g : ℕ → R) :
    ∑ b : Fin n, ((dynkinPath n).adj a b : R) * g b =
      (if a.val + 1 < n then g (a + 1) else 0) + if 0 < a.val then g (a - 1) else 0 := by
  have h (b : ℕ) : ((if a.val + 1 = b ∨ b + 1 = a.val then 1 else 0 : ℕ) : R) * g b =
      (if a.val + 1 = b then g b else 0) +
        if a.val - 1 = b then if 0 < a.val then g b else 0 else 0 := by
    by_cases h1 : a.val + 1 = b
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (show a.val - 1 ≠ b by omega)]
      simp
    · by_cases h2 : b + 1 = a.val
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos (show a.val - 1 = b by omega),
          if_pos (show 0 < a.val by omega)]
        simp
      · rw [if_neg (by tauto), if_neg h1]
        by_cases h3 : a.val - 1 = b
        · rw [if_pos h3, if_neg (show ¬ 0 < a.val by omega)]
          simp
        · rw [if_neg h3]
          simp
  refine (Fin.sum_univ_eq_sum_range (fun b =>
    ((if a.val + 1 = b ∨ b + 1 = a.val then 1 else 0 : ℕ) : R) * g b) n).trans ?_
  rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  rw [if_pos (show a.val - 1 < n by omega)]

/-- An edge from three natural numbers. -/
theorem isEdge_of_eq {n k a c p q r : ℕ} (hk : k = p + q) (ha : a = p + r) (hc : c = q + r)
    (h : p + q + r < n) : IsEdge n k a c :=
  ⟨⟨p + q + r, by omega⟩, by omega, by omega, by omega, by omega⟩

theorem sineInt_self (N : ℕ) : sineInt N N = 0 := by
  rcases eq_or_ne N 0 with rfl | h
  · simp [sineInt]
  · rw [sineInt, mul_div_assoc, div_self (Nat.cast_ne_zero.2 h), mul_one, Real.sin_pi, zero_div]

theorem sineInt_zero (N : ℕ) : sineInt N 0 = 0 := by
  simp [sineInt]

theorem sq_sign_mul_sqrt (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((-1) ^ s * √x) * ((-1) ^ s * √x) = x := by
  rw [mul_mul_mul_comm, ← mul_pow, Real.mul_self_sqrt hx]
  norm_num

variable {n p q r : ℕ}

/-- The term of the right neighbour in a sum over the neighbours of `a`. -/
noncomputable def upTerm (n k a c c' d : ℕ) : ℝ :=
  if a + 1 < n then (if IsEdge n k (a + 1) d then 1 else 0) *
    (cell (n + 1) k a (a + 1) c d * cell (n + 1) k a (a + 1) c' d) else 0

/-- The term of the left neighbour. -/
noncomputable def downTerm (n k a c c' d : ℕ) : ℝ :=
  if 0 < a then (if IsEdge n k (a - 1) d then 1 else 0) *
    (cell (n + 1) k a (a - 1) c d * cell (n + 1) k a (a - 1) c' d) else 0

theorem upTerm_eq {k a c c' d : ℕ} (h : IsEdge n k (a + 1) d) (ha : a + 1 < n) :
    upTerm n k a c c' d = cell (n + 1) k a (a + 1) c d * cell (n + 1) k a (a + 1) c' d := by
  rw [upTerm, if_pos ha, if_pos h, one_mul]

theorem upTerm_eq_zero {k a c c' d : ℕ} (h : ¬ IsEdge n k (a + 1) d) : upTerm n k a c c' d = 0 := by
  rw [upTerm, if_neg h, zero_mul, ite_self]

theorem downTerm_eq {k a c c' d : ℕ} (h : IsEdge n k a d) : downTerm n k (a + 1) c c' d =
    cell (n + 1) k (a + 1) a c d * cell (n + 1) k (a + 1) a c' d := by
  rw [downTerm, if_pos a.succ_pos, Nat.add_sub_cancel, if_pos h, one_mul]

theorem downTerm_eq_zero {k a c c' d : ℕ} (h : a = 0 ∨ ¬ IsEdge n k (a - 1) d) :
    downTerm n k a c c' d = 0 := by
  rcases h with rfl | h
  · exact if_neg (lt_irrefl 0)
  · rw [downTerm, if_neg h, zero_mul, ite_self]

/-- The square of a row, when the lower label grows. -/
theorem row_grow (h : p + q + r < n) (h' : q + r + 1 < n) :
    upTerm n (p + q) (p + r) (q + r) (q + r) (q + r + 1) +
      downTerm n (p + q) (p + r) (q + r) (q + r) (q + r + 1) = 1 := by
  have g1 := sineInt_pos (N := n + 1) (m := p + r + 1) (by omega) (by omega)
  have g2 := sineInt_pos (N := n + 1) (m := q + r + 2) (by omega) (by omega)
  have g3 := sineInt_pos (N := n + 1) (m := r + 1) (by omega) (by omega)
  have g4 := sineInt_pos (N := n + 1) (m := q + 1) (by omega) (by omega)
  have h1 : upTerm n (p + q) (p + r) (q + r) (q + r) (q + r + 1) =
      sineInt (n + 1) (r + 1) * sineInt (n + 1) (p + q + r + 2) /
        (sineInt (n + 1) (p + r + 1) * sineInt (n + 1) (q + r + 2)) := by
    by_cases h1 : p + q + r + 1 < n
    · have g5 := sineInt_pos (N := n + 1) (m := p + q + r + 2) (by omega) (by omega)
      rw [upTerm_eq (isEdge_of_eq (p := p) (q := q) (r := r + 1) rfl (by omega) (by omega)
        (by omega)) (by omega), cell_up_up (by omega), sq_sign_mul_sqrt]
      positivity
    · have h2 : p + q + r + 2 = n + 1 := by omega
      rw [h2, sineInt_self, mul_zero, zero_div, upTerm_eq_zero]
      rintro ⟨-, -, -, -, h3⟩
      omega
  have h2 : downTerm n (p + q) (p + r) (q + r) (q + r) (q + r + 1) =
      sineInt (n + 1) p * sineInt (n + 1) (q + 1) /
        (sineInt (n + 1) (p + r + 1) * sineInt (n + 1) (q + r + 2)) := by
    cases p with
    | zero =>
      rw [sineInt_zero, zero_mul, zero_div, downTerm_eq_zero]
      refine Or.inr ?_
      rintro ⟨-, -, h3, -, -⟩
      omega
    | succ p =>
      have g5 := sineInt_pos (N := n + 1) (m := p + 1) (by omega) (by omega)
      have e1 : p + 1 + q = p + q + 1 := by omega
      have e2 : p + 1 + r = p + r + 1 := by omega
      have he : IsEdge n (p + q + 1) (p + r) (q + r + 1) :=
        isEdge_of_eq (p := p) (q := q + 1) (r := r) rfl rfl (by omega) (by omega)
      rw [e1, e2, downTerm_eq he, cell_down_up (by omega), sq_sign_mul_sqrt]
      rw [e2] at g1
      positivity
  rw [h1, h2, ← add_div, div_eq_one_iff_eq (by positivity)]
  have := sineInt_mul_add (n + 1) p (q + 1) (r + 1)
  have e1 : p + (q + 1) + (r + 1) = p + q + r + 2 := by omega
  have e2 : q + 1 + (r + 1) = q + r + 2 := by omega
  rw [e1, e2] at this
  exact this

/-- The square of a row, when the lower label falls. -/
theorem row_fall (h : p + q + r < n) {d : ℕ} (hd : q + r = d + 1) :
    upTerm n (p + q) (p + r) (q + r) (q + r) d +
      downTerm n (p + q) (p + r) (q + r) (q + r) d = 1 := by
  have g1 := sineInt_pos (N := n + 1) (m := p + r + 1) (by omega) (by omega)
  have g2 := sineInt_pos (N := n + 1) (m := q + r) (by omega) (by omega)
  have g3 := sineInt_pos (N := n + 1) (m := p + 1) (by omega) (by omega)
  have g4 := sineInt_pos (N := n + 1) (m := p + q + r + 1) (by omega) (by omega)
  have h1 : upTerm n (p + q) (p + r) (q + r) (q + r) d =
      sineInt (n + 1) (p + 1) * sineInt (n + 1) q /
        (sineInt (n + 1) (p + r + 1) * sineInt (n + 1) (q + r)) := by
    cases q with
    | zero =>
      rw [sineInt_zero, mul_zero, zero_div, upTerm_eq_zero]
      rintro ⟨-, h3, -, -, -⟩
      omega
    | succ q =>
      obtain rfl : d = q + r := by omega
      have g5 := sineInt_pos (N := n + 1) (m := q + 1) (by omega) (by omega)
      have e1 : p + (q + 1) = p + q + 1 := by omega
      have e2 : q + 1 + r = q + r + 1 := by omega
      have he : IsEdge n (p + q + 1) (p + r + 1) (q + r) :=
        isEdge_of_eq (p := p + 1) (q := q) (r := r) (by omega) (by omega) rfl (by omega)
      rw [e1, e2, upTerm_eq he (by omega), cell_up_down (by omega), sq_sign_mul_sqrt]
      rw [e2] at g2
      positivity
  have h2 : downTerm n (p + q) (p + r) (q + r) (q + r) d =
      sineInt (n + 1) r * sineInt (n + 1) (p + q + r + 1) /
        (sineInt (n + 1) (p + r + 1) * sineInt (n + 1) (q + r)) := by
    cases r with
    | zero =>
      rw [sineInt_zero, zero_mul, zero_div, downTerm_eq_zero]
      rw [or_iff_not_imp_left]
      rintro h0 ⟨-, -, -, h3, -⟩
      omega
    | succ r =>
      obtain rfl : d = q + r := by omega
      have g5 := sineInt_pos (N := n + 1) (m := r + 1) (by omega) (by omega)
      have he : IsEdge n (p + q) (p + r) (q + r) :=
        isEdge_of_eq (p := p) (q := q) (r := r) rfl rfl rfl (by omega)
      have e1 : p + (r + 1) = p + r + 1 := by omega
      have e2 : q + (r + 1) = q + r + 1 := by omega
      have e3 : p + q + (r + 1) + 1 = p + q + r + 2 := by omega
      rw [e1, e2, e3, downTerm_eq he, cell_down_down (by omega), sq_sign_mul_sqrt]
      rw [e1] at g1
      rw [e2] at g2
      rw [e3] at g4
      positivity
  rw [h1, h2, ← add_div, div_eq_one_iff_eq (by positivity), add_comm]
  have := sineInt_mul_add (n + 1) (p + 1) q r
  have e1 : p + 1 + q + r = p + q + r + 1 := by omega
  have e2 : p + 1 + r = p + r + 1 := by omega
  rw [e1, e2] at this
  exact this

/-- Different rows are orthogonal. -/
theorem row_ne (h : p + q + r + 2 < n) :
    upTerm n (p + q + 1) (p + r + 1) (q + r) (q + r + 1 + 1) (q + r + 1) +
      downTerm n (p + q + 1) (p + r + 1) (q + r) (q + r + 1 + 1) (q + r + 1) = 0 := by
  have he : IsEdge n (p + q + 1) (p + r + 1 + 1) (q + r + 1) :=
    isEdge_of_eq (p := p + 1) (q := q) (r := r + 1) (by omega) (by omega) rfl (by omega)
  have he' : IsEdge n (p + q + 1) (p + r) (q + r + 1) :=
    isEdge_of_eq (p := p) (q := q + 1) (r := r) rfl rfl (by omega) (by omega)
  rw [upTerm_eq he (by omega), downTerm_eq he']
  have h1 := cell_up_up (N := n + 1) (p := p + 1) (q := q) (r := r) (by omega)
  have h2 := cell_up_down (N := n + 1) (p := p) (q := q) (r := r + 1) (by omega)
  have h3 := cell_down_up (N := n + 1) (p := p) (q := q) (r := r) (by omega)
  have h4 := cell_down_down (N := n + 1) (p := p) (q := q + 1) (r := r) (by omega)
  have e1 : p + 1 + q = p + q + 1 := by omega
  have e2 : p + 1 + r = p + r + 1 := by omega
  have e3 : p + (r + 1) = p + r + 1 := by omega
  have e4 : q + (r + 1) = q + r + 1 := by omega
  have e5 : q + 1 + r = q + r + 1 := by omega
  have e6 : p + (q + 1) = p + q + 1 := by omega
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e5, e6] at h4
  rw [h1, h2, h3, h4, show p + q + 1 + r + 1 = p + q + r + 1 + 1 by omega,
    show p + q + (r + 1) + 1 = p + q + r + 1 + 1 by omega]
  ring

theorem upTerm_comm (k a c c' d : ℕ) : upTerm n k a c' c d = upTerm n k a c c' d := by
  rw [upTerm, upTerm, mul_comm (cell _ _ _ _ c' _)]

theorem downTerm_comm (k a c c' d : ℕ) : downTerm n k a c' c d = downTerm n k a c c' d := by
  rw [downTerm, downTerm, mul_comm (cell _ _ _ _ c' _)]

/-- The products of the rows. -/
theorem row_mul_row {k a c c' d : ℕ} (hd : d < n) (hc : IsEdge n k a c) (hc' : IsEdge n k a c')
    (h : c + 1 = d ∨ d + 1 = c) (h' : c' + 1 = d ∨ d + 1 = c') :
    upTerm n k a c c' d + downTerm n k a c c' d = if c = c' then 1 else 0 := by
  have key : ∀ {c c' : ℕ}, IsEdge n k a c → IsEdge n k a c' → c + 1 = d → d + 1 = c' →
      upTerm n k a c c' d + downTerm n k a c c' d = 0 := by
    rintro c c' hc hc' rfl rfl
    obtain ⟨p, q, r, rfl, rfl, rfl, h2⟩ := hc.exists_eq
    obtain ⟨-, -, h3, -, h4⟩ := hc'
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    have := row_ne (n := n) (p := p) (q := q) (r := r) (by omega)
    rwa [show p.succ + q = p + q + 1 by omega, show p.succ + r = p + r + 1 by omega]
  by_cases hcc : c = c'
  · subst hcc
    rw [if_pos rfl]
    obtain ⟨p, q, r, rfl, rfl, rfl, h2⟩ := hc.exists_eq
    rcases h with rfl | h
    · exact row_grow h2 hd
    · exact row_fall h2 h.symm
  · rw [if_neg hcc]
    rcases h with h | h
    · exact key hc hc' h (by omega)
    · rw [upTerm_comm, downTerm_comm]
      exact key hc' hc (by omega) h

/-- The fusion rules with the object `V_1`. -/
theorem fusion {R : Type*} [Semiring R] {n k a c : ℕ} (hk : k + 2 < n) (ha : a < n) (hc : c < n) :
    (if a + 1 < n then (if IsEdge n (k + 1) (a + 1) c then 1 else 0) else 0) +
      (if 0 < a then (if IsEdge n (k + 1) (a - 1) c then 1 else 0) else 0) =
    (if IsEdge n (k + 2) a c then 1 else 0) + (if IsEdge n k a c then (1 : R) else 0) := by
  simp only [IsEdge, Nat.even_iff]
  split_ifs <;> first | omega | simp

theorem isEdge_zero {a c : ℕ} (ha : a < n) : IsEdge n 0 a c ↔ a = c := by
  rw [IsEdge, Nat.even_iff]
  omega

theorem isEdge_one {a c : ℕ} (ha : a < n) (hc : c < n) :
    IsEdge n 1 a c ↔ a + 1 = c ∨ c + 1 = a := by
  rw [IsEdge, Nat.even_iff]
  omega

open Polynomial in
/-- The multiplicity of `V_c` in `V_k ⊗ V_a`. -/
theorem aeval_eq (k : ℕ) : k < n → ∀ a c : Fin n,
    aeval (Matrix.of fun v w => ((dynkinPath n).adj v w : ℤ)) (Chebyshev.S ℤ k) a c =
      if IsEdge n k a c then 1 else 0 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _ a c
    simp [Matrix.one_apply, isEdge_zero a.isLt, Fin.ext_iff]
  | one =>
    intro _ a c
    simp [dynkinPath, isEdge_one a.isLt c.isLt]
  | more k ih ih' =>
    intro hk a c
    have h := sum_adj a fun b => if IsEdge n (k + 1) b c then (1 : ℤ) else 0
    rw [fusion hk a.isLt c.isLt] at h
    rw [Nat.cast_add, Nat.cast_two, Chebyshev.S_add_two, map_sub, map_mul, aeval_X,
      Matrix.sub_apply, Matrix.mul_apply, ih (by omega), sub_eq_iff_eq_add, ← h]
    exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (ih' (by omega) b c)

theorem IsEdge.symm {k a c : ℕ} (h : IsEdge n k a c) : IsEdge n k c a := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨by rwa [add_comm c a], by omega, by omega, by omega, by omega⟩

theorem card_edge (k a c : Fin n) :
    Fintype.card ((spinSquare n k).Edge a c) = if IsEdge n k a c then 1 else 0 := by
  have h : IsEdge n a k c ↔ IsEdge n k a c := by
    rw [IsEdge, IsEdge, Nat.even_iff, Nat.even_iff]
    omega
  obtain ⟨-, hμ, hβ, -⟩ := isDynkinWeight_spinWeight k
  refine (Fintype.card_fin _).trans (Nat.cast_injective (R := ℤ) ?_)
  rw [EssentialPath.finrank_eq_aeval hμ hβ
    (fun _ hj => (EssentialPath.eval_two_mul_cos_pos hj).ne') a.isLt.le, aeval_eq a a.isLt k c,
    if_congr h rfl rfl]
  split_ifs <;> rfl

theorem isEdge_of_card {k a c : Fin n} (h : Fintype.card ((spinSquare n k).Edge a c) ≠ 0) :
    IsEdge n k a c :=
  by_contra fun h' => h ((card_edge k a c).trans (if_neg h'))

theorem isEdge_of_edge {n : ℕ} {k a c : Fin n} (l : (spinSquare n k).Edge a c) : IsEdge n k a c :=
  isEdge_of_card (Fintype.card_pos_iff.2 ⟨l⟩).ne'

theorem adj_of_ne_zero {c d : Fin n} (h : (dynkinPath n).adj c d ≠ 0) :
    c.val + 1 = d ∨ d.val + 1 = c :=
  by_contra fun h' => h (if_neg h')

/-- The four graphs have no multiple edges. -/
theorem isSimple (n : ℕ) (k : Fin n) : (spinSquare n k).IsSimple where
  upper a b := by
    change (if _ then 1 else 0) ≤ 1
    split_ifs <;> norm_num
  lower a b := by
    change (if _ then 1 else 0) ≤ 1
    split_ifs <;> norm_num
  vertical a c := by
    rw [card_edge]
    split_ifs <;> norm_num

/-- The rows of the blocks are orthonormal. -/
theorem sum_row {k a c c' d : Fin n} (hc : IsEdge n k a c) (hc' : IsEdge n k a c')
    (h : c.val + 1 = d ∨ d.val + 1 = c) (h' : c'.val + 1 = d ∨ d.val + 1 = c') :
    ∑ b : Fin n, ((dynkinPath n).adj a b * Fintype.card ((spinSquare n k).Edge b d) : ℂ) *
      (cell (n + 1) k a b c d * cell (n + 1) k a b c' d : ℂ) = if c = c' then 1 else 0 := by
  have key := sum_adj a fun b => (if IsEdge n k b d then 1 else 0) *
    (cell (n + 1) k a b c d * cell (n + 1) k a b c' d)
  have h1 := key.trans (row_mul_row d.isLt hc hc' h h')
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) h1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at h2
  rw [show (if c = c' then (1 : ℂ) else 0) = ((if c.val = c'.val then 1 else 0 : ℝ) : ℂ) by
    simp only [Fin.ext_iff]; split_ifs <;> simp, ← h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [card_edge, mul_assoc]
  congr 2
  split_ifs <;> simp

/-- The connections of quantum `SU(2)` are biunitary. -/
theorem isBiunitary (n : ℕ) (k : Fin n) : (spinConnection n k).IsBiunitary := by
  refine FourGraphs.isBiunitary_of_corners (isSimple n k) _
    (fun a b c d => (cell (n + 1) k a b c d : ℂ)) (fun a b c d u l r m => spinConnection_eq u l r m)
    ?_ ?_ ?_
  · intro a d c c' h h'
    simp only [Complex.conj_ofReal]
    exact sum_row (isEdge_of_card (left_ne_zero_of_mul h)) (isEdge_of_card (left_ne_zero_of_mul h'))
      (adj_of_ne_zero (right_ne_zero_of_mul h)) (adj_of_ne_zero (right_ne_zero_of_mul h'))
  · intro a d b b' h h'
    have := sum_row (isEdge_of_card (right_ne_zero_of_mul h)).symm
      (isEdge_of_card (right_ne_zero_of_mul h')).symm
      (adj_of_ne_zero (left_ne_zero_of_mul h)).symm (adj_of_ne_zero (left_ne_zero_of_mul h')).symm
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : (dynkinPath n).adj d c = (dynkinPath n).adj c d := (dynkinPath n).adj_comm d c
    have h2 : Fintype.card ((spinSquare n k).Edge c a) =
        Fintype.card ((spinSquare n k).Edge a c) := by
      rw [card_edge, card_edge]
      exact if_congr ⟨IsEdge.symm, IsEdge.symm⟩ rfl rfl
    simp only [Complex.conj_ofReal]
    rw [cell_turn _ _ a b c d, cell_turn _ _ a b' c d, h1, h2, mul_comm (Fintype.card _ : ℂ)]
    rfl
  · intro a b c d _
    have h1 := spinWeight_pos n a
    have h2 := spinWeight_pos n b
    have h3 := spinWeight_pos n c
    have h4 := spinWeight_pos n d
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    change _ = √(spinWeight n a * spinWeight n d / (spinWeight n b * spinWeight n c)) * _
    rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
    simp only [spinWeight_eq]
    exact cell_mirror (n + 1) k a b c d

/-- The weights of the neighbours of a vertex of `A_n`. -/
theorem sum_adj_sineInt {n : ℕ} (hn : 1 < n) (a : Fin n) :
    ∑ b : Fin n, ((dynkinPath n).adj a b : ℝ) * sineInt (n + 1) (b + 1) =
      sineInt (n + 1) 2 * sineInt (n + 1) (a + 1) := by
  rw [sum_adj a fun b => sineInt (n + 1) (b + 1)]
  have h1 : (if a.val + 1 < n then sineInt (n + 1) (a + 1 + 1) else 0) =
      sineInt (n + 1) (a + 2) := by
    split_ifs with h
    · rfl
    · rw [show a.val + 2 = n + 1 by omega, sineInt_self]
  have h2 : (if 0 < a.val then sineInt (n + 1) (a - 1 + 1) else 0) = sineInt (n + 1) a := by
    split_ifs with h
    · rw [Nat.sub_add_cancel h]
    · rw [Nat.eq_zero_of_not_pos h, sineInt_zero]
  have h3 := sineInt_mul_add (n + 1) a 1 1
  rw [sineInt_one (by omega), one_mul, mul_one] at h3
  rw [h1, h2, mul_comm]
  exact h3

theorem sum_edge {n : ℕ} (hn : 1 < n) (k : ℕ) : k < n → ∀ a : Fin n,
    ∑ c : Fin n, (if IsEdge n k a c then 1 else 0) * sineInt (n + 1) (c + 1) =
      sineInt (n + 1) (k + 1) * sineInt (n + 1) (a + 1) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _ a
    have h (c : Fin n) : IsEdge n 0 a c ↔ a = c := by
      rw [Fin.ext_iff, IsEdge, Nat.even_iff]
      omega
    simp [h, sineInt_one (show 1 < n + 1 by omega)]
  | one =>
    intro _ a
    rw [← sum_adj_sineInt hn]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h : IsEdge n 1 a c ↔ a.val + 1 = c ∨ c.val + 1 = a := by
      rw [IsEdge, Nat.even_iff]
      omega
    simp [dynkinPath, h]
  | more k ih ih' =>
    intro hk a
    have h1 := ih (by omega) a
    have h2 := ih' (by omega)
    have h3 := sineInt_mul_add (n + 1) (k + 1) 1 1
    rw [sineInt_one (by omega), one_mul, mul_one] at h3
    have h4 := sum_adj a fun b => ∑ c : Fin n, (if IsEdge n (k + 1) b c then 1 else 0) *
      sineInt (n + 1) (c + 1)
    have h5 : (if a.val + 1 < n then ∑ c : Fin n, (if IsEdge n (k + 1) (a + 1) c then 1 else 0) *
          sineInt (n + 1) (c + 1) else 0) +
        (if 0 < a.val then ∑ c : Fin n, (if IsEdge n (k + 1) (a - 1) c then 1 else 0) *
          sineInt (n + 1) (c + 1) else 0) =
        ∑ c : Fin n, (if IsEdge n (k + 2) a c then 1 else 0) * sineInt (n + 1) (c + 1) +
        ∑ c : Fin n, (if IsEdge n k a c then 1 else 0) * sineInt (n + 1) (c + 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) =>
        ((add_mul _ _ _).symm.trans (congrArg (· * _) (fusion hk a.isLt c.isLt).symm))]
      split_ifs <;> simp [add_mul, Finset.sum_add_distrib]
    simp only [h2, mul_left_comm _ (sineInt (n + 1) (k + 1 + 1)), ← Finset.mul_sum,
      sum_adj_sineInt hn] at h4
    rw [h5, h1] at h4
    linear_combination -h4 - sineInt (n + 1) (a + 1) * h3

/-- The weights satisfy the Perron–Frobenius condition. -/
theorem isPerronFrobenius (hn : 1 < n) (k : Fin n) :
    (spinSquare n k).IsPerronFrobenius (sineInt (n + 1) 2) (spinWeight n k) := by
  have h : (dynkinPath n).IsPerronFrobenius (sineInt (n + 1) 2) (spinWeight n) := by
    refine ⟨sineInt_pos two_pos (by omega), spinWeight_pos n, fun a => ?_⟩
    simp only [spinWeight_eq]
    exact sum_adj_sineInt hn a
  have h' (a : Fin n) : ∑ c, Fintype.card ((spinSquare n k).Edge a c) * spinWeight n c =
      spinWeight n k * spinWeight n a := by
    simp only [spinWeight_eq, card_edge]
    rw [← sum_edge hn k k.isLt]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  refine ⟨h, h, h', fun a => (Finset.sum_congr rfl fun c _ => ?_).trans (h' a)⟩
  rw [card_edge, card_edge, if_congr ⟨IsEdge.symm, IsEdge.symm⟩ rfl rfl]
  rfl

/-- The absolute value of a diagonal entry of the Temperley–Lieb connection. -/
theorem norm_add_inv_mul {ε : Circle} {θ t : ℝ} (hε : (ε : ℂ) ^ 2 = -Complex.exp (θ * Complex.I)) :
    ‖(ε : ℂ) + (ε : ℂ)⁻¹ * t‖ ^ 2 = t ^ 2 - 2 * Real.cos θ * t + 1 := by
  have h : (ε : ℂ) + (ε : ℂ)⁻¹ * t = (ε : ℂ)⁻¹ * (t - Complex.exp (θ * Complex.I)) := by
    have h0 : (ε : ℂ) ≠ 0 := ε.coe_ne_zero
    rw [sub_eq_add_neg, ← hε]
    field_simp
    ring
  rw [h, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem two_mul_cos {N : ℕ} (h : 1 < N) : 2 * Real.cos (Real.pi / N) = sineInt N 2 := by
  have h2 : Real.sin (Real.pi / N) ≠ 0 := by
    have h1 := sineInt_one h
    rw [sineInt] at h1
    intro h0
    simp [h0] at h1
  rw [sineInt, Nat.cast_ofNat, eq_div_iff h2, mul_comm Real.pi, mul_div_assoc, Real.sin_two_mul]
  ring

/-- The absolute values of the Temperley–Lieb connection at a path that goes back along its edge. -/
theorem norm_back {N a : ℕ} {ε : Circle} (h : a + 2 < N)
    (hε : (ε : ℂ) ^ 2 = -Complex.exp ((Real.pi / N : ℝ) * Complex.I)) :
    ‖(ε : ℂ) + (ε : ℂ)⁻¹ * (sineInt N (a + 2) / sineInt N (a + 1) : ℝ)‖ =
      1 / sineInt N (a + 1) ∧
    ‖(ε : ℂ) + (ε : ℂ)⁻¹ * (sineInt N (a + 1) / sineInt N (a + 2) : ℝ)‖ =
      1 / sineInt N (a + 2) := by
  have h1 := sineInt_pos (N := N) (m := a + 1) (by omega) (by omega)
  have h2 := sineInt_pos (N := N) (m := a + 2) (by omega) (by omega)
  have h3 := sineInt_mul_add N a 1 1
  have h4 := sineInt_mul_add N 1 1 a
  rw [show 1 + 1 + a = a + 2 by omega, show 1 + a = a + 1 by omega] at h4
  rw [sineInt_one (by omega), one_mul] at h3 h4
  constructor <;> refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_ <;>
    rw [norm_add_inv_mul hε, two_mul_cos (by omega)] <;> field_simp <;>
    linear_combination sineInt N (a + 2) * h3 - h4

/-- The absolute values of the cells of the object `V_1`. -/
theorem abs_cell_one {N a b c d : ℕ} {ε : Circle}
    (hε : (ε : ℂ) ^ 2 = -Complex.exp ((Real.pi / N : ℝ) * Complex.I)) (ha : a + 1 < N)
    (hb : b + 1 < N) (hc : c + 1 < N) (hd : d + 1 < N) (hab : a + 1 = b ∨ b + 1 = a)
    (hac : a + 1 = c ∨ c + 1 = a) (hbd : b + 1 = d ∨ d + 1 = b) (hcd : c + 1 = d ∨ d + 1 = c) :
    |cell N 1 a b c d| = ‖(if b = c then (ε : ℂ) else 0) + if a = d then (ε : ℂ)⁻¹ *
      (√(sineInt N (b + 1) * sineInt N (c + 1) /
        (sineInt N (a + 1) * sineInt N (d + 1))) : ℝ) else 0‖ := by
  have h1 := sineInt_pos (N := N) (m := a + 1) (by omega) (by omega)
  have h2 := sineInt_pos (N := N) (m := b + 1) (by omega) (by omega)
  have h3 := sineInt_pos (N := N) (m := c + 1) (by omega) (by omega)
  have h4 := sineInt_pos (N := N) (m := d + 1) (by omega) (by omega)
  by_cases h : a = d
  · subst h
    by_cases h' : b = c
    · subst h'
      rw [if_pos rfl, if_pos rfl, Real.sqrt_div (by positivity), Real.sqrt_mul_self h1.le,
        Real.sqrt_mul_self h2.le]
      rcases hab with rfl | rfl
      · rw [cell_one_back (by omega), abs_div, abs_neg_one_pow, abs_of_pos h1]
        exact (norm_back (by omega) hε).1.symm
      · rw [cell_one_back' (by omega), abs_div, abs_neg_one_pow, abs_of_pos h1]
        exact (norm_back (by omega) hε).2.symm
    · have key : ∀ {b c : ℕ}, b + 1 < N → a + 1 = b → c + 1 = a → |cell N 1 a b c a| =
          √(sineInt N (b + 1) * sineInt N (c + 1)) / sineInt N (a + 1) := by
        rintro b c hb rfl rfl
        have g1 := sineInt_pos (N := N) (m := c + 1 + 1) (by omega) (by omega)
        rw [cell_one_turn (by omega), abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos g1,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (sineInt N (c + 1))]
      rw [if_neg h', if_pos rfl, zero_add, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul,
        Real.sqrt_div (by positivity), Real.sqrt_mul_self h1.le,
        Complex.norm_of_nonneg (by positivity)]
      rcases hab with h5 | h5
      · exact key hb h5 (by omega)
      · rw [← cell_turn, mul_comm (sineInt N (b + 1))]
        exact key hc (by omega) h5
  · obtain rfl : b = c := by omega
    rw [if_pos rfl, if_neg h, add_zero, Circle.norm_coe]
    rcases hab with rfl | rfl
    · obtain rfl : d = a + 2 := by omega
      rw [cell_one_straight (by omega), abs_neg_one_pow]
    · obtain rfl : b = d + 1 := by omega
      rw [← cell_turn, cell_one_straight (by omega), abs_neg_one_pow]

end Published2.Paragroup.SpinConnection
