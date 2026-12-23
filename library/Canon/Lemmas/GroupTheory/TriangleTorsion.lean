/-
Elements of infinite order in triangle groups.
-/
import Canon.Lemmas.GroupTheory.TriangleTriple
import Mathlib.GroupTheory.PresentedGroup

/-!
# Elements of infinite order in triangle groups

For `p, q, r ≥ 3` the element `(a b) ^ N a` of the triangle group `⟨a, b | a^q, b^r, (a b)^p⟩` has
infinite order for `1 ≤ N ≤ p - 2`.  In a representation by matrices of determinant one with `a b`
the rotation by `π / p` its trace is a sinusoid in `N`, so it is least at `1` or at `p - 2`, where
it is more than two but for the Euclidean triangle `(3, 3, 3)`; there the element is a
translation.

* `exists_triangle_not_isOfFinOrder`: the representation.
* `PresentedGroup.triangle_not_isOfFinOrder`: the presented group.
-/

open Matrix Complex
open scoped Real

namespace TriangleTorsion

/-- The rotation by an angle. -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

theorem rotation_pow (θ : ℝ) (n : ℕ) : rotation θ ^ n = rotation (n * θ) := by
  induction n with
  | zero => simp [rotation, one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih, rotation, rotation, rotation]
    have e : ((n + 1 : ℕ) : ℝ) * θ = n * θ + θ := by push_cast; ring
    rw [e, Real.cos_add, Real.sin_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem det_rotation (θ : ℝ) : (rotation θ).det = 1 := by
  rw [rotation, det_fin_two_of]
  have h := congrArg (fun x : ℝ => (x : ℂ)) (Real.sin_sq_add_cos_sq θ)
  push_cast at h ⊢
  linear_combination h

theorem two_lt_trace_pow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1) {t : ℝ}
    (ht : M.trace = t) (h2 : 2 < t) {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : ℝ, (M ^ n).trace = T ∧ 2 < T := by
  rw [det_fin_two] at hM
  have hsq : M * M = (t : ℂ) • M - 1 := by
    rw [← ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace] <;>
      first | ring1 | linear_combination hM | linear_combination -hM
  suffices h : ∀ k : ℕ, ∃ T T' : ℝ,
      (M ^ k).trace = T ∧ (M ^ (k + 1)).trace = T' ∧ 2 ≤ T ∧ T < T' by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨T, T', -, e, h1, h3⟩ := h k
    exact ⟨T', e, by linarith⟩
  intro k
  induction k with
  | zero => exact ⟨2, t, by simp, by simpa using ht, le_rfl, h2⟩
  | succ k ih =>
    obtain ⟨T, T', e, e', h1, h3⟩ := ih
    refine ⟨T', t * T' - T, e', ?_, by linarith, by nlinarith⟩
    rw [pow_succ, pow_succ, mul_assoc, hsq, mul_sub, mul_one, trace_sub, mul_smul_comm, trace_smul,
      ← pow_succ, e, e', smul_eq_mul]
    push_cast
    ring

/-- A scalar matrix acts trivially by conjugation. -/
theorem conj_eq_one {Z : SpecialLinearGroup (Fin 2) ℂ} {c : ℂ}
    (hZ : (Z : Matrix (Fin 2) (Fin 2) ℂ) = c • 1) : MulAut.conj Z = 1 := by
  refine MulEquiv.ext fun W => ?_
  rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hZ, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]

/-- A matrix acting trivially by conjugation has trace two or minus two. -/
theorem trace_of_conj_eq_one {Z : SpecialLinearGroup (Fin 2) ℂ} (h : MulAut.conj Z = 1) :
    (Z : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨ (Z : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
  have hc : ∀ W : SpecialLinearGroup (Fin 2) ℂ, (Z : Matrix (Fin 2) (Fin 2) ℂ) * W = W * Z :=
    fun W => congrArg Subtype.val
      (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h W) : Z * W = W * Z)
  have hu := hc ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
  have hl := hc ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩
  have h00 := congrFun (congrFun hu 0) 0
  have h01 := congrFun (congrFun hu 0) 1
  have h10 := congrFun (congrFun hl 0) 0
  simp [Matrix.mul_apply] at h00 h01 h10
  have hd := Z.2
  rw [det_fin_two, h10, zero_mul, sub_zero] at hd
  rw [trace_fin_two]
  have he : (Z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    linear_combination h01
  rw [← he] at hd ⊢
  rcases mul_self_eq_one_iff.1 hd with e | e <;> rw [e]
  · exact Or.inl (by norm_num)
  · exact Or.inr (by norm_num)

theorem half_le_cos {n : ℕ} (hn : 3 ≤ n) : 1 / 2 ≤ Real.cos (π / n) := by
  rw [← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
  gcongr
  exact_mod_cast hn

theorem half_lt_cos {n : ℕ} (hn : 3 < n) : 1 / 2 < Real.cos (π / n) := by
  rw [← Real.cos_pi_div_three]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
  gcongr
  exact_mod_cast hn

/-- The end values exceed two but for the Euclidean triangle. -/
theorem two_lt_end {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (h : 3 < p ∨ 3 < q ∨ 3 < r) :
    2 < 2 * (2 * Real.cos (π / p) * Real.cos (π / q) + Real.cos (π / r)) := by
  have h1 := half_le_cos hp
  have h2 := half_le_cos hq
  have h3 := half_le_cos hr
  rcases h with h | h | h <;> have h' := half_lt_cos h <;> nlinarith

/-- A sinusoid on at most half a period is least at an end. -/
theorem le_sinusoid {P Q θ x y z m : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hπ : (z - x) * θ < π) (hθ : 0 < θ) (hm : 0 ≤ m)
    (hx : m < P * Real.cos (x * θ) + Q * Real.sin (x * θ))
    (hz : m < P * Real.cos (z * θ) + Q * Real.sin (z * θ)) :
    m < P * Real.cos (y * θ) + Q * Real.sin (y * θ) := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with e | e
  · rwa [show y = x by linarith]
  set A := (z - y) * θ
  set B := (y - x) * θ
  have hA : 0 ≤ A := mul_nonneg (by linarith) hθ.le
  have hB : 0 ≤ B := mul_nonneg (by linarith) hθ.le
  have hAB : 0 < A + B := by nlinarith
  have hlt : A + B < π := by
    have : A + B = (z - x) * θ := by ring
    linarith
  have hsA := Real.sin_nonneg_of_nonneg_of_le_pi hA (by linarith)
  have hsB := Real.sin_nonneg_of_nonneg_of_le_pi hB (by linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi hAB hlt
  have hle : Real.sin (A + B) ≤ Real.sin A + Real.sin B := by
    rw [Real.sin_add]
    nlinarith [Real.cos_le_one A, Real.cos_le_one B]
  have hid : Real.sin (A + B) * (P * Real.cos (y * θ) + Q * Real.sin (y * θ)) =
      Real.sin A * (P * Real.cos (x * θ) + Q * Real.sin (x * θ)) +
        Real.sin B * (P * Real.cos (z * θ) + Q * Real.sin (z * θ)) := by
    rw [show x * θ = y * θ - B by simp only [B]; ring, show z * θ = y * θ + A by
      simp only [A]; ring, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.sin_add]
    ring
  by_contra hc
  have h1 : Real.sin (A + B) * (P * Real.cos (y * θ) + Q * Real.sin (y * θ)) ≤
      (Real.sin A + Real.sin B) * m :=
    (mul_le_mul_of_nonneg_left (not_lt.1 hc) hs.le).trans (mul_le_mul_of_nonneg_right hle hm)
  rcases hsA.lt_or_eq with hA' | hA'
  · nlinarith [mul_lt_mul_of_pos_left hx hA', mul_le_mul_of_nonneg_left hz.le hsB]
  · have hB' : 0 < Real.sin B := by linarith
    nlinarith [mul_lt_mul_of_pos_left hz hB', mul_le_mul_of_nonneg_left hx.le hsA]

/-- The representation but for the Euclidean triangle. -/
theorem exists_of_not_euclidean {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (h : 3 < p ∨ 3 < q ∨ 3 < r) :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ q = 1 ∧ b ^ r = 1 ∧ (a * b) ^ p = 1 ∧
      ∀ N, 1 ≤ N → N + 2 ≤ p → ¬IsOfFinOrder ((a * b) ^ N * a) := by
  have hζ : ∀ n : ℕ, 3 ≤ n → ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 →
      M.trace = ((2 * Real.cos (π / n) : ℝ) : ℂ) → M ^ n = -1 := fun n hn M hM htr => by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine Matrix.pow_eq_neg_one_of_trace_eq M hM (ζ := exp (π * I / n)) ?_ (fun h2 => ?_) ?_
    · rw [← exp_nat_mul, mul_div_cancel₀ _ hn0, exp_pi_mul_I]
    · rw [← exp_nat_mul, exp_eq_one_iff] at h2
      obtain ⟨k, hk⟩ := h2
      have h1 : (k : ℂ) * n = 1 := by
        have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
        field_simp at hk
        linear_combination -hk / 2
      have h3 : k * (n : ℤ) = 1 := by exact_mod_cast h1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> omega
    · rw [htr, ← exp_neg, show ((π : ℂ) * I / n) = ((π / n : ℝ) : ℂ) * I by push_cast; ring,
        ← neg_mul, ofReal_mul, ofReal_cos]
      push_cast
      rw [← two_cos]
  set θ : ℝ := π / p
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hpθ : (p : ℝ) * θ = π := mul_div_cancel₀ _ (by linarith)
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by nlinarith [Real.pi_pos])
  set cq : ℝ := Real.cos (π / q)
  set sq : ℝ := Real.sin (π / q)
  set cr : ℝ := Real.cos (π / r)
  set Q : ℝ := (2 * Real.cos θ * cq + 2 * cr) / Real.sin θ
  let C : SpecialLinearGroup (Fin 2) ℂ := ⟨rotation θ, det_rotation θ⟩
  let A : SpecialLinearGroup (Fin 2) ℂ := ⟨!![(cq : ℂ) + sq * I, (Q : ℂ); 0, (cq : ℂ) - sq * I], by
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) (Real.sin_sq_add_cos_sq (π / q))
    simp only [ofReal_add, ofReal_pow, ofReal_one] at h1
    rw [det_fin_two_of]
    linear_combination h1 - (sq : ℂ) ^ 2 * I_sq⟩
  have hQ : Q * Real.sin θ = 2 * Real.cos θ * cq + 2 * cr := div_mul_cancel₀ _ hsin.ne'
  have htrC : ((C : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    simp [C, rotation, trace_fin_two]
    ring
  have htrB : ((A⁻¹ * C : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      -((2 * cr : ℝ) : ℂ) := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    simp [A, C, rotation, adjugate_fin_two, trace_fin_two]
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) hQ
    push_cast at h1
    linear_combination -h1
  refine ⟨MulAut (SpecialLinearGroup (Fin 2) ℂ), inferInstance, MulAut.conj A,
    MulAut.conj (A⁻¹ * C), ?_, ?_, ?_, fun N hN hN' hfin => ?_⟩
  · rw [← map_pow]
    refine conj_eq_one (c := -1) ?_
    rw [SpecialLinearGroup.coe_pow, hζ q hq _ A.2 (by simp [A, cq, trace_fin_two]; ring),
      neg_one_smul]
  · rw [← map_pow]
    refine conj_eq_one (c := (-1) ^ r * -1) ?_
    have hneg := hζ r hr (-((A⁻¹ * C : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      (by rw [det_neg, (A⁻¹ * C).2]; simp) (by rw [trace_neg, htrB, neg_neg])
    rw [SpecialLinearGroup.coe_pow, ← neg_neg ((A⁻¹ * C : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ), neg_pow, hneg]
    rcases Nat.even_or_odd r with e | e <;> simp [e.neg_one_pow]
  · rw [← map_mul, mul_inv_cancel_left, ← map_pow]
    refine conj_eq_one (c := -1) ?_
    rw [SpecialLinearGroup.coe_pow, hζ p hp _ C.2 htrC, neg_one_smul]
  · rw [← map_mul, mul_inv_cancel_left, ← map_pow, ← map_mul] at hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [← map_pow] at hpow
    have htr : ((C ^ N * A : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
        ((2 * cq * Real.cos ((N : ℝ) * θ) + Q * Real.sin ((N : ℝ) * θ) : ℝ) : ℂ) := by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow]
      show (rotation θ ^ N * _).trace = _
      rw [rotation_pow]
      simp [A, rotation, trace_fin_two]
      ring
    have hp2 : ((p : ℝ) - 2) * θ = π - 2 * θ := by linear_combination hpθ
    have hlt : 2 < 2 * cq * Real.cos ((N : ℝ) * θ) + Q * Real.sin ((N : ℝ) * θ) := by
      refine le_sinusoid (x := 1) (z := (p : ℝ) - 2) (by exact_mod_cast hN)
        (by have : (N : ℝ) + 2 ≤ p := by exact_mod_cast hN'
            linarith)
        (by nlinarith) hθ zero_le_two ?_ ?_
      · rw [one_mul, hQ]
        have := two_lt_end hp hq hr h
        linarith
      · rw [hp2, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_two_mul, Real.sin_two_mul,
          show Q * (2 * Real.sin θ * Real.cos θ) = 2 * Real.cos θ * (Q * Real.sin θ) by ring, hQ]
        have := two_lt_end hp hr hq (by tauto)
        linarith
    obtain ⟨T, hT, h2⟩ := two_lt_trace_pow (C ^ N * A).2 htr hlt hn
    rcases trace_of_conj_eq_one hpow with e | e <;>
      rw [SpecialLinearGroup.coe_pow, hT] at e <;>
      replace e := congrArg Complex.re e <;> simp at e <;> linarith

/-- The translation of the Euclidean triangle. -/
theorem exists_euclidean :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 3 = 1 ∧
      ∀ N, 1 ≤ N → N + 2 ≤ 3 → ¬IsOfFinOrder ((a * b) ^ N * a) := by
  set ω : ℂ := exp (2 * π * I / 3)
  have h3 : ω ^ 3 = 1 := by
    rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * π * I / 3) = 2 * π * I by push_cast; ring,
      exp_two_pi_mul_I]
  have h0 : ω ≠ 0 := exp_ne_zero _
  have h1 : ω ≠ 1 := fun e => by
    rw [exp_eq_one_iff] at e
    obtain ⟨k, hk⟩ := e
    have h2 : (3 : ℂ) * k = 1 := by
      have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
      refine mul_right_cancel₀ hπ ?_
      linear_combination -3 / 2 * hk
    have : (3 : ℤ) * k = 1 := by exact_mod_cast h2
    omega
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (ω - 1) * _ = 0)).resolve_left (sub_ne_zero.2 h1)
    linear_combination h3
  let a : Equiv.Perm ℂ := Equiv.mulLeft₀ ω h0
  let b : Equiv.Perm ℂ := (Equiv.mulLeft₀ ω h0).trans (Equiv.addRight 1)
  have hb : ∀ z, b z = ω * z + 1 := fun _ => rfl
  have ha : ∀ z, a z = ω * z := fun _ => rfl
  refine ⟨Equiv.Perm ℂ, inferInstance, a, b, ?_, ?_, ?_, fun N hN hN' hfin => ?_⟩
  · ext z
    show a (a (a z)) = z
    simp only [ha]
    linear_combination z * h3
  · ext z
    show b (b (b z)) = z
    simp only [hb]
    linear_combination z * h3 + hsum
  · ext z
    show a (b (a (b (a (b z))))) = z
    simp only [ha, hb]
    linear_combination z * (ω ^ 3 + 1) * h3 + ω * (ω ^ 2 - ω + 1) * hsum
  · obtain rfl : N = 1 := by omega
    rw [pow_one] at hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have hk : ∀ k : ℕ, ((a * b * a) ^ k : Equiv.Perm ℂ) 0 = k * ω := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha,
          hb, ha]
        push_cast
        linear_combination (k : ℂ) * ω * h3
    have h := hk n
    rw [hpow, Equiv.Perm.one_apply] at h
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) h0 h.symm

end TriangleTorsion

/-- **A triangle group acts with `(a b) ^ N a` of infinite order.** -/
theorem exists_triangle_not_isOfFinOrder {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ q = 1 ∧ b ^ r = 1 ∧ (a * b) ^ p = 1 ∧
      ∀ N, 1 ≤ N → N + 2 ≤ p → ¬IsOfFinOrder ((a * b) ^ N * a) := by
  by_cases h : 3 < p ∨ 3 < q ∨ 3 < r
  · exact TriangleTorsion.exists_of_not_euclidean hp hq hr h
  · push Not at h
    obtain ⟨rfl, rfl, rfl⟩ : p = 3 ∧ q = 3 ∧ r = 3 := ⟨by omega, by omega, by omega⟩
    exact TriangleTorsion.exists_euclidean

/-- **In the triangle group `(a b) ^ N a` has infinite order.** -/
theorem PresentedGroup.triangle_not_isOfFinOrder {p q r N : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hr : 3 ≤ r) (hN : 1 ≤ N) (hN' : N + 2 ≤ p) :
    ¬IsOfFinOrder (((PresentedGroup.of 0 : PresentedGroup
        ({FreeGroup.of (0 : Fin 2) ^ q, FreeGroup.of 1 ^ r,
          (FreeGroup.of 0 * FreeGroup.of 1) ^ p} : Set (FreeGroup (Fin 2)))) *
        PresentedGroup.of 1) ^ N * PresentedGroup.of 0) := by
  obtain ⟨G, _, a, b, ha, hb, hab, h⟩ := exists_triangle_not_isOfFinOrder hp hq hr
  intro hfin
  have hrel : ∀ x ∈ ({FreeGroup.of (0 : Fin 2) ^ q, FreeGroup.of 1 ^ r,
      (FreeGroup.of 0 * FreeGroup.of 1) ^ p} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![a, b] x = 1 := by
    rintro x (rfl | rfl | rfl) <;> simpa
  refine h N hN hN' ?_
  simpa using (PresentedGroup.toGroup hrel).isOfFinOrder hfin
