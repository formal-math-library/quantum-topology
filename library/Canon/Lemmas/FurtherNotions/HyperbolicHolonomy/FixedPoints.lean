/-
The fixed points at infinity of the deck transformations of a hyperbolic surface of finite area.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.DeckSpan
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Fixed points at infinity

The deck transformations of a hyperbolic surface of finite area have infinitely many attracting
fixed points on the projective line.

## Main definitions

* `FurtherNotions.attractingPoints D`: the attracting fixed points of the elements of `D`.

## Main results

* `FurtherNotions.eq_one_or_eq_neg_one_of_smul_eq`: a matrix with three fixed points.
* `FurtherNotions.infinite_attractingPoints`
* `FurtherNotions.exists_three_attractingPoints`: a point that is moved, and a further one.
-/

open scoped MatrixGroups UpperHalfPlane LinearAlgebra.Projectivization
open Matrix

namespace FurtherNotions

/-- An element of `SL₂(ℝ)` sends non-zero vectors to non-zero vectors. -/
theorem mulVec_ne_zero (M : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 := fun h =>
  hv (eq_zero_of_mulVec_eq_zero (by rw [M.2]; exact one_ne_zero) h)

/-- The action of `SL₂(ℝ)` on a line is that on a vector spanning it. -/
theorem smul_mk (M : SL(2, ℝ)) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    M • Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (mulVec_ne_zero M hv) :=
  rfl

/-- Vectors spanning different lines have non-zero determinant. -/
theorem det_ne_zero_of_mk_ne {v w : Fin 2 → ℝ} {hv : v ≠ 0} {hw : w ≠ 0}
    (h : Projectivization.mk ℝ v hv ≠ Projectivization.mk ℝ w hw) : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
  intro h0
  refine h ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ?_)
  by_cases h1 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := fun h2 => hw (funext fun i => by fin_cases i <;> assumption)
    have hv0 : v 0 = 0 := by simpa [h1, hw1] using h0
    exact ⟨v 1 / w 1, funext fun i => by fin_cases i <;> simp [h1, hv0, hw1]⟩
  · refine ⟨v 0 / w 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h1]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith

/-- A matrix with three fixed points on the projective line acts trivially. -/
theorem eq_one_or_eq_neg_one_of_smul_eq {N : SL(2, ℝ)} {a b c : ℙ ℝ (Fin 2 → ℝ)} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : N • a = a) (hb : N • b = b) (hc : N • c = c) :
    N = 1 ∨ N = -1 := by
  have hfix : ∀ {v : Fin 2 → ℝ} (hv : v ≠ 0),
      N • Projectivization.mk ℝ v hv = Projectivization.mk ℝ v hv →
        N 1 0 * v 0 ^ 2 + (N 1 1 - N 0 0) * (v 0 * v 1) - N 0 1 * v 1 ^ 2 = 0 := by
    intro v hv h
    rw [smul_mk, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨t, ht⟩ := h
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    linear_combination v 1 * h0 - v 0 * h1
  induction a using Projectivization.ind with
  | h u hu =>
  induction b using Projectivization.ind with
  | h v hv =>
  induction c using Projectivization.ind with
  | h w hw =>
  have d1 := det_ne_zero_of_mk_ne hab
  have d2 := det_ne_zero_of_mk_ne hac
  have d3 := det_ne_zero_of_mk_ne hbc
  have e1 := hfix _ ha
  have e2 := hfix _ hb
  have e3 := hfix _ hc
  have hD := mul_ne_zero (mul_ne_zero d1 d2) d3
  have k1 : N 1 0 = 0 := (mul_eq_zero.1 (by
    linear_combination (v 1 * w 1 * (v 0 * w 1 - v 1 * w 0)) * e1 -
      (u 1 * w 1 * (u 0 * w 1 - u 1 * w 0)) * e2 +
      (u 1 * v 1 * (u 0 * v 1 - u 1 * v 0)) * e3 : N 1 0 * _ = 0)).resolve_right hD
  have k2 : N 1 1 - N 0 0 = 0 := (mul_eq_zero.1 (by
    linear_combination -((v 0 * w 1) ^ 2 - (v 1 * w 0) ^ 2) * e1 +
      ((u 0 * w 1) ^ 2 - (u 1 * w 0) ^ 2) * e2 -
      ((u 0 * v 1) ^ 2 - (u 1 * v 0) ^ 2) * e3 : (N 1 1 - N 0 0) * _ = 0)).resolve_right hD
  have k3 : N 0 1 = 0 := (mul_eq_zero.1 (by
    linear_combination -(v 0 * w 0 * (v 0 * w 1 - v 1 * w 0)) * e1 +
      (u 0 * w 0 * (u 0 * w 1 - u 1 * w 0)) * e2 -
      (u 0 * v 0 * (u 0 * v 1 - u 1 * v 0)) * e3 : N 0 1 * _ = 0)).resolve_right hD
  have hd := Teichmuller.sl2_det N
  rw [k1, k3, sub_eq_zero.1 k2, mul_zero, sub_zero, ← sq, sq_eq_one_iff] at hd
  rcases hd with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k1, k3, h, sub_eq_zero.1 k2]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k1, k3, h, sub_eq_zero.1 k2]

/-- The attracting fixed points of the elements of a group of matrices: the lines of eigenvectors for
an eigenvalue of absolute value greater than `1`. -/
def attractingPoints (D : Subgroup SL(2, ℝ)) : Set (ℙ ℝ (Fin 2 → ℝ)) :=
  {x | ∃ M ∈ D, ∃ (lam : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0), 1 < |lam| ∧
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧ Projectivization.mk ℝ v hv = x}

/-- A matrix with an attracting fixed point acts non-trivially. -/
theorem coe_ne_one_of_mulVec {M : SL(2, ℝ)} {lam : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hlam : 1 < |lam|) (hMv : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) : (M : PSL(2, ℝ)) ≠ 1 := fun h => by
  obtain ⟨r, hr, hz⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff M).1 h)
  rw [← hz, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec] at hMv
  rw [← smul_left_injective ℝ hv hMv, ← one_lt_sq_iff_one_lt_abs] at hlam
  exact hlam.ne' (by simpa using hr)

variable {D : Subgroup SL(2, ℝ)}

/-- The eigenvectors of a conjugate. -/
theorem conj_mulVec (N : SL(2, ℝ)) {M : SL(2, ℝ)} {lam : ℝ} {v : Fin 2 → ℝ}
    (hMv : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) :
    ((N * M * N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      lam • (N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v := by
  rw [mulVec_mulVec, show ((N * M * N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (N : Matrix (Fin 2) (Fin 2) ℝ) = (N : Matrix (Fin 2) (Fin 2) ℝ) *
        (M : Matrix (Fin 2) (Fin 2) ℝ) from congrArg Subtype.val (inv_mul_cancel_right (N * M) N),
    ← mulVec_mulVec, hMv, mulVec_smul]

/-- The group permutes the attracting fixed points of its elements. -/
theorem smul_mem_attractingPoints {N : SL(2, ℝ)} (hN : N ∈ D) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : x ∈ attractingPoints D) : N • x ∈ attractingPoints D := by
  obtain ⟨M, hM, lam, v, hv, hlam, hMv, rfl⟩ := hx
  exact ⟨N * M * N⁻¹, D.mul_mem (D.mul_mem hN hM) (D.inv_mem hN), lam, _, mulVec_ne_zero N hv, hlam,
    conj_mulVec N hMv, (smul_mk N v hv).symm⟩

/-- The two eigenlines of a matrix of trace above `2` in absolute value. -/
theorem exists_eigenvectors {M : SL(2, ℝ)} (h : 2 < |M 0 0 + M 1 1|) :
    ∃ (lam : ℝ) (v w : Fin 2 → ℝ), v ≠ 0 ∧ w ≠ 0 ∧ 1 < |lam| ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = lam⁻¹ • w := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← det_fin_two]; exact M.2
  obtain ⟨lam, hlam, h1⟩ : ∃ lam : ℝ, 1 < |lam| ∧ lam ^ 2 + 1 = lam * (M 0 0 + M 1 1) := by
    set t := M 0 0 + M 1 1
    have ht : 4 < t ^ 2 := by
      have := (sq_lt_sq₀ (by norm_num) (abs_nonneg t)).2 h
      rw [sq_abs] at this
      linarith
    have hs := Real.sq_sqrt (sub_nonneg.2 ht.le)
    have hs0 := Real.sqrt_pos.2 (sub_pos.2 ht)
    set s := √(t ^ 2 - 4)
    rcases lt_abs.1 h with h | h
    · exact ⟨(t + s) / 2, lt_abs.2 (.inl (by linarith)), by linear_combination hs / 4⟩
    · exact ⟨(t - s) / 2, lt_abs.2 (.inr (by linarith)), by linear_combination hs / 4⟩
  have h0 : lam ≠ 0 := by
    rintro rfl
    simp at h1
  have key : ∀ r : ℝ, r ^ 2 + 1 = r * (M 0 0 + M 1 1) →
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = r • v := fun r hr => by
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2
      (show ((M : Matrix (Fin 2) (Fin 2) ℝ) - r • 1).det = 0 by
        rw [det_fin_two]
        simp
        linear_combination hd + hr)
    exact ⟨v, hv, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h⟩
  obtain ⟨v, hv, hMv⟩ := key lam h1
  obtain ⟨w, hw, hMw⟩ := key lam⁻¹ (by field_simp; linarith)
  exact ⟨lam, v, w, hv, hw, hlam, hMv, hMw⟩

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

open Teichmuller WeilPetersson

/-- A hyperbolic deck transformation, its two fixed points, and a third attracting fixed point. -/
theorem exists_third_attractingPoint (hp : IsFiniteAreaUniformization p) :
    ∃ M ∈ deckGroup p, ∃ (lam : ℝ) (v w : Fin 2 → ℝ) (hv : v ≠ 0) (hw : w ≠ 0), 1 < |lam| ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = lam⁻¹ • w ∧
      Projectivization.mk ℝ w hw ≠ Projectivization.mk ℝ v hv ∧
      ∃ x ∈ attractingPoints (deckGroup p), x ≠ Projectivization.mk ℝ v hv ∧
        x ≠ Projectivization.mk ℝ w hw := by
  obtain ⟨M, hM, htr⟩ := exists_two_lt_abs_trace hp
  obtain ⟨lam, v, w, hv, hw, hlam, hMv, hMw⟩ := exists_eigenvectors htr
  have hvw : Projectivization.mk ℝ w hw ≠ Projectivization.mk ℝ v hv := fun e => by
    obtain ⟨t, rfl⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 e
    rw [mulVec_smul, hMv, smul_comm t lam v] at hMw
    have := smul_left_injective ℝ hw hMw
    have h1 := congrArg (|·|) this
    rw [abs_inv] at h1
    exact (inv_lt_one_of_one_lt₀ hlam).not_gt (h1 ▸ hlam)
  refine ⟨M, hM, lam, v, w, hv, hw, hlam, hMv, hMw, hvw, ?_⟩
  by_contra! h
  have h0 : lam ≠ 0 := abs_pos.1 (one_pos.trans hlam)
  have hvA : Projectivization.mk ℝ v hv ∈ attractingPoints (deckGroup p) :=
    ⟨M, hM, lam, v, hv, hlam, hMv, rfl⟩
  have hwA : Projectivization.mk ℝ w hw ∈ attractingPoints (deckGroup p) := by
    refine ⟨M⁻¹, (deckGroup p).inv_mem hM, lam, w, hw, hlam, ?_, rfl⟩
    have : ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (lam⁻¹ • w) = w := by
      rw [← hMw, mulVec_mulVec]
      exact (congrArg (fun N : SL(2, ℝ) => (N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w)
        (inv_mul_cancel M)).trans (one_mulVec w)
    rw [mulVec_smul] at this
    rw [← this, smul_smul, mul_inv_cancel₀ h0, one_smul, this]
  obtain ⟨N, hN, hdet⟩ := exists_det_mulVec_ne_zero hp hv
  have hNv : N • Projectivization.mk ℝ v hv ≠ Projectivization.mk ℝ v hv := fun e => hdet <| by
    rw [smul_mk, Projectivization.mk_eq_mk_iff'] at e
    obtain ⟨t, ht⟩ := e
    rw [← ht, det_fin_two]
    simp
    ring
  have h1 := h _ (smul_mem_attractingPoints hN hvA) hNv
  have h2 : N • Projectivization.mk ℝ w hw = Projectivization.mk ℝ v hv := by
    by_contra h2
    exact hvw.symm (MulAction.injective N
      (h1.trans (h _ (smul_mem_attractingPoints hN hwA) h2).symm))
  -- a matrix that exchanges two points has trace zero
  rw [smul_mk, Projectivization.mk_eq_mk_iff'] at h1 h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have s0 := congrFun hs 0
  have s1 := congrFun hs 1
  have t0 := congrFun ht 0
  have t1 := congrFun ht 1
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two] at s0 s1 t0 t1
  have htr0 : N 0 0 + N 1 1 = 0 := (mul_eq_zero.1 (by
    linear_combination w 0 * s1 - w 1 * s0 + v 1 * t0 - v 0 * t1 :
      (N 0 0 + N 1 1) * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right
        (det_ne_zero_of_mk_ne hvw.symm)
  have := four_le_sq_trace hp.1.choose_spec.2.2.1 hN
  rw [htr0] at this
  norm_num at this

/-- The powers of a hyperbolic matrix move every point but its two fixed points. -/
theorem pow_smul_ne {M : SL(2, ℝ)} {lam : ℝ} {v w : Fin 2 → ℝ} {hv : v ≠ 0} {hw : w ≠ 0}
    (hlam : 1 < |lam|) (hMv : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v)
    (hMw : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = lam⁻¹ • w)
    (hwv : Projectivization.mk ℝ w hw ≠ Projectivization.mk ℝ v hv) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hxv : x ≠ Projectivization.mk ℝ v hv) (hxw : x ≠ Projectivization.mk ℝ w hw) {n : ℕ}
    (hn : n ≠ 0) : M ^ n • x ≠ x := by
  intro hx
  have hpow : ∀ {r : ℝ} {u : Fin 2 → ℝ}, (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u = r • u →
      ((M ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u = r ^ n • u := fun {r u} hu => by
    clear hn hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hu, mulVec_smul,
        ih, smul_smul, mul_comm r]
  have hfix : ∀ {r : ℝ} {u : Fin 2 → ℝ} (hu : u ≠ 0),
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u = r • u →
        M ^ n • Projectivization.mk ℝ u hu = Projectivization.mk ℝ u hu := fun {r u} hu h => by
    rw [smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨r ^ n, (hpow h).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hl := congrFun (hpow hMv) i
  have habs : |lam| ^ n * |v i| = 1 * |v i| := by
    rw [← abs_pow, ← abs_mul, one_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hl]
    rcases eq_one_or_eq_neg_one_of_smul_eq hwv hxw.symm hxv.symm (hfix hw hMw) (hfix hv hMv) hx
      with h | h <;> rw [h]
    · rw [Matrix.SpecialLinearGroup.coe_one, one_mulVec]
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_mulVec,
        one_mulVec, Pi.neg_apply, abs_neg]
  exact (one_lt_pow₀ hlam hn).ne' (mul_right_cancel₀ (abs_ne_zero.2 hi) habs)

/-- **The attracting fixed points are infinite in number.** -/
theorem infinite_attractingPoints (hp : IsFiniteAreaUniformization p) :
    (attractingPoints (deckGroup p)).Infinite := by
  obtain ⟨M, hM, lam, v, w, hv, hw, hlam, hMv, hMw, hwv, x, hx, hxv, hxw⟩ :=
    exists_third_attractingPoint hp
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => M ^ n • x)
    (.of_lt_imp_ne fun m n hmn h => ?_) fun n => smul_mem_attractingPoints (pow_mem hM n) hx
  refine pow_smul_ne hlam hMv hMw hwv hxv hxw (Nat.sub_ne_zero_of_lt hmn)
    (MulAction.injective (M ^ m) ?_)
  dsimp only
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmn.le]
  exact h.symm

/-- A deck transformation moves some attracting fixed point, and there is a further one. -/
theorem exists_three_attractingPoints (hp : IsFiniteAreaUniformization p) :
    ∃ M ∈ deckGroup p, ∃ x ∈ attractingPoints (deckGroup p), ∃ y ∈ attractingPoints (deckGroup p),
      M • x ≠ x ∧ y ≠ x ∧ y ≠ M • x := by
  obtain ⟨M, hM, lam, v, w, hv, hw, hlam, hMv, hMw, hwv, x, hx, hxv, hxw⟩ :=
    exists_third_attractingPoint hp
  have h := pow_smul_ne hlam hMv hMw hwv hxv hxw one_ne_zero
  rw [pow_one] at h
  have hMv' : M • Projectivization.mk ℝ v hv = Projectivization.mk ℝ v hv := by
    rw [smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨lam, hMv.symm⟩
  exact ⟨M, hM, x, hx, _, ⟨M, hM, lam, v, hv, hlam, hMv, rfl⟩, h, hxv.symm,
    fun e => hxv (MulAction.injective M (e.symm.trans hMv'.symm))⟩

/-- **The deck transformations do not commute.** -/
theorem exists_mul_ne_mul (hp : IsFiniteAreaUniformization p) :
    ∃ M ∈ deckGroup p, ∃ N ∈ deckGroup p,
      ((M * N : SL(2, ℝ)) : PSL(2, ℝ)) ≠ ((N * M : SL(2, ℝ)) : PSL(2, ℝ)) := by
  obtain ⟨M, hM, htr⟩ := exists_two_lt_abs_trace hp
  obtain ⟨lam, v, -, hv, -, hlam, hMv, -⟩ := exists_eigenvectors htr
  obtain ⟨N, hN, hdet⟩ := exists_det_mulVec_ne_zero hp hv
  refine ⟨M, hM, N, hN, fun h => ?_⟩
  -- otherwise `v` and `N v` are eigenvectors for eigenvalues with product `± lam ^ 2`
  obtain ⟨s, hs, hz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  have hNM : ((N * M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      s • ((M * N : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← mul_inv_cancel_left (M * N) (N * M), Matrix.SpecialLinearGroup.coe_mul (M * N), ← hz,
      scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, mul_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hNM
  have hw := congrArg (· *ᵥ v) hNM
  simp only [← mulVec_mulVec, smul_mulVec, hMv, mulVec_smul] at hw
  generalize (N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = w at hw hdet
  have hd := Teichmuller.sl2_det M
  have hs' : s ^ 2 = 1 := by simpa using hs
  have w0 := congrFun hw 0
  have w1 := congrFun hw 1
  have v0 := congrFun hMv 0
  have v1 := congrFun hMv 1
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two] at w0 w1 v0 v1
  rw [det_fin_two] at hdet
  simp only [of_apply, cons_val_zero, cons_val_one] at hdet
  have hl : lam ^ 2 = s := by
    apply mul_right_cancel₀ hdet
    linear_combination lam * v 0 * w1 - s * (M 1 0 * w 0 + M 1 1 * w 1) * v0 - lam * v 1 * w0 +
      s * (M 0 0 * w 0 + M 0 1 * w 1) * v1 + s * (v 0 * w 1 - v 1 * w 0) * hd
  have h1 : 1 < lam ^ 2 := (one_lt_sq_iff_one_lt_abs lam).2 hlam
  rw [hl] at h1
  nlinarith

end FurtherNotions
