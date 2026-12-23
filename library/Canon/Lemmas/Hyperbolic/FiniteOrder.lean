/-
Matrices of finite order in `SL(2, ℂ)` and torsion in groups of Möbius transformations.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Torsion
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Elements of finite order

A matrix of `SL(2, ℂ)` of finite order is `1`, `-1`, or elliptic: its trace is a real number of
absolute value less than `2`. Hence an isometry of finite order of hyperbolic 3-space that is a
Möbius transformation has a fixed point.

For a group `Γ` of Möbius transformations this links two descriptions of the groups that give
hyperbolic manifolds: if `Γ` acts freely, then only its identity has finite order; and if only
finitely many elements of `Γ` move a closed ball to a set meeting it and only the identity of `Γ`
has finite order, then `Γ` acts freely.

## Main results

* `Hyperbolic.eq_one_or_eq_neg_one_or_elliptic_of_pow_eq_one`: the matrices of finite order.
* `Hyperbolic.exists_smul_eq_self_of_moebius_pow_eq_one`: a Möbius transformation of finite order
  has a fixed point.
* `Hyperbolic.eq_one_of_isOfFinOrder_of_forall_fixed_eq_one`: free implies torsion-free.
* `Hyperbolic.isOfFinOrder_of_apply_eq_self`: in a group that acts properly discontinuously an
  isometry with a fixed point has finite order.
* `Hyperbolic.discreteTopology_comap_moebius_iff`: a group of Möbius transformations acts
  properly discontinuously if and only if its preimage in `SL(2, ℂ)` is discrete.
* `Hyperbolic.mul_comm_of_sq_mul_comm`: in a torsion-free group of Möbius transformations an
  element whose square commutes with `b` commutes with `b`.
-/

open Matrix Complex Metric

namespace Hyperbolic

open UpperHalfSpace

/-- The Cayley–Hamilton identity of a matrix `g` of `SL(2, ℂ)`, in factored form: if `l * m = 1`
and `l + m` is the trace of `g`, then `(g - m) (g - l) = 0`. -/
theorem sub_smul_mul_sub_smul_eq_zero (g : SpecialLinearGroup (Fin 2) ℂ) {l m : ℂ}
    (hlm : l * m = 1) (htr : l + m = g 0 0 + g 1 1) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((g : Matrix (Fin 2) (Fin 2) ℂ) - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have hdet := HalfSpaceAux.det_entries g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply]
  · linear_combination hlm - hdet - g 0 0 * htr
  · linear_combination (-(g 0 1)) * htr
  · linear_combination (-(g 1 0)) * htr
  · linear_combination hlm - hdet - g 1 1 * htr

/-- Powers of a scalar matrix plus a matrix of square zero. -/
theorem smul_one_add_pow_succ (ε : ℂ) {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N * N = 0) (k : ℕ) :
    (ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N) ^ (k + 1) =
      ε ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (((k : ℂ) + 1) * ε ^ k) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      hN, smul_zero, add_zero, smul_smul]
    rw [add_assoc, ← add_smul]
    congr 2
    · ring
    · push_cast
      ring

/-- **Matrices of finite order.** A matrix of `SL(2, ℂ)` some positive power of which is the
identity is the identity, its negative, or an elliptic matrix: its trace is a real number of
absolute value less than `2`. -/
theorem eq_one_or_eq_neg_one_or_elliptic_of_pow_eq_one (g : SpecialLinearGroup (Fin 2) ℂ) {n : ℕ}
    (hn : 0 < n) (h : g ^ n = 1) :
    g = 1 ∨ g = -1 ∨ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2) := by
  have hdet := HalfSpaceAux.det_entries g
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (k := ℂ) ((g 0 0 + g 1 1) ^ 2 - 4)
  set l : ℂ := ((g 0 0 + g 1 1) + s) / 2 with hl
  set m : ℂ := ((g 0 0 + g 1 1) - s) / 2 with hm
  have hlm : l * m = 1 := by
    rw [hl, hm]
    linear_combination (1 / 4 : ℂ) * hs
  have htr : l + m = g 0 0 + g 1 1 := by
    rw [hl, hm]
    ring
  have hM : (g : Matrix (Fin 2) (Fin 2) ℂ) ^ n = 1 := by
    rw [← SpecialLinearGroup.coe_pow, h, SpecialLinearGroup.coe_one]
  -- an eigenvector for the second root, unless the matrix is the first root times the identity
  have key : ∀ l m : ℂ, l * m = 1 → l + m = g 0 0 + g 1 1 →
      (g : Matrix (Fin 2) (Fin 2) ℂ) - l • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 → m ^ n = 1 := by
    intro l m hlm htr hne
    obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℂ,
        ((g : Matrix (Fin 2) (Fin 2) ℂ) - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i j
      have h1 := congrFun (hall (Pi.single j 1)) i
      simpa using h1
    set v := ((g : Matrix (Fin 2) (Fin 2) ℂ) - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ w with hv
    have hgv : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = m • v := by
      have h0 := sub_smul_mul_sub_smul_eq_zero g hlm htr
      have h1 : ((g : Matrix (Fin 2) (Fin 2) ℂ) - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
        rw [hv, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1
    have hpow : ∀ k : ℕ, ((g : Matrix (Fin 2) (Fin 2) ℂ) ^ k) *ᵥ v = m ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have h2 := hpow n
    rw [hM, Matrix.one_mulVec] at h2
    by_contra hne1
    apply hw
    have h3 : (1 - m ^ n) • v = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hne1))
  by_cases h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) - l • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0
  · -- the matrix is a scalar
    have h00 : g 0 0 = l := by
      have := congrFun (congrFun h1 0) 0
      simpa [sub_eq_zero] using this
    have h01 : g 0 1 = 0 := by
      have := congrFun (congrFun h1 0) 1
      simpa using this
    have h10 : g 1 0 = 0 := by
      have := congrFun (congrFun h1 1) 0
      simpa using this
    have h11 : g 1 1 = l := by
      have := congrFun (congrFun h1 1) 1
      simpa [sub_eq_zero] using this
    have hl2 : (l - 1) * (l + 1) = 0 := by
      rw [h00, h01, h11] at hdet
      linear_combination hdet
    rcases mul_eq_zero.mp hl2 with hl1 | hl1
    · left
      have hl' : l = 1 := by linear_combination hl1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hl']
    · right; left
      have hl' : l = -1 := by linear_combination hl1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hl']
  · right; right
    have hmn : m ^ n = 1 := key l m hlm htr h1
    have hmnorm : ‖m‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hmn hn.ne'
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hlm
      exact zero_ne_one hlm
    have hlconj : l = (starRingEnd ℂ) m := by
      rw [← Complex.inv_eq_conj hmnorm]
      field_simp
      exact hlm
    have htr' : g 0 0 + g 1 1 = ((2 * m.re : ℝ) : ℂ) := by
      rw [← htr, hlconj]
      apply Complex.ext <;> simp
      ring
    have him : (g 0 0 + g 1 1).im = 0 := by rw [htr', ofReal_im]
    have hre : (g 0 0 + g 1 1).re = 2 * m.re := by rw [htr', ofReal_re]
    refine ⟨him, ?_⟩
    have hle : |m.re| ≤ 1 := hmnorm ▸ Complex.abs_re_le_norm m
    by_contra hlt
    have habs : |m.re| = 1 := by
      rw [hre, abs_mul, abs_two] at hlt
      linarith
    have hsq : m.re * m.re + m.im * m.im = 1 := by
      have := Complex.normSq_eq_norm_sq m
      rw [hmnorm, Complex.normSq_apply] at this
      simpa using this
    have hre2 : m.re * m.re = 1 := by
      rcases abs_eq (zero_le_one' ℝ) |>.mp habs with h | h <;> rw [h] <;> norm_num
    have him0 : m.im = 0 := by
      have : m.im * m.im = 0 := by linarith
      exact mul_self_eq_zero.mp this
    have hlm' : l = m := by
      rw [hlconj]
      apply Complex.ext <;> simp [him0]
    -- the matrix minus the double root has square zero
    have hN := sub_smul_mul_sub_smul_eq_zero g hlm htr
    rw [hlm'] at hN h1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hsplit : (g : Matrix (Fin 2) (Fin 2) ℂ) = m • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((g : Matrix (Fin 2) (Fin 2) ℂ) - m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      abel
    rw [hsplit, smul_one_add_pow_succ m hN k, hmn, one_smul, add_eq_left] at hM
    have hcoef : ((k : ℂ) + 1) * m ^ k ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero k hm0)
      exact_mod_cast Nat.succ_ne_zero k
    exact h1 ((smul_eq_zero.mp hM).resolve_left hcoef)

/-- A Möbius transformation of finite order has a fixed point in hyperbolic 3-space. -/
theorem exists_smul_eq_self_of_moebius_pow_eq_one (g : SpecialLinearGroup (Fin 2) ℂ) {n : ℕ}
    (hn : 0 < n) (h : moebius g ^ n = 1) : ∃ p : UpperHalfSpace, g • p = p := by
  rw [← map_pow, moebius_eq_one_iff] at h
  have h2 : g ^ (n * 2) = 1 := by
    rw [pow_mul]
    rcases h with h | h <;> rw [h] <;> simp
  exact (exists_smul_eq_self_iff g).mpr
    (eq_one_or_eq_neg_one_or_elliptic_of_pow_eq_one g (by omega) h2)

/-- **Free implies torsion-free.** In a group of Möbius transformations of hyperbolic 3-space in
which only the identity has a fixed point, only the identity has finite order. -/
theorem eq_one_of_isOfFinOrder_of_forall_fixed_eq_one
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓ : Γ ≤ orientationPreserving)
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ Γ) (hfin : IsOfFinOrder g) : g = 1 := by
  obtain ⟨A, rfl⟩ := hΓ hg
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨p, hp⟩ := exists_smul_eq_self_of_moebius_pow_eq_one A hn hpow
  exact hfree _ hg p hp

/-- In a group of isometries of hyperbolic 3-space in which only finitely many elements move a
closed ball to a set meeting it, an isometry with a fixed point has finite order. -/
theorem isOfFinOrder_of_apply_eq_self {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ Γ) {p : UpperHalfSpace} (hp : g p = p) :
    IsOfFinOrder g := by
  rw [← finite_powers]
  refine (hpd p 0).subset ?_
  rintro _ ⟨k, rfl⟩
  have hk : (g ^ k) p = p := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      show (g ^ k) (g p) = p
      rw [hp, ih]
  exact ⟨pow_mem hg k, p, ⟨p, mem_closedBall_self le_rfl, hk⟩, mem_closedBall_self le_rfl⟩

/-- **Discreteness and proper discontinuity for groups of Möbius transformations.** The preimage
in `SL(2, ℂ)` of a group `Γ` of Möbius transformations of hyperbolic 3-space is discrete if and
only if every closed ball meets only finitely many of its images under `Γ`. -/
theorem discreteTopology_comap_moebius_iff {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ orientationPreserving) :
    DiscreteTopology (Γ.comap moebius) ↔ ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  rw [discreteTopology_iff_finite_closedBall_inter, Subgroup.map_comap_eq_self hΓ]

/-- The square of a matrix `g` of `SL(2, ℂ)` is `tr(g) g - 1` (Cayley–Hamilton). -/
theorem coe_mul_self_eq (g : SpecialLinearGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * g =
      (g 0 0 + g 1 1) • (g : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
  have hdet := HalfSpaceAux.det_entries g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply]
  · linear_combination (-1 : ℂ) * hdet
  · ring
  · ring
  · linear_combination (-1 : ℂ) * hdet

/-- **Squares and commutation.** In a group of Möbius transformations of hyperbolic 3-space whose
only element of finite order is the identity, an element whose square commutes with a Möbius
transformation `b` commutes with `b`. A glide reflection and a translation along its mirror
plane, across its axis, show that this fails for isometries that reverse orientation. -/
theorem mul_comm_of_sq_mul_comm {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ orientationPreserving) (htf : ∀ g ∈ Γ, IsOfFinOrder g → g = 1)
    {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ Γ) (hb : b ∈ orientationPreserving)
    (h : a ^ 2 * b = b * a ^ 2) : a * b = b * a := by
  obtain ⟨A, rfl⟩ := hΓ ha
  obtain ⟨B, rfl⟩ := hb
  -- an element of finite order is trivial and commutes with everything
  have hone : ∀ n : ℕ, 0 < n → moebius A ^ n = 1 → moebius A * moebius B = moebius B * moebius A :=
    fun n hn hpow => by
      rw [htf _ ha (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hpow⟩), one_mul, mul_one]
  have hneg : moebius (-1) = 1 := (moebius_eq_one_iff _).2 (Or.inr rfl)
  have h1 : moebius ((A ^ 2 * B) * (B * A ^ 2)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, map_pow, h, mul_inv_cancel]
  set t : ℂ := A 0 0 + A 1 1 with ht
  have hsq : ((A ^ 2 : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      t • (A : Matrix (Fin 2) (Fin 2) ℂ) - 1 := by
    rw [pow_two, SpecialLinearGroup.coe_mul, coe_mul_self_eq]
  rcases (moebius_eq_one_iff _).1 h1 with h2 | h2
  · -- the squares commute as matrices
    have h3 : A ^ 2 * B = B * A ^ 2 := mul_inv_eq_one.1 h2
    have h4 := congrArg (fun C : SpecialLinearGroup (Fin 2) ℂ => (C : Matrix (Fin 2) (Fin 2) ℂ)) h3
    simp only [SpecialLinearGroup.coe_mul, hsq, sub_mul, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h4
    have h5 : t • ((A : Matrix (Fin 2) (Fin 2) ℂ) * B - B * A) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact sub_left_injective h4
    rcases smul_eq_zero.1 h5 with h6 | h6
    · -- trace zero: the square is `-1`
      refine hone 2 two_pos ?_
      rw [← map_pow, ← hneg]
      congr 1
      apply Subtype.ext
      rw [hsq, h6, zero_smul, zero_sub]
      rfl
    · have h7 : A * B = B * A := by
        apply Subtype.ext
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
        exact sub_eq_zero.1 h6
      rw [← map_mul, ← map_mul, h7]
  · -- the squares anticommute: the square has trace zero, and the fourth power is `-1`
    have h3 : A ^ 2 * B = -(B * A ^ 2) := by
      have := mul_inv_eq_iff_eq_mul.1 h2
      rw [this, neg_mul, one_mul]
    have h4 := congrArg (fun C : SpecialLinearGroup (Fin 2) ℂ => (C : Matrix (Fin 2) (Fin 2) ℂ)) h3
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg] at h4
    have htr : Matrix.trace ((A ^ 2 : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        = 0 := by
      have hB : (B : Matrix (Fin 2) (Fin 2) ℂ) * ((B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
      have h5 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
        Matrix.trace (M * ((B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))) h4
      simp only [Matrix.mul_assoc, hB, Matrix.mul_one, Matrix.neg_mul, Matrix.trace_neg] at h5
      have hB' : ((B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * B = 1 := by
        rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hB', Matrix.mul_one] at h5
      linear_combination (1 / 2 : ℂ) * h5
    refine hone 4 (by norm_num) ?_
    rw [← map_pow, ← hneg]
    congr 1
    apply Subtype.ext
    have h6 : (A ^ 4 : SpecialLinearGroup (Fin 2) ℂ) = A ^ 2 * A ^ 2 := by
      rw [← pow_add]
    rw [h6, SpecialLinearGroup.coe_mul, coe_mul_self_eq]
    have h7 : (A ^ 2 : SpecialLinearGroup (Fin 2) ℂ) 0 0 + (A ^ 2 : SpecialLinearGroup (Fin 2) ℂ) 1 1
        = 0 := by
      rw [← htr, Matrix.trace_fin_two]
    rw [h7, zero_smul, zero_sub]
    rfl

end Hyperbolic
