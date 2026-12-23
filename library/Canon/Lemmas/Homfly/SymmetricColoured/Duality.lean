/-
Recursions of sequences with the symmetry `n ↔ N - n` at `a = q ^ (-N)`.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Interpolation
import Canon.QHolonomic.RecursionPolynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity

/-!
# Eventual recursions are recursions

Let `P` be a sequence in `ℚ(a, q)` whose terms `P n` and `P (N - n)` agree at `a = q ^ (-N)` for
all large even `N`.  If `∑ i ≤ d, γ_i(q ^ n) P (n + i)` vanishes for all large `n`, the operator
with the coefficients `M ^ D γ_(d - j)((a q ^ d M)⁻¹)` kills `P` at every `n`.  This duality is
an involution up to a scalar, so the recursion itself holds at every `n`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.sum_dualPoly_eq_zero`: the dual recursion;
* `Homfly.SymColour.isRecursion_of_eventually`: an eventual recursion is one.
-/

noncomputable section

open Finset Polynomial

namespace Homfly.SymColour

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- The polynomial `X ^ D p (c / X)`, for `p` of degree at most `D`. -/
def dualPoly {R : Type*} [CommRing R] (c : R) (D : ℕ) (p : R[X]) : R[X] :=
  reflect D (p.comp (C c * X))

/-- The coefficients of the dual polynomial. -/
theorem coeff_dualPoly {R : Type*} [CommRing R] (c : R) (D : ℕ) (p : R[X]) (l : ℕ) :
    (dualPoly c D p).coeff l = p.coeff (revAt D l) * c ^ revAt D l := by
  rw [dualPoly, coeff_reflect, comp_C_mul_X_coeff]

/-- The dual polynomial is an involution up to a scalar. -/
theorem dualPoly_dualPoly {R : Type*} [CommRing R] (c : R) {D : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ D) : dualPoly c D (dualPoly c D p) = C (c ^ D) * p := by
  ext l
  rw [coeff_dualPoly, coeff_dualPoly, revAt_invol, coeff_C_mul]
  rcases le_or_gt l D with h | h
  · rw [revAt_le h, mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]
    ring

/-- The degree of the dual polynomial. -/
theorem natDegree_dualPoly_le {R : Type*} [CommRing R] (c : R) {D : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ D) : (dualPoly c D p).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro l hl
  rw [coeff_dualPoly, revAt_eq_self_of_lt hl, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hl),
    zero_mul]

/-- The value of the dual polynomial. -/
theorem eval_dualPoly {K : Type*} [Field K] (c : K) {D : ℕ} {p : K[X]} (hp : p.natDegree ≤ D)
    {x : K} (hx : x ≠ 0) : (dualPoly c D p).eval x = x ^ D * p.eval (c / x) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_dualPoly_le c hp)),
    eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  rw [show D + 1 - 1 - l = D - l by omega, coeff_dualPoly, revAt_le (Nat.sub_le D l),
    Nat.sub_sub_self hl', div_pow, pow_sub₀ x hx hl']
  field_simp

/-- All coefficients of finitely many polynomials have values for large `N`. -/
theorem exists_bound_coeff {α : Type*} (s : Finset α)
    (p : α → AQField[X]) :
    ∃ B : ℕ, ∀ (u : Lˣ) (N : ℕ), Transcendental ℚ (u : L) → B < N → ∀ i ∈ s, ∀ l,
      ∃ y, Specialises (powHom u (-(N : ℤ))) ((p i).coeff l) y := by
  classical
  choose b hb using fun x : AQField => exists_bound_specialises (L := L) x
  refine ⟨s.sup fun i => (p i).support.sup fun l => b ((p i).coeff l), fun u N hu hN i hi l => ?_⟩
  by_cases hl : l ∈ (p i).support
  · refine hb _ u _ hu ?_
    have h1 := Finset.le_sup (f := fun l => b ((p i).coeff l)) hl
    have h2 := Finset.le_sup (f := fun i => (p i).support.sup fun l => b ((p i).coeff l)) hi
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · exact ⟨0, by rw [notMem_support_iff.1 hl]; exact Specialises.zero⟩

/-- The values of a polynomial at two points with one value agree. -/
theorem exists_specialises_eval {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L} {p : AQField[X]}
    (hp : ∀ l, ∃ y, Specialises φ (p.coeff l) y) {x x' : AQField} {w : L}
    (hx : Specialises φ x w) (hx' : Specialises φ x' w) :
    ∃ y, Specialises φ (p.eval x) y ∧ Specialises φ (p.eval x') y := by
  choose c hc using hp
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact ⟨∑ l ∈ range (p.natDegree + 1), c l * w ^ l,
    Specialises.sum _ fun l _ => (hc l).mul (hx.pow l),
    Specialises.sum _ fun l _ => (hc l).mul (hx'.pow l)⟩

/-- The scalar `(a q ^ d)⁻¹` of the duality of operators of order `d`. -/
def dualScalar (d : ℕ) : AQField :=
  ((AQField.a ^ (-1 : ℤ) * AQField.q ^ (-(d : ℤ)) : AQFieldˣ) : AQField)

variable {P : ℕ → AQField}

/-- **The dual of an eventual recursion is a recursion.** -/
theorem sum_dualPoly_eq_zero  {u : ℕ → Lˣ}
    (hu : ∀ N, 0 < N → Transcendental ℚ (u N : L))
    (hsym : ∀ n : ℕ, ∃ B : ℕ, ∀ N : ℕ, B < N → Even N → ∃ y,
      Specialises (powHom (u N) (-(N : ℤ))) (P n) y ∧
        Specialises (powHom (u N) (-(N : ℤ))) (P (N - n)) y)
    {d D n₀ : ℕ} {γ : ℕ → AQField[X]} (hD : ∀ i ≤ d, (γ i).natDegree ≤ D)
    (h : ∀ n, n₀ ≤ n →
      ∑ i ∈ range (d + 1), (γ i).eval ((AQField.q : AQField) ^ n) * P (n + i) = 0) (m : ℕ) :
    ∑ j ∈ range (d + 1),
      (dualPoly (dualScalar d) D (γ (d - j))).eval ((AQField.q : AQField) ^ m) * P (m + j) = 0 := by
  refine eq_of_forall_exists_specialises (L := L) fun B => ?_
  choose b hb using hsym
  obtain ⟨B₁, hB₁⟩ := exists_bound_coeff (L := L) (range (d + 1)) γ
  let B₂ := (range (d + 1)).sup fun j => b (m + j)
  let N := 2 * (B + B₁ + B₂ + n₀ + m + d + 1)
  set v := u N with hv
  set φ := powHom v (-(N : ℤ)) with hφ
  have hterm : ∀ j ∈ range (d + 1), ∃ w,
      Specialises φ ((dualPoly (dualScalar d) D (γ (d - j))).eval ((AQField.q : AQField) ^ m) *
        P (m + j)) w ∧
      Specialises φ ((AQField.q : AQField) ^ (m * D) *
        ((γ (d - j)).eval ((AQField.q : AQField) ^ (N - m - d)) * P (N - (m + j)))) w := by
    intro j hj
    obtain ⟨y, hy, hy'⟩ := hb (m + j) N (by
      have := Finset.le_sup (f := fun j => b (m + j)) hj
      omega) ⟨B + B₁ + B₂ + n₀ + m + d + 1, by omega⟩
    have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hx : Specialises φ (dualScalar d / (AQField.q : AQField) ^ m)
        ((v : L) ^ (N - m - d)) := by
      have h1 := (specialises_zpow_mul v (-(N : ℤ)) (-1) (-(d : ℤ))).div
        ((specialises_q v (-(N : ℤ))).pow m) (pow_ne_zero _ v.ne_zero)
      have e : ((v ^ (-(N : ℤ) * -1 + -(d : ℤ)) : Lˣ) : L) / (v : L) ^ m =
          (v : L) ^ (N - m - d) := by
        rw [div_eq_iff (pow_ne_zero _ v.ne_zero), ← pow_add,
          show (-(N : ℤ) * -1 + -(d : ℤ)) = ((N - m - d + m : ℕ) : ℤ) by omega, zpow_natCast,
          Units.val_pow_eq_pow_val]
      rwa [e] at h1
    obtain ⟨z, hz, hz'⟩ := exists_specialises_eval (fun l => hB₁ v N (hu N (by omega)) (by omega) (d - j)
      (Finset.mem_range.2 (by omega)) l) hx ((specialises_q v (-(N : ℤ))).pow (N - m - d))
    refine ⟨(v : L) ^ (m * D) * (z * y), ?_,
      ((specialises_q v _).pow _).mul (hz'.mul hy')⟩
    rw [eval_dualPoly _ (hD _ (Nat.sub_le d j)) (pow_ne_zero _ (Units.ne_zero _)), ← pow_mul,
      mul_assoc]
    exact ((specialises_q v _).pow _).mul (hz.mul hy)
  choose! w hw hw' using hterm
  refine ⟨v, -(N : ℤ), 0, hu N (by omega), by simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega, ?_,
    Specialises.zero⟩
  have h1 := Specialises.sum _ hw
  have h2 := Specialises.sum _ hw'
  have h0 : ∑ j ∈ range (d + 1), (AQField.q : AQField) ^ (m * D) *
      ((γ (d - j)).eval ((AQField.q : AQField) ^ (N - m - d)) * P (N - (m + j))) = 0 := by
    rw [← Finset.mul_sum, ← Finset.sum_range_reflect]
    refine mul_eq_zero_of_right _ ((Finset.sum_congr rfl fun j hj => ?_).trans
      (h (N - m - d) (by omega)))
    have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show d - (d + 1 - 1 - j) = j by omega,
      show N - (m + (d + 1 - 1 - j)) = N - m - d + j by omega]
  rw [h0] at h2
  rwa [h2.unique Specialises.zero] at h1

/-- **An eventual recursion is a recursion.** -/
theorem isRecursion_of_eventually  {u : ℕ → Lˣ}
    (hu : ∀ N, 0 < N → Transcendental ℚ (u N : L))
    (hsym : ∀ n : ℕ, ∃ B : ℕ, ∀ N : ℕ, B < N → Even N → ∃ y,
      Specialises (powHom (u N) (-(N : ℤ))) (P n) y ∧
        Specialises (powHom (u N) (-(N : ℤ))) (P (N - n)) y)
    {α : AQField[X][X]} {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → (α.sum fun i c => c.eval ((AQField.q : AQField) ^ n) • P (n + i)) = 0) :
    QHolonomic.IsRecursion (AQField.q : AQField) P α := by
  let D := (range (α.natDegree + 1)).sup fun i => (α.coeff i).natDegree
  have hD : ∀ i ≤ α.natDegree, (α.coeff i).natDegree ≤ D := fun i hi =>
    Finset.le_sup (f := fun i => (α.coeff i).natDegree) (Finset.mem_range.2 (by omega))
  have e : ∀ n, (α.sum fun i c => c.eval ((AQField.q : AQField) ^ n) • P (n + i)) =
      ∑ i ∈ range (α.natDegree + 1), (α.coeff i).eval ((AQField.q : AQField) ^ n) * P (n + i) :=
    fun n => sum_over_range α fun _ => by simp
  simp only [QHolonomic.IsRecursion, e] at h ⊢
  intro n
  have h1 := sum_dualPoly_eq_zero hu hsym (fun i hi => natDegree_dualPoly_le (dualScalar _)
    (hD (α.natDegree - i) (Nat.sub_le _ _))) (n₀ := 0)
    (fun m _ => sum_dualPoly_eq_zero hu hsym hD h m) n
  have hc : dualScalar α.natDegree ^ D ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  refine (mul_eq_zero.1 ?_).resolve_left hc
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans h1
  have hi' : i ≤ α.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show α.natDegree - (α.natDegree - i) = i by omega, dualPoly_dualPoly _ (hD i hi'), eval_mul,
    eval_C, mul_assoc]

end Homfly.SymColour
