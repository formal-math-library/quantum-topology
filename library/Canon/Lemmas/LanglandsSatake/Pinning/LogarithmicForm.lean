import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A logarithmic form is not exact

Let `A` be the localisation of a polynomial ring in characteristic zero at a nonzero polynomial,
with derivations extending the partial derivatives. For a non-constant polynomial `G` the form
`dG/G` is not the differential of an element of `A`, and the elements with vanishing differential
are the constants. Both reduce to one variable by restriction to lines, where they follow by
comparing degrees.

## Main results

* `LanglandsSatake.eq_zero_of_mul_derivation_eq`: `G dₗa = c ∂ₗG` for all `l` forces `c = 0`.
* `LanglandsSatake.exists_algebraMap_eq_of_derivation_eq_zero`: the constants.
-/

noncomputable section

namespace LanglandsSatake

section Univariate

open Polynomial

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
theorem coeff_X_mul_derivative (p : k[X]) (n : ℕ) :
    (X * derivative p).coeff n = n * p.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

omit [CharZero k] in
theorem natDegree_X_mul_derivative_le (p : k[X]) :
    (X * derivative p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt hn, mul_zero]

omit [CharZero k] in
/-- The coefficient in the degree `deg p + deg q` of `q θp - p θq`, for `θ = X d/dX`. -/
theorem coeff_wronskian (p q : k[X]) :
    (q * (X * derivative p) - p * (X * derivative q)).coeff (q.natDegree + p.natDegree) =
      (p.natDegree - q.natDegree : k) * p.leadingCoeff * q.leadingCoeff := by
  rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_X_mul_derivative_le p),
    add_comm q.natDegree, coeff_mul_add_eq_of_natDegree_le le_rfl
      (natDegree_X_mul_derivative_le q), coeff_X_mul_derivative, coeff_X_mul_derivative]
  simp only [leadingCoeff]
  ring

/-- Polynomials with the same logarithmic derivative have the same degree. -/
theorem natDegree_eq_of_mul_derivative_eq {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q * derivative p = p * derivative q) : p.natDegree = q.natDegree := by
  have := coeff_wronskian p q
  rw [show q * (X * derivative p) - p * (X * derivative q) = 0 by linear_combination X * h,
    coeff_zero] at this
  simpa [sub_eq_zero, hp, hq] using this.symm

/-- Polynomials with the same logarithmic derivative are proportional. -/
theorem eval_mul_eval_eq_of_mul_derivative_eq {p q : k[X]}
    (h : q * derivative p = p * derivative q) (a b : k) :
    p.eval a * q.eval b = p.eval b * q.eval a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hr : C q.leadingCoeff * p - C p.leadingCoeff * q = 0 := by
    by_contra hr
    have hd := natDegree_eq_of_mul_derivative_eq hr hq (by
      simp only [derivative_sub, derivative_C_mul]
      linear_combination C q.leadingCoeff * h)
    have h0 : (C q.leadingCoeff * p - C p.leadingCoeff * q).coeff q.natDegree = 0 := by
      rw [coeff_sub, coeff_C_mul, coeff_C_mul]
      nth_rw 1 [← natDegree_eq_of_mul_derivative_eq hp hq h]
      simp only [coeff_natDegree]
      ring
    rw [← hd, coeff_natDegree, leadingCoeff_eq_zero] at h0
    exact hr h0
  have e := fun x => congrArg (eval x) hr
  simp only [eval_sub, eval_mul, eval_C, eval_zero] at e
  refine mul_left_cancel₀ (leadingCoeff_ne_zero.2 hq) ?_
  linear_combination q.eval b * e a - q.eval a * e b

/-- A non-constant polynomial has no rational function as logarithm. -/
theorem eq_zero_of_mul_wronskian_eq {g p q : k[X]} {c : k} (hg : g.natDegree ≠ 0) (hq : q ≠ 0)
    (h : g * (q * derivative p - p * derivative q) = C c * derivative g * q ^ 2) : c = 0 := by
  by_contra hc
  set V := q * (X * derivative p) - p * (X * derivative q)
  have hV : g * V = C c * (X * derivative g) * q ^ 2 := by
    linear_combination X * h
  have hθ : (X * derivative g).coeff g.natDegree ≠ 0 := by
    rw [coeff_X_mul_derivative, coeff_natDegree]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hg)
      (leadingCoeff_ne_zero.2 fun h0 => hg (by simp [h0]))
  have hθ0 : X * derivative g ≠ 0 := fun h0 => hθ (by simp [h0])
  have hV0 : V ≠ 0 := fun h0 => by simp [h0, hc, hθ0, hq] at hV
  have hdeg : V.natDegree = 2 * q.natDegree := by
    have := congrArg natDegree hV
    rw [natDegree_mul (fun h0 => hg (by simp [h0])) hV0,
      natDegree_mul (mul_ne_zero (C_ne_zero.2 hc) hθ0) (pow_ne_zero 2 hq), natDegree_C_mul hc,
      natDegree_pow, le_antisymm (natDegree_X_mul_derivative_le g) (le_natDegree_of_ne_zero hθ)]
      at this
    omega
  have hp : p ≠ 0 := fun h0 => hV0 (by simp [V, h0])
  have hle : V.natDegree ≤ q.natDegree + p.natDegree :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_mul_derivative_le p) _))
      ((natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_X_mul_derivative_le q) _)).trans
        (add_comm _ _).le))
  have hcoeff := coeff_wronskian p q
  rw [hdeg] at hle
  rcases (show q.natDegree ≤ p.natDegree by omega).eq_or_lt with h' | h'
  · refine leadingCoeff_ne_zero.2 hV0 ?_
    rw [← coeff_natDegree, hdeg, two_mul]
    nth_rw 2 [h']
    rw [hcoeff, h', sub_self, zero_mul, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (show V.natDegree < q.natDegree + p.natDegree by omega)]
      at hcoeff
    simp [hp, hq, sub_eq_zero, h'.ne'] at hcoeff

end Univariate

section Several

open MvPolynomial

variable {σ k : Type*} [Fintype σ] [Field k]

/-- The restriction of polynomials to the line through `x` in direction `v`. -/
def lineRestriction (x v : σ → k) : MvPolynomial σ k →ₐ[k] Polynomial k :=
  aeval fun l => Polynomial.C (x l) + Polynomial.C (v l) * Polynomial.X

omit [Fintype σ] in
theorem eval_lineRestriction (x v : σ → k) (t : k) (p : MvPolynomial σ k) :
    (lineRestriction x v p).eval t = eval (fun l => x l + v l * t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineRestriction]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    simp [lineRestriction]

/-- The chain rule along a line. -/
theorem derivative_lineRestriction (x v : σ → k) (p : MvPolynomial σ k) :
    Polynomial.derivative (lineRestriction x v p) =
      ∑ l, Polynomial.C (v l) * lineRestriction x v (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineRestriction]
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : lineRestriction x v (X i) = Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X :=
      aeval_X _ i
    have h : ∀ l, Polynomial.C (v l) * lineRestriction x v (pderiv l (p * X i)) =
        Polynomial.C (v l) * lineRestriction x v (pderiv l p) * lineRestriction x v (X i) +
          if l = i then lineRestriction x v p * Polynomial.C (v i) else 0 := fun l => by
      rcases eq_or_ne l i with rfl | hne
      · simp
        ring
      · simp [pderiv_X_of_ne hne.symm, hne]
        ring
    rw [map_mul, Polynomial.derivative_mul, hp, Finset.sum_mul]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [hX]

variable [CharZero k] {F : MvPolynomial σ k} (hF : F ≠ 0) {A : Type*} [CommRing A]
  [Algebra (MvPolynomial σ k) A] [IsLocalization.Away F A] [Algebra k A]
  [IsScalarTower k (MvPolynomial σ k) A] (δ : σ → Derivation k A A)
  (hδ : ∀ l p, δ l (algebraMap (MvPolynomial σ k) A p) = algebraMap _ A (pderiv l p))

include hδ in
omit [IsScalarTower k (MvPolynomial σ k) A] [Fintype σ] [CharZero k] [IsLocalization.Away F A] in
/-- The quotient rule. -/
theorem mul_sq_derivation {a : A} {p q : MvPolynomial σ k}
    (ha : a * algebraMap _ A q = algebraMap _ A p) (l : σ) :
    δ l a * algebraMap _ A q ^ 2 =
      algebraMap _ A (q * pderiv l p - p * pderiv l q) := by
  have h := congrArg (δ l) ha
  rw [Derivation.leibniz, hδ, hδ, smul_eq_mul, smul_eq_mul] at h
  rw [map_sub, map_mul, map_mul]
  linear_combination algebraMap (MvPolynomial σ k) A q * h -
    algebraMap (MvPolynomial σ k) A (pderiv l q) * ha

include hF hδ in
/-- A non-constant polynomial `G` has no logarithm: `G δₗ a = c ∂ₗ G` for all `l` forces
`c = 0`. -/
theorem eq_zero_of_mul_derivation_eq {G : MvPolynomial σ k} (hG : ∀ r, G ≠ C r) {a : A} {c : k}
    (h : ∀ l, algebraMap _ A G * δ l a = c • algebraMap _ A (pderiv l G)) : c = 0 := by
  obtain ⟨N, p, hp⟩ := IsLocalization.Away.surj F a
  rw [← map_pow] at hp
  have hinj : Function.Injective (algebraMap (MvPolynomial σ k) A) :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hF)
  have heq : ∀ l, G * (F ^ N * pderiv l p - p * pderiv l (F ^ N)) =
      C c * pderiv l G * (F ^ N) ^ 2 := fun l => hinj <| by
    rw [map_mul, ← mul_sq_derivation δ hδ hp l, map_mul, map_mul, map_pow _ (F ^ N) 2,
      show algebraMap (MvPolynomial σ k) A (C c) = algebraMap k A c from
        (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) A c).symm]
    have h' := h l
    rw [Algebra.smul_def] at h'
    linear_combination algebraMap (MvPolynomial σ k) A (F ^ N) ^ 2 * h'
  obtain ⟨x, hx⟩ : ∃ x, eval x (F ^ N) ≠ 0 := by
    by_contra! h0
    exact pow_ne_zero N hF (MvPolynomial.funext fun x => by rw [h0, map_zero])
  obtain ⟨y, hy⟩ : ∃ y, eval y G ≠ eval x G := by
    by_contra! h0
    exact hG (eval x G) (MvPolynomial.funext fun y => by rw [h0, eval_C])
  set v := fun l => y l - x l
  set φ := lineRestriction x v
  have h0 : ∀ P, (φ P).eval 0 = eval x P := fun P => by simp [φ, eval_lineRestriction]
  have h1 : ∀ P, (φ P).eval 1 = eval y P := fun P => by simp [φ, eval_lineRestriction, v]
  refine eq_zero_of_mul_wronskian_eq (g := φ G) (p := φ p) (q := φ (F ^ N)) (fun hd => hy ?_)
    (fun hq => hx (by rw [← h0, hq, Polynomial.eval_zero])) ?_
  · rw [← h0, ← h1, Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp
  simp only [φ, derivative_lineRestriction, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := congrArg φ (heq l)
  simp only [map_mul, map_sub, map_pow φ (F ^ N) 2,
    show φ (C c) = Polynomial.C c from φ.commutes c] at hl
  linear_combination Polynomial.C (v l) * hl

include hF hδ in
/-- The elements with vanishing differential are constant. -/
theorem exists_algebraMap_eq_of_derivation_eq_zero {a : A} (h : ∀ l, δ l a = 0) :
    ∃ r : k, a = algebraMap k A r := by
  obtain ⟨N, p, hp⟩ := IsLocalization.Away.surj F a
  rw [← map_pow] at hp
  have hinj : Function.Injective (algebraMap (MvPolynomial σ k) A) :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hF)
  have heq : ∀ l, F ^ N * pderiv l p = p * pderiv l (F ^ N) := fun l => by
    refine sub_eq_zero.1 (hinj ?_)
    rw [← mul_sq_derivation δ hδ hp l, h, zero_mul, map_zero]
  obtain ⟨x, hx⟩ : ∃ x, eval x (F ^ N) ≠ 0 := by
    by_contra! h0
    exact pow_ne_zero N hF (MvPolynomial.funext fun x => by rw [h0, map_zero])
  have hq : p = C (eval x p / eval x (F ^ N)) * F ^ N := MvPolynomial.funext fun y => by
    set v := fun l => y l - x l
    set φ := lineRestriction x v
    have h0 : ∀ P, (φ P).eval 0 = eval x P := fun P => by simp [φ, eval_lineRestriction]
    have h1 : ∀ P, (φ P).eval 1 = eval y P := fun P => by simp [φ, eval_lineRestriction, v]
    have := eval_mul_eval_eq_of_mul_derivative_eq (p := φ p) (q := φ (F ^ N)) (by
      simp only [φ, derivative_lineRestriction, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl := congrArg φ (heq l)
      simp only [map_mul] at hl
      linear_combination Polynomial.C (v l) * hl) 0 1
    rw [h0, h0, h1, h1] at this
    rw [map_mul, eval_C, div_mul_eq_mul_div, eq_div_iff hx, this]
  refine ⟨eval x p / eval x (F ^ N), ?_⟩
  have hu : IsUnit (algebraMap (MvPolynomial σ k) A (F ^ N)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit F).pow N
  refine hu.mul_right_cancel ?_
  rw [hp, IsScalarTower.algebraMap_apply k (MvPolynomial σ k) A, ← map_mul]
  exact congrArg _ hq

end Several

end LanglandsSatake
