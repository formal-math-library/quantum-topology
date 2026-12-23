/-
Invariant polynomials on square matrices and their values on diagonal matrices.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Invariant polynomials on matrices

The derivation `ad (E_ab)` of the polynomials in the entries of an `n × n` matrix is the derivative
along `X ↦ E_ab X - X E_ab`. A polynomial killed by all of them is determined by its values on
diagonal matrices, in characteristic zero.

## Main definitions and results

* `MatrixInvariant.adDerivation`
* `MatrixInvariant.eq_zero_of_restrict_eq_zero`: injectivity of the restriction to diagonals.
-/

noncomputable section

open Finset MvPolynomial

namespace MatrixInvariant

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]

omit [Fintype ι] in
/-- Two partial derivatives commute. -/
theorem pderiv_comm (u v : ι × ι) (p : MvPolynomial (ι × ι) K) :
    pderiv u (pderiv v p) = pderiv v (pderiv u p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      apply_ite (pderiv u (R := K)), apply_ite (pderiv v (R := K)), pderiv_one, map_zero, ite_self,
      mul_zero, zero_add]
    ring

/-- The derivative along `X ↦ E_ab X - X E_ab`. -/
def adDerivation (a b : ι) : Derivation K (MvPolynomial (ι × ι) K) (MvPolynomial (ι × ι) K) :=
  ∑ d : ι, ((X (b, d) : MvPolynomial (ι × ι) K) • pderiv (a, d) -
    (X (d, a) : MvPolynomial (ι × ι) K) • pderiv (d, b))

omit [DecidableEq ι] in
theorem adDerivation_apply (a b : ι) (p : MvPolynomial (ι × ι) K) :
    adDerivation a b p = ∑ d, (X (b, d) * pderiv (a, d) p - X (d, a) * pderiv (d, b) p) := by
  rw [adDerivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- The restriction of a polynomial to diagonal matrices. -/
def restrict : MvPolynomial (ι × ι) K →ₐ[K] MvPolynomial ι K :=
  aeval fun p => if p.1 = p.2 then X p.1 else 0

omit [Fintype ι] in
@[simp]
theorem restrict_X (p : ι × ι) :
    (restrict (X p : MvPolynomial (ι × ι) K)) = if p.1 = p.2 then X p.1 else 0 :=
  aeval_X _ p

omit [Fintype ι] in
/-- The restriction commutes with the derivatives along the diagonal. -/
theorem restrict_pderiv_self (a : ι) (p : MvPolynomial (ι × ι) K) :
    restrict (pderiv (a, a) p) = pderiv a (restrict p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [restrict]
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp =>
    rcases c with ⟨i, j⟩
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul, hp, restrict_X]
    congr 1
    · congr 1
      by_cases hij : i = j
      · subst hij
        simp [pderiv_X, Pi.single_apply, Prod.ext_iff, apply_ite (restrict (ι := ι) (K := K))]
      · rw [if_neg hij, pderiv_X_of_ne (fun e => hij (by simp_all)), map_zero, map_zero]

/-- The derivative along `E_ab` at a diagonal matrix. -/
theorem restrict_adDerivation (a b : ι) (p : MvPolynomial (ι × ι) K) :
    restrict (adDerivation a b p) = (X b - X a) * restrict (pderiv (a, b) p) := by
  rw [adDerivation_apply, map_sum]
  simp only [map_sub, map_mul, restrict_X, ite_mul, zero_mul, sum_sub_distrib]
  rw [sum_ite_eq, sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)]
  ring

/-- The iterated derivatives. -/
def iteratedPDeriv (l : List (ι × ι)) (p : MvPolynomial (ι × ι) K) : MvPolynomial (ι × ι) K :=
  l.foldr (fun v q => pderiv v q) p

/-- The derivations along the brackets map iterated derivatives of an invariant polynomial into
combinations of derivatives of the same order. -/
theorem adDerivation_iteratedPDeriv_mem {p : MvPolynomial (ι × ι) K} {a b : ι}
    (hp : adDerivation a b p = 0) (l : List (ι × ι)) :
    adDerivation a b (iteratedPDeriv l p) ∈
      Submodule.span K (Set.range fun m : {m : List (ι × ι) // m.length = l.length} =>
        iteratedPDeriv m.1 p) := by
  induction l with
  | nil => simp [iteratedPDeriv, hp]
  | cons v l ih =>
    set S := Submodule.span K (Set.range fun m : {m : List (ι × ι) // m.length = (v :: l).length} =>
      iteratedPDeriv m.1 p)
    set q := iteratedPDeriv l p
    have hS : ∀ y, y ∈ Submodule.span K (Set.range
        fun m : {m : List (ι × ι) // m.length = l.length} => iteratedPDeriv m.1 p) →
        pderiv v y ∈ S := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨m, rfl⟩ := hy
        exact Submodule.subset_span ⟨⟨v :: m.1, by simp [m.2]⟩, rfl⟩
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul r y _ hy => rw [Derivation.map_smul]; exact S.smul_mem _ hy
    have hstep : adDerivation a b (pderiv v q) = pderiv v (adDerivation a b q) -
        ∑ d, (pderiv v (X (b, d)) * pderiv (a, d) q - pderiv v (X (d, a)) * pderiv (d, b) q) := by
      rw [adDerivation_apply, adDerivation_apply, map_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, pderiv_comm v (a, d), pderiv_comm v (d, b)]
      ring
    change adDerivation a b (pderiv v q) ∈ S
    rw [hstep]
    refine sub_mem (hS _ ih) (sum_mem fun d _ => ?_)
    refine sub_mem ?_ ?_ <;>
    · rw [pderiv_X, Pi.single_apply]
      split_ifs
      · rw [one_mul]
        exact Submodule.subset_span ⟨⟨_ :: l, by simp⟩, rfl⟩
      · rw [zero_mul]
        exact zero_mem _

variable [IsDomain K] [CharZero K]

/-- **An invariant polynomial with zero restriction to the diagonal matrices is zero.** -/
theorem eq_zero_of_restrict_eq_zero {p : MvPolynomial (ι × ι) K}
    (hinv : ∀ a b, a ≠ b → adDerivation a b p = 0) (h0 : restrict p = 0) : p = 0 := by
  have hl : ∀ k, ∀ l : List (ι × ι), l.length = k → restrict (iteratedPDeriv l p) = 0 := by
    intro k
    induction k with
    | zero =>
      intro l hl
      rw [List.length_eq_zero_iff.1 hl]
      exact h0
    | succ k ih =>
      rintro (_ | ⟨⟨a, b⟩, l⟩) hl
      · simp at hl
      have hl' : l.length = k := by simpa using hl
      change restrict (pderiv (a, b) (iteratedPDeriv l p)) = 0
      rcases eq_or_ne a b with rfl | hab
      · rw [restrict_pderiv_self, ih l hl', map_zero]
      have hzero : ∀ y, y ∈ Submodule.span K (Set.range
          fun m : {m : List (ι × ι) // m.length = l.length} => iteratedPDeriv m.1 p) →
          restrict y = 0 := fun y hy => by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨m, rfl⟩ := hy
          exact ih m.1 (m.2.trans hl')
        | zero => simp
        | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
        | smul r y _ hy => rw [map_smul, hy, smul_zero]
      have h := hzero _ (adDerivation_iteratedPDeriv_mem (hinv a b hab) l)
      rw [restrict_adDerivation] at h
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (X_injective.ne hab.symm))
  by_contra hp
  obtain ⟨e, he⟩ := ne_zero_iff.1 hp
  suffices H : ∀ (k : ℕ) (e : ι × ι →₀ ℕ), e.degree = k → ∀ q : MvPolynomial (ι × ι) K,
      (∀ l, constantCoeff (iteratedPDeriv l q) = 0) → coeff e q = 0 by
    refine he (H _ e rfl p fun l => ?_)
    have h := congrArg constantCoeff (hl _ l rfl)
    rw [map_zero] at h
    rw [← h, restrict]
    induction iteratedPDeriv l p using MvPolynomial.induction_on with
    | C r => simp
    | add q q' hq hq' => simp [hq, hq']
    | mul_X q c hq => simp [apply_ite constantCoeff]
  intro k
  induction k with
  | zero =>
    intro e hk q hq
    rw [(Finsupp.degree_eq_zero_iff e).1 hk]
    exact hq []
  | succ k ih =>
    intro e hk q hq
    obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [show e = 0 from Finsupp.ext hc] at hk
      simp at hk
    have hle : Finsupp.single v 1 ≤ e := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv)
    set e' := e - Finsupp.single v 1
    have he : e' + Finsupp.single v 1 = e := tsub_add_cancel_of_le hle
    have hdeg : e'.degree = k := by
      have := congrArg Finsupp.degree he
      rw [map_add, Finsupp.degree_single, hk] at this
      omega
    have h := ih e' hdeg (pderiv v q) fun l => by
      have : iteratedPDeriv l (pderiv v q) = iteratedPDeriv (l ++ [v]) q := by
        simp [iteratedPDeriv, List.foldr_append]
      rw [this]
      exact hq _
    rw [coeff_pderiv, he] at h
    exact (mul_eq_zero.1 h).resolve_right (Nat.cast_add_one_ne_zero _)

end MatrixInvariant

end
