import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Smooth.Basic

/-!
# The cuspidal cubic

The functions on the cuspidal cubic `y² = x³` over a field are the polynomials in `t` without
linear term, with `x = t²` and `y = t³`.  They form a domain of finite type and dimension one that
is not smooth.

## Main definitions and results

* `CuspidalCubic.functions k`: the algebra;
* `CuspidalCubic.not_formallySmooth`: the cusp is singular;
* `CuspidalCubic.finiteType`, `CuspidalCubic.ringKrullDim_functions`: it is a curve.
-/

noncomputable section

open Polynomial

namespace CuspidalCubic

variable (k : Type*) [Field k]

/-- The functions on the cuspidal cubic, as polynomials in its parameter `t`. -/
def functions : Subalgebra k k[X] where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at *
    simp [mul_coeff_one, hp, hq]
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hp, hq]
  algebraMap_mem' r := by simp

variable {k}

theorem mem_functions {p : k[X]} : p ∈ functions k ↔ p.coeff 1 = 0 := Iff.rfl

/-- The powers of `t` from the second on are functions. -/
theorem X_pow_mem {n : ℕ} (hn : n ≠ 1) : (X ^ n : k[X]) ∈ functions k := by
  rw [mem_functions, coeff_X_pow, if_neg hn.symm]

variable (k)

/-- The polynomials up to order three. -/
abbrev Jet : Type _ := k[X] ⧸ Ideal.span {(X ^ 3 : k[X])}

/-- The ideal of the terms of order two. -/
abbrev topTerms : Ideal (Jet k) := Ideal.span {Ideal.Quotient.mk _ (X ^ 2 : k[X])}

theorem topTerms_sq : topTerms k ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨X, by ring⟩

/-- The terms of a polynomial up to order one. -/
def jet : k[X] →+* Jet k ⧸ topTerms k := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _)

/-- The arc `x = 0`, `y = e` on the cubic, up to terms of order one. -/
def arc : functions k →ₐ[k] Jet k ⧸ topTerms k :=
  AlgHom.ofLinearMap
    { toFun p := jet k (C (p.1.coeff 0) + C (p.1.coeff 3) * X)
      map_add' p q := by
        rw [← map_add]
        congr 1
        simp only [Subalgebra.coe_add, coeff_add, C_add]
        ring
      map_smul' c p := by
        refine Eq.trans ?_ (Algebra.smul_def c _).symm
        change _ = jet k (C c) * _
        rw [← map_mul]
        congr 1
        simp only [Subalgebra.coe_smul, coeff_smul, smul_eq_mul, C_mul]
        ring }
    ((congrArg (jet k) (by simp [coeff_one])).trans (map_one _))
    (fun p q => by
      have hp := mem_functions.1 p.2
      have hq := mem_functions.1 q.2
      have h3 : (p.1 * q.1).coeff 3 = p.1.coeff 0 * q.1.coeff 3 + p.1.coeff 3 * q.1.coeff 0 := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [Finset.sum_range_succ, hp, hq]
      change jet k _ = jet k _ * jet k _
      rw [← map_mul]
      refine Ideal.Quotient.eq.2 ?_
      rw [← map_sub, Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk _ (- C (p.1.coeff 3 * q.1.coeff 3)), ?_⟩
      rw [← map_mul]
      congr 1
      simp only [Subalgebra.coe_mul, mul_coeff_zero, h3, C_mul, C_add]
      ring)

/-- **The cuspidal cubic is singular**: the arc does not extend to the next order. -/
theorem not_formallySmooth : ¬ Algebra.FormallySmooth k (functions k) := by
  intro _
  obtain ⟨F, hF⟩ := Algebra.FormallySmooth.exists_lift (topTerms k) ⟨2, topTerms_sq k⟩ (arc k)
  let x : functions k := ⟨X ^ 2, X_pow_mem (by norm_num)⟩
  let y : functions k := ⟨X ^ 3, X_pow_mem (by norm_num)⟩
  let τ : Jet k := Ideal.Quotient.mk _ X
  have hτ : τ ^ 3 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hx : ∃ a, F x = τ ^ 2 * a := by
    have h := AlgHom.congr_fun hF x
    change Ideal.Quotient.mk _ (F x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ _) at h
    have h0 : (C ((X ^ 2 : k[X]).coeff 0) + C ((X ^ 2 : k[X]).coeff 3) * X) = (0 : k[X]) := by
      simp [coeff_X_pow]
    rw [h0, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    exact h
  have hy : ∃ b, F y = τ + τ ^ 2 * b := by
    have h := AlgHom.congr_fun hF y
    change Ideal.Quotient.mk _ (F y) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ _) at h
    have h0 : (C ((X ^ 3 : k[X]).coeff 0) + C ((X ^ 3 : k[X]).coeff 3) * X) = (X : k[X]) := by
      simp [coeff_X_pow]
    rw [h0, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by rw [← sub_eq_iff_eq_add', hb]; rfl⟩
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hxy : x ^ 3 = y ^ 2 := Subtype.ext (by change (X ^ 2) ^ 3 = (X ^ 3) ^ 2; ring)
  have h := congrArg F hxy
  rw [map_pow, map_pow, ha, hb] at h
  have h2 : τ ^ 2 = 0 := by
    have e1 : (τ ^ 2 * a) ^ 3 = 0 := by
      have : (τ ^ 2 * a) ^ 3 = τ ^ 3 * (τ ^ 3 * a ^ 3) := by ring
      rw [this, hτ, zero_mul]
    have e2 : (τ + τ ^ 2 * b) ^ 2 = τ ^ 2 + τ ^ 3 * (2 * b + τ * b ^ 2) := by ring
    rw [e1, e2, hτ, zero_mul, add_zero] at h
    exact h.symm
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
  exact one_ne_zero ((coeff_X_pow_self 2).symm.trans (h2 2 (by norm_num)))

/-- The cubic in the plane. -/
def toFunctions : MvPolynomial (Fin 2) k →ₐ[k] functions k :=
  MvPolynomial.aeval ![⟨X ^ 2, X_pow_mem (by norm_num)⟩, ⟨X ^ 3, X_pow_mem (by norm_num)⟩]

theorem toFunctions_surjective : Function.Surjective (toFunctions k) := by
  have hmon : ∀ n ≠ 1, ∃ q, ((toFunctions k q : functions k) : k[X]) = X ^ n := by
    intro n hn
    obtain ⟨a, b, rfl⟩ : ∃ a b, n = 2 * a + 3 * b := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ⟨m, 0, by ring⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
        exact ⟨m, 1, by omega⟩
    refine ⟨MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b, ?_⟩
    simp [toFunctions, pow_add, pow_mul]
  rintro ⟨p, hp⟩
  choose! q hq using hmon
  refine ⟨∑ n ∈ p.support, p.coeff n • q n, Subtype.ext ?_⟩
  refine Eq.trans ?_ p.as_sum_support_C_mul_X_pow.symm
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 : n ≠ 1 := fun h => (mem_support_iff.1 hn) (h ▸ mem_functions.1 hp)
  rw [map_smul, Subalgebra.coe_smul, hq n h1, smul_eq_C_mul]

/-- The cuspidal cubic is of finite type. -/
theorem finiteType : Algebra.FiniteType k (functions k) :=
  Algebra.FiniteType.of_surjective (toFunctions k) (toFunctions_surjective k)

/-- The cuspidal cubic has dimension one. -/
theorem ringKrullDim_functions : ringKrullDim (functions k) = 1 := by
  have hr : (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) k) ≠ 0 :=
    fun h => by simpa using congrArg (MvPolynomial.eval ![0, 1]) h
  have h := ringKrullDim_succ_le_of_surjective (toFunctions k).toRingHom
    (toFunctions_surjective k) (mem_nonZeroDivisors_of_ne_zero hr) (by
      refine Subtype.ext ?_
      simp [toFunctions]
      ring)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin] at h
  have h0 : ringKrullDim (functions k) ≠ 0 := fun h0 => by
    have := ringKrullDimZero_iff_ringKrullDim_eq_zero.2 h0
    obtain ⟨q, hq⟩ := (Ring.KrullDimLE.isField_of_isDomain (R := functions k)).mul_inv_cancel
      (a := ⟨X ^ 2, X_pow_mem (by norm_num)⟩)
        fun h => pow_ne_zero 2 X_ne_zero (congrArg Subtype.val h)
    have := congrArg (fun p : functions k => p.1.coeff 0) hq
    simp [mul_coeff_zero] at this
  have h1 := ringKrullDim_nonneg_of_nontrivial (R := functions k)
  generalize ringKrullDim (functions k) = d at h h0 h1
  induction d using WithBot.recBotCoe with
  | bot => simp at h1
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe n =>
      have h2 : n + 1 ≤ 2 := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h)
      have h3 : n ≠ 0 := by exact_mod_cast h0
      obtain rfl : n = 1 := by omega
      rfl

end CuspidalCubic

end
