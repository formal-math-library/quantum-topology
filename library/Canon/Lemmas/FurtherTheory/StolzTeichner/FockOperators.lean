import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordOperators
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Operators that belong to the Fourier modes

The Fourier modes on a circle act on a Fock space with the relations of a Clifford algebra: those
with a positive number create, those with a negative number annihilate.

## Main results

* `FurtherTheory.exists_clifford_fourier`: the representation, with an operator that belongs to
  multiplication of the Fourier coefficients by the powers of a number.
-/

open MeasureTheory
open scoped symmDiff lp InnerProductSpace ComplexConjugate

noncomputable section

namespace FurtherTheory

section

variable {q : ℂ} (hq : 1 ≤ ‖q‖)

/-- The operator that multiplies the basis vector of a finite set by the product of the numbers
`q⁻¹ ^ k` for its elements `k`. -/
def weight : ℓ²(Finset ℕ, ℂ) →L[ℂ] ℓ²(Finset ℕ, ℂ) :=
  diagonal (fun s => ∏ k ∈ s, q⁻¹ ^ k) fun s => by
    rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq)

theorem creation_mul_weight (k : ℕ) : creation k * weight hq = q ^ k • (weight hq * creation k) :=
  ContinuousLinearMap.ext fun f => lp.ext <| funext fun s => by
    have hq0 : q ≠ 0 := by
      rintro rfl
      norm_num at hq
    change creation k (weight hq f) s = q ^ k * ((∏ k ∈ s, q⁻¹ ^ k) * creation k f s)
    rw [creation_apply, creation_apply, weight, diagonal_apply]
    by_cases hk : k ∈ s
    · have e : s ∆ {k} = s.erase k := by
        ext x
        by_cases hx : x = k <;> simp_all [Finset.mem_symmDiff]
      rw [if_pos hk, e, ← Finset.prod_erase_mul s _ hk, inv_pow]
      field_simp
    · simp [hk]

theorem star_creation_mul_weight (k : ℕ) :
    star (creation k) * weight hq = q⁻¹ ^ k • (weight hq * star (creation k)) :=
  ContinuousLinearMap.ext fun f => lp.ext <| funext fun s => by
    change star (creation k) (weight hq f) s =
      q⁻¹ ^ k * ((∏ k ∈ s, q⁻¹ ^ k) * star (creation k) f s)
    rw [star_creation_apply, star_creation_apply, weight, diagonal_apply]
    by_cases hk : k ∈ s
    · simp [hk]
    · have e : s ∆ {k} = insert k s := by
        ext x
        by_cases hx : x = k <;> simp_all [Finset.mem_symmDiff]
      rw [if_neg hk, e, Finset.prod_insert hk]
      ring

end

/-- The numbers `1`, `0` and `√½` for positive and negative integers and zero. -/
def positivePart (n : ℤ) : ℂ := if n = 0 then ((√2 : ℝ) : ℂ)⁻¹ else if 0 < n then 1 else 0

theorem positivePart_mul_self_add (n : ℤ) :
    positivePart n * positivePart n + positivePart (-n) * positivePart (-n) = 1 := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [positivePart, h.ne, h.not_gt, h]
  · simp [positivePart, ← _root_.mul_inv, h2]
    norm_num
  · simp [positivePart, h.ne', h.not_gt, h]

theorem positivePart_mul_neg {n : ℤ} (h : n ≠ 0) : positivePart n * positivePart (-n) = 0 := by
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [positivePart, h, h', h'.not_gt]

/-- The operator that belongs to the Fourier mode with the number `n`. -/
def modeOperator (n : ℤ) : ℓ²(Finset ℕ, ℂ) →L[ℂ] ℓ²(Finset ℕ, ℂ) :=
  positivePart n • creation n.natAbs + positivePart (-n) • star (creation n.natAbs)

theorem star_modeOperator (n : ℤ) : star (modeOperator n) = modeOperator (-n) := by
  have h (n) : star (positivePart n) = positivePart n := by
    rw [positivePart]
    split_ifs <;> simp
  rw [modeOperator, modeOperator, star_add, star_smul, star_smul, star_star, h, h, neg_neg,
    Int.natAbs_neg, add_comm]

theorem modeOperator_anticommute (n k : ℤ) :
    modeOperator n * modeOperator k + modeOperator k * modeOperator n =
      if n + k = 0 then 1 else 0 := by
  have e (α β γ δ : ℂ) (a a' b b' : ℓ²(Finset ℕ, ℂ) →L[ℂ] ℓ²(Finset ℕ, ℂ)) :
      (α • a + β • a') * (γ • b + δ • b') + (γ • b + δ • b') * (α • a + β • a') =
        (α * γ) • (a * b + b * a) + (β * δ) • (a' * b' + b' * a') +
          ((β * γ) • (a' * b + b * a') + (α * δ) • (b' * a + a * b')) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm]
    module
  rw [modeOperator, modeOperator, e, ← star_mul, ← star_mul, ← star_add, creation_mul_add,
    creation_mul_add, star_zero, smul_zero, smul_zero, add_zero, zero_add, star_creation_mul_add,
    star_creation_mul_add]
  by_cases hnk : n.natAbs = k.natAbs
  · rw [if_pos hnk, if_pos hnk.symm, ← add_smul]
    rcases Int.natAbs_eq_natAbs_iff.1 hnk with rfl | rfl
    · rcases eq_or_ne n 0 with rfl | hn
      · have := positivePart_mul_self_add 0
        rw [neg_zero] at this ⊢
        rw [this, one_smul, add_zero, if_pos rfl]
      · rw [mul_comm, ← two_mul, positivePart_mul_neg hn, if_neg (by omega), mul_zero, zero_smul]
    · rw [neg_neg, neg_add_cancel, if_pos rfl, positivePart_mul_self_add, one_smul]
  · rw [if_neg hnk, if_neg (Ne.symm hnk), smul_zero, smul_zero, add_zero, if_neg (by omega)]

theorem modeOperator_mul_weight {q : ℂ} (hq : 1 ≤ ‖q‖) (n : ℤ) :
    modeOperator n * weight hq = q ^ n • (weight hq * modeOperator n) := by
  rw [modeOperator, add_mul, smul_mul_assoc, smul_mul_assoc, creation_mul_weight,
    star_creation_mul_weight, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  have h₁ : positivePart n * q ^ n.natAbs = q ^ n * positivePart n := by
    rcases lt_or_ge n 0 with h | h
    · simp [positivePart, h.ne, h.not_gt]
    · rw [mul_comm, ← zpow_natCast, Int.natAbs_of_nonneg h]
  have h₂ : positivePart (-n) * q⁻¹ ^ n.natAbs = q ^ n * positivePart (-n) := by
    rcases lt_or_ge 0 n with h | h
    · simp [positivePart, h.ne', h.not_gt]
    · rw [mul_comm, ← zpow_natCast, Int.ofNat_natAbs_of_nonpos h, inv_zpow', neg_neg]
  rw [h₁, h₂]

open AddCircle in
/-- The continuous functions on a circle are represented by operators with the relations of the
Clifford algebra of the bilinear form `∫ f h`, and there is an operator with which the functions
commute up to multiplication of their Fourier coefficients by the powers of a number. -/
theorem exists_clifford_fourier {q : ℂ} (hq : 1 ≤ ‖q‖) :
    ∃ (A : Type) (_ : CStarAlgebra A) (ψ : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] A) (w : A), w ≠ 0 ∧
      (∀ f h, ψ f * ψ h + ψ h * ψ f = (∫ t, f t * h t ∂haarAddCircle) • (1 : A)) ∧
      ∀ f h : C(AddCircle (1 : ℝ), ℂ), (∀ n, fourierCoeff h n = q ^ n * fourierCoeff f n) →
        ψ f * w = w * ψ h := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_hasSum_of_anticommute (e := modeOperator)
    (fun n => by rw [star_modeOperator, modeOperator_anticommute, if_pos (neg_add_cancel n)])
    fun n k h => by rw [star_modeOperator, modeOperator_anticommute, if_neg (by omega)]
  let ψ : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℓ²(Finset ℕ, ℂ) →L[ℂ] ℓ²(Finset ℕ, ℂ) :=
    φ ∘L fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ContinuousMap.toLp 2 haarAddCircle ℂ
  have hψ (f : C(AddCircle (1 : ℝ), ℂ)) :
      HasSum (fun n => fourierCoeff f n • modeOperator n) (ψ f) := by
    have h (n) : fourierCoeff f n = fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ f) n :=
      (fourierCoeff_toLp f n).symm.trans (fourierBasis_repr _ n).symm
    simp only [h]
    exact hφ _
  have hψ' (f : C(AddCircle (1 : ℝ), ℂ)) : star (ψ (star f)) = ψ f := by
    refine (hψ _).star.unique ?_
    convert (Equiv.neg ℤ).hasSum_iff.2 (hψ f) using 2 with n
    rw [star_smul, star_modeOperator, Function.comp_apply, Equiv.neg_apply, fourierCoeff,
      Complex.star_def, ← integral_conj, fourierCoeff]
    simp
  refine ⟨_, inferInstance, ψ, weight hq, fun h => ?_, fun f h => ?_, fun f h hfh => ?_⟩
  · have := congrArg (fun f => f (lp.single 2 ∅ 1) ∅) h
    simp [weight, diagonal_apply] at this
  · rw [← hψ' f]
    refine (hφ' _ _).trans (congrArg (· • 1) ((fourierBasis.repr.inner_map_map _ _).trans ?_))
    refine (ContinuousMap.inner_toLp haarAddCircle (star f) h).trans ?_
    simp [mul_comm]
  · refine ((hψ f).mul_right _).unique ?_
    convert (hψ h).mul_left (weight hq) using 2 with n
    rw [smul_mul_assoc, modeOperator_mul_weight, hfh, mul_smul_comm, smul_smul, mul_comm]

end FurtherTheory
