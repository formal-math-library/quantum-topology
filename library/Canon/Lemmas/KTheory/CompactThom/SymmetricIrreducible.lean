/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.SymmetricPower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The symmetric powers of the unitary groups are irreducible

A subspace that all unitary matrices keep is spanned by monomials, since some diagonal unitary
matrix has different eigenvalues on them.  Some reflection takes every monomial to a polynomial with
the power of a given variable, and this power to one with all the monomials.

## Main results

* `KTheory.CompactThom.eq_bot_or_eq_top_of_symPow`: the symmetric powers are irreducible.
-/

noncomputable section

open MvPolynomial
open scoped Matrix

namespace KTheory.CompactThom

/-- A subspace that a diagonal matrix with different entries keeps contains the unit vectors along
which one of its vectors does not vanish. -/
theorem single_mem_of_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → ℂ}
    (he : Function.Injective e) {W : Submodule ℂ (κ → ℂ)}
    (hW : ∀ w ∈ W, Matrix.diagonal e *ᵥ w ∈ W) {w : κ → ℂ} (hw : w ∈ W) {k : κ} (hk : w k ≠ 0) :
    (Pi.single k 1 : κ → ℂ) ∈ W := by
  have h : ∀ s : Finset κ, (fun i => (∏ j ∈ s, (e i - e j)) * w i) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hw
    | insert j s hj ih =>
      convert W.sub_mem (hW _ ih) (W.smul_mem (e j) ih) using 1
      funext i
      rw [Finset.prod_insert hj, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      ring
  have hne : (∏ j ∈ Finset.univ.erase k, (e k - e j)) * w k ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h' =>
      Finset.ne_of_mem_erase hj (he h').symm) hk
  convert W.smul_mem ((∏ j ∈ Finset.univ.erase k, (e k - e j)) * w k)⁻¹ (h (Finset.univ.erase k))
    using 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = k
  · rw [hi, Pi.single_eq_same, inv_mul_cancel₀ hne]
  · rw [Pi.single_eq_of_ne hi, Finset.prod_eq_zero (f := fun j => e i - e j)
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) (sub_self _), zero_mul, mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The exponents of degree `N` are at most `N`. -/
theorem exponent_apply_le (a : Exponent ι N) (i : ι) : a.1 i ≤ N :=
  (Finsupp.le_degree i a.1).trans (mem_exponent_iff.1 a.2).le

variable (ι N) in
/-- **A diagonal unitary matrix with different eigenvalues** on the monomials of degree `N`. -/
theorem exists_diagonal_injective : ∃ d : ι → ℂ, (∀ i, star (d i) * d i = 1) ∧
    Function.Injective fun a : Exponent ι N => ∏ i, d i ^ a.1 i := by
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  set M := (N + 1) ^ n with hM
  have hM0 : M ≠ 0 := pow_ne_zero _ N.succ_ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / M) with hζ
  have hp : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM0
  have hn : ‖ζ‖ = 1 := hp.norm'_eq_one hM0
  let f : Exponent ι N → Fin n → Fin (N + 1) := fun a j =>
    ⟨a.1 (e.symm j), Nat.lt_succ_of_le (exponent_apply_le a _)⟩
  have hval : ∀ a : Exponent ι N, ∏ i, (ζ ^ ((N + 1) ^ (e i : ℕ))) ^ a.1 i =
      ζ ^ (finFunctionFinEquiv (f a) : ℕ) := fun a => by
    rw [finFunctionFinEquiv_apply, ← Finset.prod_pow_eq_pow_sum, ← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f, Equiv.symm_apply_apply]
    rw [← pow_mul, mul_comm]
  refine ⟨fun i => ζ ^ ((N + 1) ^ (e i : ℕ)), fun i => ?_, fun a b hab => ?_⟩
  · rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_mul', hn]
    simp
  · have h := hp.pow_inj (finFunctionFinEquiv (f a)).2 (finFunctionFinEquiv (f b)).2
      ((hval a).symm.trans (hab.trans (hval b)))
    have h' := finFunctionFinEquiv.injective (Fin.ext h)
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    have := congrArg Fin.val (congrFun h' (e i))
    simpa [f] using this

/-- The power of a variable. -/
def pureExponent (i₀ : ι) (N : ℕ) : Exponent ι N :=
  ⟨Finsupp.single i₀ N, mem_exponent_iff.2 (Finsupp.degree_single _ _)⟩

/-- The row of the power of a variable in a symmetric power. -/
theorem symPow_pureExponent (g : Matrix ι ι ℂ) (i₀ : ι) (a : Exponent ι N) :
    symPow N g (pureExponent i₀ N) a = ∏ i, g i₀ i ^ a.1 i := by
  have hp : (linSub g (monomial a.1 1)).IsHomogeneous N :=
    isHomogeneous_linSub g (isHomogeneous_monomial _ (mem_exponent_iff.1 a.2))
  have h : ∀ p : MvPolynomial ι ℂ, p.IsHomogeneous N →
      aeval (Pi.single i₀ 1 : ι → ℂ) p = p.coeff (Finsupp.single i₀ N) := fun p hp => by
    conv_lhs => rw [← sum_monomial_coeff hp]
    rw [map_sum, Finset.sum_eq_single (pureExponent i₀ N)]
    · rw [aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
      rw [Finset.prod_eq_one, mul_one]
      · rfl
      · intro i _
        by_cases hi : i = i₀
        · simp [hi]
        · simp [pureExponent, Ne.symm hi]
    · intro b _ hb
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
      obtain ⟨i, hi, hbi⟩ : ∃ i, i ≠ i₀ ∧ b.1 i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hb (Subtype.ext (Finsupp.ext fun i => ?_))
        have hd := mem_exponent_iff.1 b.2
        rw [Finsupp.degree_eq_sum,
          Finset.sum_eq_single i₀ (fun j _ hj => hcon j hj) (by simp)] at hd
        by_cases hi : i = i₀
        · simp [pureExponent, hi, hd]
        · simp [pureExponent, Ne.symm hi, hcon i hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Pi.single_eq_of_ne hi, zero_pow hbi]),
        mul_zero]
    · simp
  refine (h _ hp).symm.trans ?_
  have hX : ∀ i, aeval (Pi.single i₀ 1 : ι → ℂ) (linSub g (X i)) = g i₀ i := fun i => by
    rw [linSub_X, map_sum, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _, map_prod, map_prod]
  simp only [map_pow, hX]

/-- The column of the power of a variable in a symmetric power. -/
theorem symPow_apply_pureExponent (g : Matrix ι ι ℂ) (i₀ : ι) (b : Exponent ι N) :
    symPow N g b (pureExponent i₀ N) = b.1.multinomial * ∏ j, g j i₀ ^ b.1 j := by
  have h := coeff_linearCombination_X_pow_of_fintype (fun j => g j i₀) b.1 N
  have hb : b.1.sum (fun _ m => m) = N := by
    refine Eq.trans ?_ (mem_exponent_iff.1 b.2)
    rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ fun _ => rfl]
  rw [if_pos hb, Finsupp.prod_fintype _ _ fun i => pow_zero _] at h
  rw [symPow_apply, ← h, pureExponent, ← X_pow_eq_monomial, map_pow, linSub_X]
  simp only [smul_eq_C_mul]

/-- **A reflection** whose row and column of a given index have no zeros. -/
theorem exists_unitary_ne_zero (i₀ : ι) :
    ∃ u ∈ Matrix.unitaryGroup ι ℂ, (∀ i, u i₀ i ≠ 0) ∧ ∀ j, u j i₀ ≠ 0 := by
  let v : ι → ℝ := fun i => if i = i₀ then 1 else 2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ i, v i * v i = 4 * m + 1 := by
    refine ⟨(Finset.univ.erase i₀).card, ?_⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), Finset.sum_congr rfl (g := fun _ => 4)]
    · simp [v, mul_comm]
    · intro i hi
      simp only [v, if_neg (Finset.ne_of_mem_erase hi)]
      norm_num
  set s := ∑ i, v i * v i with hs
  have hs0 : s ≠ 0 := by rw [hm]; positivity
  have hs2 : s ≠ 2 := fun h => by
    have h1 : ((4 * m + 1 : ℕ) : ℝ) = (2 : ℕ) := by push_cast; rw [← hm, h]
    have h2 := Nat.cast_injective h1
    omega
  let r : Matrix ι ι ℝ := 1 - (2 / s) • Matrix.vecMulVec v v
  have hrr : r * r = 1 := by
    have h : Matrix.vecMulVec v v * Matrix.vecMulVec v v = s • Matrix.vecMulVec v v := by
      rw [Matrix.vecMulVec_mul_vecMulVec]
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        ← hs]
      ring
    simp only [r, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, h, smul_smul]
    rw [show 2 / s * (2 / s) * s = 2 / s + 2 / s by field_simp; ring, add_smul]
    abel
  have hrt : rᵀ = r := by
    ext i j
    simp [r, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hr : ∀ i, r i₀ i ≠ 0 := fun i => by
    by_cases hi : i = i₀
    · subst hi
      simp only [r, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.vecMulVec_apply, v, if_true, smul_eq_mul, mul_one]
      exact fun h => hs2 ((div_eq_one_iff_eq hs0).1 (sub_eq_zero.1 h).symm).symm
    · simp only [r, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hi), Matrix.smul_apply,
        Matrix.vecMulVec_apply, v, if_true, if_neg hi, smul_eq_mul, zero_sub, neg_ne_zero]
      positivity
  refine ⟨r.map (algebraMap ℝ ℂ), Matrix.mem_unitaryGroup_iff.2 ?_, fun i => ?_, fun j => ?_⟩
  · have h : star (r.map (algebraMap ℝ ℂ)) = r.map (algebraMap ℝ ℂ) := by
      ext i j
      simpa using congrFun (congrFun hrt i) j
    rw [h, ← Matrix.map_mul, hrr, Matrix.map_one _ (map_zero _) (map_one _)]
  · simpa using hr i
  · have h := congrFun (congrFun hrt i₀) j
    rw [Matrix.transpose_apply] at h
    simpa [h] using hr j

/-- **The symmetric powers of the unitary group are irreducible.** -/
theorem eq_bot_or_eq_top_of_symPow (i₀ : ι) {W : Submodule ℂ (Exponent ι N → ℂ)}
    (hW : ∀ g ∈ Matrix.unitaryGroup ι ℂ, ∀ w ∈ W, symPow N g *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw0
  obtain ⟨d, hd, hinj⟩ := exists_diagonal_injective ι N
  have hdu : Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.2 (by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    exact congrArg _ (funext hd))
  have hD : ∀ v ∈ W, Matrix.diagonal (fun a : Exponent ι N => ∏ i, d i ^ a.1 i) *ᵥ v ∈ W :=
    fun v hv => symPow_diagonal N d ▸ hW _ hdu v hv
  obtain ⟨u, hu, hrow, hcol⟩ := exists_unitary_ne_zero i₀
  have h₀ : (Pi.single (pureExponent i₀ N) 1 : Exponent ι N → ℂ) ∈ W := by
    refine single_mem_of_diagonal hinj hD (hW u hu _ (single_mem_of_diagonal hinj hD hw ha)) ?_
    rw [Matrix.mulVec_single_one, Matrix.col_apply, symPow_pureExponent]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hrow i)
  have h₁ : ∀ b : Exponent ι N, (Pi.single b 1 : Exponent ι N → ℂ) ∈ W := fun b => by
    refine single_mem_of_diagonal hinj hD (hW u hu _ h₀) ?_
    rw [Matrix.mulVec_single_one, Matrix.col_apply, symPow_apply_pureExponent]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne')
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hcol j))
  refine Submodule.eq_top_iff'.2 fun f => ?_
  rw [show f = ∑ b, f b • (Pi.single b 1 : Exponent ι N → ℂ) by
    ext c
    simp [Finset.sum_apply, Pi.single_apply]]
  exact W.sum_mem fun b _ => W.smul_mem _ (h₁ b)

end KTheory.CompactThom

end
