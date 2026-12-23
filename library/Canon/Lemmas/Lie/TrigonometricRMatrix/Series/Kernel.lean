import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Projection
import Canon.Lemmas.Lie.SpectralYangBaxter.Simple
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The kernel of a family of operators on a periodic grading

A family `F n` on the degrees of a periodic grading, equal to `1` in high and to `0` in low
degrees, gives the kernel `R u = (exp u - 1)⁻¹ ∑ exp (j u / N) P j - ∑ exp (n u / N) G n`, where
`P j` are the projections and `G n = (F n - [0 ≤ n]) P n`, a finite sum. For negative real part of
`u` it is `-∑ exp (n u / N) F n P n`, for positive real part `∑ exp (n u / N) (1 - F n) P n`.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.loopKernel`: the kernel.
* `LieAlgebra.BelavinDrinfeld.loopNumerator`: the kernel times `exp u - 1`, entire in `u`.

## Main results

* `LieAlgebra.BelavinDrinfeld.hasSum_loopKernel_of_re_neg`,
  `LieAlgebra.BelavinDrinfeld.hasSum_loopKernel_of_re_pos`: the two series.
* `LieAlgebra.BelavinDrinfeld.differentiable_loopNumerator_apply`: the numerator is entire.
-/

noncomputable section

open Module Complex

namespace LieAlgebra.BelavinDrinfeld

section Defs

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
variable (N : ℕ) (V : ℤ → Submodule ℂ g) (F : ℤ → Module.End ℂ g)

/-- The monomial of degree `n` in `exp (u / N)`. -/
def loopExp (n : ℤ) (u : ℂ) : ℂ := exp (n * u / N)

/-- The difference of the family and its standard form in degree `n`. -/
def loopCorrection (n : ℤ) : Module.End ℂ g :=
  (F n - if 0 ≤ n then 1 else 0) * gradingProj N V n

/-- The part with the geometric series of the kernel, times `exp u - 1`. -/
def loopPrincipal (u : ℂ) : Module.End ℂ g :=
  ∑ j ∈ Finset.range N, loopExp N j u • gradingProj N V j

/-- The Laurent polynomial in `exp (u / N)` of the corrections. -/
def loopTail (u : ℂ) : Module.End ℂ g := ∑ᶠ n, loopExp N n u • loopCorrection N V F n

/-- The kernel of a family of operators; at a zero of `exp u - 1` its inverse is read as `0`. -/
def loopKernel (u : ℂ) : Module.End ℂ g :=
  (exp u - 1)⁻¹ • loopPrincipal N V u - loopTail N V F u

/-- The kernel times `exp u - 1`. -/
def loopNumerator (u : ℂ) : Module.End ℂ g :=
  loopPrincipal N V u - (exp u - 1) • loopTail N V F u

variable {N V F}

theorem loopExp_add (m n : ℤ) (u : ℂ) : loopExp N (m + n) u = loopExp N m u * loopExp N n u := by
  rw [loopExp, loopExp, loopExp, ← exp_add]
  push_cast
  ring_nf

theorem loopExp_add_arg (n : ℤ) (u v : ℂ) :
    loopExp N n (u + v) = loopExp N n u * loopExp N n v := by
  rw [loopExp, loopExp, loopExp, ← exp_add]
  ring_nf

theorem loopExp_neg (n : ℤ) (u : ℂ) : loopExp N (-n) u = loopExp N n (-u) := by
  rw [loopExp, loopExp]
  push_cast
  ring_nf

theorem loopExp_mul_period (hN : N ≠ 0) (j k : ℤ) (u : ℂ) :
    loopExp N (j + N * k) u = loopExp N j u * exp u ^ k := by
  rw [loopExp_add, ← exp_int_mul, loopExp, loopExp]
  push_cast
  congr 2
  field_simp

theorem differentiable_loopExp (n : ℤ) : Differentiable ℂ (loopExp N n) := by
  unfold loopExp
  fun_prop

theorem loopNumerator_eq_smul {u : ℂ} (hu : exp u ≠ 1) :
    loopNumerator N V F u = (exp u - 1) • loopKernel N V F u := by
  rw [loopNumerator, loopKernel, smul_sub, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hu),
    one_smul]

variable {D : ℕ}
  (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))

include hD

theorem loopCorrection_eq_zero {n : ℤ} (hn : n ∉ Finset.Icc (-(D : ℤ)) D) :
    loopCorrection N V F n = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hP := gradingProj_mem N V n x
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rw [loopCorrection, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.zero_apply]
  rcases hn with h | h
  · rw [(hD n _ hP).2 h, if_neg (by omega)]
    simp
  · rw [(hD n _ hP).1 h, if_pos (by omega)]
    simp

theorem loopTail_eq_sum (u : ℂ) : loopTail N V F u =
    ∑ n ∈ Finset.Icc (-(D : ℤ)) D, loopExp N n u • loopCorrection N V F n := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  by_contra h
  exact hn (by simp only [loopCorrection_eq_zero (N := N) hD (Finset.mem_coe.not.mp h), smul_zero])

end Defs

section Analysis

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- A continuous bilinear map of two convergent series in finite dimension. -/
theorem hasSum_bilinear {ι κ E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] (Λ : E →L[ℂ] E' →L[ℂ] G)
    {f : ι → E} {f' : κ → E'} {a : E} {b : E'} (hf : HasSum f a) (hf' : HasSum f' b) :
    HasSum (fun p : ι × κ ↦ Λ (f p.1) (f' p.2)) (Λ a b) := by
  have h1 : Summable fun i ↦ ‖f i‖ := summable_norm_iff.mpr hf.summable
  have h2 : Summable fun j ↦ ‖f' j‖ := summable_norm_iff.mpr hf'.summable
  have hs : Summable fun p : ι × κ ↦ Λ (f p.1) (f' p.2) := by
    refine .of_norm_bounded ((h1.mul_left ‖Λ‖).mul_of_nonneg h2 (fun i ↦ ?_) fun j ↦ ?_)
      fun p ↦ Λ.le_opNorm₂ _ _
    all_goals positivity
  have hfib : HasSum (fun i ↦ Λ (f i) b) (∑' p : ι × κ, Λ (f p.1) (f' p.2)) :=
    hs.hasSum.prod_fiberwise fun i ↦ (Λ (f i)).hasSum hf'
  rw [show Λ a b = ∑' p : ι × κ, Λ (f p.1) (f' p.2) from (hfib.unique ((Λ.flip b).hasSum hf)).symm]
  exact hs.hasSum

/-- The geometric series along the nonnegative members of a residue class. -/
theorem hasSum_loopExp_nonneg {N j : ℕ} (hj : j < N) {u : ℂ} (hu : u.re < 0) :
    HasSum (fun n : ℤ ↦ if 0 ≤ n ∧ (N : ℤ) ∣ n - j then loopExp N n u else 0)
      (loopExp N j u * (1 - exp u)⁻¹) := by
  have hN : N ≠ 0 := by omega
  have hz : ‖exp u‖ < 1 := by rwa [norm_exp, Real.exp_lt_one_iff]
  let e : ℕ → ℤ := fun k ↦ j + N * k
  have he : Function.Injective e := fun k l h ↦ by
    have : (N : ℤ) * k = N * l := add_left_cancel h
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hN) this
  rw [← he.hasSum_iff]
  · refine ((hasSum_geometric_of_norm_lt_one hz).mul_left (loopExp N j u)).congr_fun fun k ↦ ?_
    simp only [e, Function.comp_apply]
    rw [if_pos ⟨by positivity, k, by ring⟩, loopExp_mul_period hN, zpow_natCast]
  · intro n hn
    refine if_neg ?_
    rintro ⟨h0, k, hk⟩
    have hk0 : 0 ≤ k := by
      by_contra h
      have : (N : ℤ) * k ≤ N * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg N)
      omega
    exact hn ⟨k.toNat, by simp only [e, Int.toNat_of_nonneg hk0]; omega⟩

/-- The geometric series along the negative members of a residue class. -/
theorem hasSum_loopExp_neg {N j : ℕ} (hj : j < N) {u : ℂ} (hu : 0 < u.re) :
    HasSum (fun n : ℤ ↦ if n < 0 ∧ (N : ℤ) ∣ n - j then loopExp N n u else 0)
      (loopExp N j u * (exp u - 1)⁻¹) := by
  have hN : N ≠ 0 := by omega
  have hz : ‖exp (-u)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff, neg_re]
    linarith
  let e : ℕ → ℤ := fun k ↦ j + N * (-(k + 1 : ℤ))
  have he : Function.Injective e := fun k l h ↦ by
    have : (N : ℤ) * -(k + 1 : ℤ) = N * -(l + 1 : ℤ) := add_left_cancel h
    have := mul_left_cancel₀ (by exact_mod_cast hN) this
    omega
  rw [← he.hasSum_iff]
  · have hval : loopExp N j u * exp (-u) * (1 - exp (-u))⁻¹ =
        loopExp N j u * (exp u - 1)⁻¹ := by
      rw [exp_neg, mul_assoc, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ (exp_ne_zero u)]
    rw [← hval]
    refine ((hasSum_geometric_of_norm_lt_one hz).mul_left
      (loopExp N j u * exp (-u))).congr_fun fun k ↦ ?_
    have hneg : e k < 0 := by
      have : (N : ℤ) * (-(k + 1 : ℤ)) ≤ N * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg N)
      simp only [e]
      omega
    rw [Function.comp_apply, if_pos ⟨hneg, -(k + 1 : ℤ), by simp only [e]; ring⟩]
    simp only [e]
    rw [loopExp_mul_period hN, exp_neg, zpow_neg, ← inv_zpow, mul_assoc, ← pow_succ',
      ← Nat.cast_add_one, zpow_natCast]
  · intro n hn
    refine if_neg ?_
    rintro ⟨h0, k, hk⟩
    have hk0 : k ≤ -1 := by
      by_contra h
      have : (0 : ℤ) ≤ N * k := mul_nonneg (Int.natCast_nonneg N) (by omega)
      omega
    refine hn ⟨(-k - 1).toNat, ?_⟩
    simp only [e, Int.toNat_of_nonneg (show 0 ≤ -k - 1 by omega)]
    ring_nf
    omega

variable {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}
  {D : ℕ}

/-- A series of scalars times projections, sorted by residues. -/
theorem hasSum_smul_gradingProj (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
    (p : ℤ → Prop) [DecidablePred p] {c : ℕ → ℂ} {u : ℂ}
    (h : ∀ j < N, HasSum (fun n : ℤ ↦ if p n ∧ (N : ℤ) ∣ n - j then loopExp N n u else 0) (c j)) :
    HasSum (fun n : ℤ ↦ if p n then loopExp N n u •
        LinearMap.toContinuousLinearMap (gradingProj N V n) else 0)
      (LinearMap.toContinuousLinearMap (∑ j ∈ Finset.range N, c j • gradingProj N V j)) := by
  rw [map_sum]
  refine (hasSum_sum fun (j : ℕ) hj ↦ ((h j (Finset.mem_range.mp hj)).smul_const
    (LinearMap.toContinuousLinearMap (gradingProj N V j)))).congr_fun (fun n ↦ ?_) |> fun h ↦ by
      simpa only [map_smul] using h
  by_cases hn : p n
  · have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hV.ne_zero
    have hlt := Int.emod_lt_of_pos n hN
    have hge := Int.emod_nonneg n hN.ne'
    rw [if_pos hn, Finset.sum_eq_single_of_mem (n % N).toNat (Finset.mem_range.mpr (by omega))]
    · have hd : (N : ℤ) ∣ n - ((n % N).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hge]; exact Int.dvd_self_sub_emod
      rw [if_pos ⟨hn, hd⟩, hV.gradingProj_eq_of_dvd hB hd]
    · intro j hj hne
      rw [if_neg, zero_smul]
      rintro ⟨-, hd⟩
      rw [Finset.mem_range] at hj
      refine hne ?_
      have : n % N = (j : ℤ) % N := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd hd)
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
      simp
  · simp [hn]

variable
  (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))

include hD

theorem hasSum_loopTail (u : ℂ) :
    HasSum (fun n : ℤ ↦ loopExp N n u • LinearMap.toContinuousLinearMap (loopCorrection N V F n))
      (LinearMap.toContinuousLinearMap (loopTail N V F u)) := by
  rw [loopTail_eq_sum hD, map_sum]
  simp only [map_smul]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [loopCorrection_eq_zero hD hn]

/-- The series of the kernel for negative real part. -/
theorem hasSum_loopKernel_of_re_neg (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
    {u : ℂ} (hu : u.re < 0) :
    HasSum (fun n : ℤ ↦ loopExp N n u • LinearMap.toContinuousLinearMap (F n * gradingProj N V n))
      (-LinearMap.toContinuousLinearMap (loopKernel N V F u)) := by
  have h := (hasSum_smul_gradingProj hV hB (fun n ↦ 0 ≤ n)
    fun j hj ↦ hasSum_loopExp_nonneg hj hu).add (hasSum_loopTail (N := N) hD u)
  have hval : -LinearMap.toContinuousLinearMap (loopKernel N V F u) =
      LinearMap.toContinuousLinearMap (∑ j ∈ Finset.range N,
        (loopExp N j u * (1 - exp u)⁻¹) • gradingProj N V j) +
      LinearMap.toContinuousLinearMap (loopTail N V F u) := by
    rw [← map_neg, ← map_add]
    congr 1
    rw [loopKernel, loopPrincipal, neg_sub, Finset.smul_sum, sub_eq_add_neg, add_comm,
      ← Finset.sum_neg_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [smul_smul, ← neg_smul, ← neg_mul, ← inv_neg, neg_sub, mul_comm]
  rw [hval]
  refine h.congr_fun fun n ↦ ?_
  rw [loopCorrection, sub_mul, map_sub]
  split_ifs with hn <;> simp [smul_sub, -LinearMap.coe_toContinuousLinearMap]

/-- The series of the kernel for positive real part. -/
theorem hasSum_loopKernel_of_re_pos (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
    {u : ℂ} (hu : 0 < u.re) :
    HasSum (fun n : ℤ ↦
        loopExp N n u • LinearMap.toContinuousLinearMap ((1 - F n) * gradingProj N V n))
      (LinearMap.toContinuousLinearMap (loopKernel N V F u)) := by
  have h := (hasSum_smul_gradingProj hV hB (fun n ↦ n < 0)
    fun j hj ↦ hasSum_loopExp_neg hj hu).sub (hasSum_loopTail (N := N) hD u)
  have hval : LinearMap.toContinuousLinearMap (loopKernel N V F u) =
      LinearMap.toContinuousLinearMap (∑ j ∈ Finset.range N,
        (loopExp N j u * (exp u - 1)⁻¹) • gradingProj N V j) -
      LinearMap.toContinuousLinearMap (loopTail N V F u) := by
    rw [← map_sub]
    congr 1
    rw [loopKernel, loopPrincipal, Finset.smul_sum]
    refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [smul_smul, mul_comm]
  rw [hval]
  refine h.congr_fun fun n ↦ ?_
  rw [loopCorrection, sub_mul, sub_mul, map_sub, map_sub]
  by_cases hn : n < 0
  · simp [hn, not_le.mpr hn, smul_sub, -LinearMap.coe_toContinuousLinearMap]
  · simp [hn, not_lt.mp hn, smul_sub, -LinearMap.coe_toContinuousLinearMap]

/-- The numerator of the kernel is entire, also on a varying vector. -/
theorem differentiable_loopNumerator_apply {a : ℂ → ℂ} {w : ℂ → g} (ha : Differentiable ℂ a)
    (hw : Differentiable ℂ w) :
    Differentiable ℂ fun u ↦ loopNumerator N V F (a u) (w u) := by
  have hlin : ∀ f : Module.End ℂ g, Differentiable ℂ fun u ↦ f (w u) := fun f ↦
    (LinearMap.toContinuousLinearMap f).differentiable.comp hw
  have hexp : ∀ n, Differentiable ℂ fun u ↦ loopExp N n (a u) := fun n ↦
    (differentiable_loopExp n).comp ha
  simp only [loopNumerator, loopPrincipal, loopTail_eq_sum hD, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply]
  exact (Differentiable.fun_sum fun (j : ℕ) _ ↦
      (hexp j).fun_smul (hlin (gradingProj N V j))).fun_sub
    ((ha.cexp.sub_const 1).fun_smul
      (Differentiable.fun_sum fun n _ ↦ (hexp n).fun_smul (hlin _)))

end Analysis

end LieAlgebra.BelavinDrinfeld
