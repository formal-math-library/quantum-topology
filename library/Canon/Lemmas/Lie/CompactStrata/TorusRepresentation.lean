/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.InvariantCharacters
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characters of representations of a torus

Commuting matrices have a common eigenvector, so the trace of a representation with commuting
values is a sum of characters.  A continuous character of the coordinates of the torus that is
trivial on the integral points is `weightCharacter c` for an integral weight `c`, as a continuous
homomorphism of the line is differentiable.

## Main results

* `LieStrata.exists_trace_eq_sum_hom`: the trace as a sum of characters.
* `LieStrata.exists_trace_eq_weightSum`: on the torus it is a sum of integral weights.
-/

open Module
open scoped Matrix

noncomputable section

namespace LieStrata

/-- Commuting matrices have a common eigenvector. -/
theorem exists_common_eigenvector {X : Type*} {d : ℕ} (hd : 0 < d)
    (η : X → Matrix (Fin d) (Fin d) ℂ) (hη : ∀ a b, Commute (η a) (η b)) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ ∀ a, ∃ s : ℂ, η a *ᵥ v = s • v := by
  classical
  let S : Set (Submodule ℂ (Fin d → ℂ)) := {U | U ≠ ⊥ ∧ ∀ a, ∀ w ∈ U, η a *ᵥ w ∈ U}
  have htop : (⊤ : Submodule ℂ (Fin d → ℂ)) ∈ S := by
    refine ⟨fun h => ?_, fun a w _ => Submodule.mem_top⟩
    have h1 : Module.finrank ℂ (⊤ : Submodule ℂ (Fin d → ℂ)) = d := by simp
    rw [h, finrank_bot] at h1
    omega
  set U := Function.argminOn (fun U : Submodule ℂ (Fin d → ℂ) => Module.finrank ℂ U) S ⟨⊤, htop⟩
    with hU
  obtain ⟨hU0, hUinv⟩ : U ∈ S := Function.argminOn_mem _ S ⟨⊤, htop⟩
  obtain ⟨v, hvU, hv0⟩ := (Submodule.ne_bot_iff _).1 hU0
  refine ⟨v, hv0, fun a => ?_⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU0
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue ((η a).mulVecLin.restrict (hUinv a))
  obtain ⟨w, hw⟩ := hs.exists_hasEigenvector
  set U' := U ⊓ Module.End.eigenspace (η a).mulVecLin s with hU'
  have hwU' : (w : Fin d → ℂ) ∈ U' := by
    refine ⟨w.2, Module.End.mem_eigenspace_iff.2 ?_⟩
    exact congrArg Subtype.val hw.apply_eq_smul
  have hU'S : U' ∈ S := by
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨w, hwU', fun h => hw.2 (Subtype.ext h)⟩, ?_⟩
    rintro c z ⟨hz, hz'⟩
    refine ⟨hUinv c z hz, Module.End.mem_eigenspace_iff.2 ?_⟩
    have hz'' : η a *ᵥ z = s • z := Module.End.mem_eigenspace_iff.1 hz'
    show η a *ᵥ (η c *ᵥ z) = s • (η c *ᵥ z)
    rw [Matrix.mulVec_mulVec, (hη a c).eq, ← Matrix.mulVec_mulVec, hz'', Matrix.mulVec_smul]
  have hle : Module.finrank ℂ U ≤ Module.finrank ℂ U' :=
    Function.argminOn_le (fun U : Submodule ℂ (Fin d → ℂ) => Module.finrank ℂ U) S hU'S
  have hEq : U' = U := Submodule.eq_of_le_of_finrank_le inf_le_left hle
  exact ⟨s, Module.End.mem_eigenspace_iff.1 (hEq.symm.le hvU).2⟩

/-- **The trace of a representation with commuting values is a sum of characters.**  The
characters are continuous and take the scalar `s` where the representation is `s • 1`. -/
theorem exists_trace_eq_sum_hom {M : Type*} [Monoid M] [TopologicalSpace M] {d : ℕ}
    (η : M →* Matrix (Fin d) (Fin d) ℂ) (hc : Continuous η) (hη : ∀ a b, Commute (η a) (η b)) :
    ∃ c : Fin d → (M →* ℂ), (∀ i, Continuous (c i)) ∧
      (∀ a (s : ℂ), η a = s • 1 → ∀ i, c i a = s) ∧ ∀ a, Matrix.trace (η a) = ∑ i, c i a := by
  induction d with
  | zero => exact ⟨fun i => 1, fun i => i.elim0, fun _ _ _ i => i.elim0, fun a => by simp⟩
  | succ d ih =>
    obtain ⟨v, hv0, hv⟩ := exists_common_eigenvector (Nat.succ_pos d) η hη
    choose s hs using hv
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv0
    set P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.updateCol 1 i₀ v with hP
    have hdet : IsUnit P.det := by
      rw [hP, ← Matrix.cramer_apply, Matrix.cramer_one]
      exact isUnit_iff_ne_zero.2 hi₀
    have hPe : P *ᵥ Pi.single i₀ 1 = v := by
      ext i
      simp [hP]
    let D : M → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun a => P⁻¹ * η a * P
    have hDmul : ∀ a b, D (a * b) = D a * D b := fun a b => by
      simp only [D, map_mul, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
    have hDsmul : ∀ a (t : ℂ), η a = t • 1 → D a = t • 1 := fun a t h => by
      simp only [D, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hdet]
    have hD1 : D 1 = 1 := by rw [hDsmul 1 1 (by rw [map_one, one_smul]), one_smul]
    have hDc : Continuous D := (continuous_const.matrix_mul hc).matrix_mul continuous_const
    have hcol : ∀ a i, D a i i₀ = if i = i₀ then s a else 0 := by
      intro a i
      have h1 : D a *ᵥ Pi.single i₀ 1 = s a • (Pi.single i₀ 1 : Fin (d + 1) → ℂ) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPe, hs, Matrix.mulVec_smul, ← hPe,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      simpa [Pi.single_apply] using congrFun h1 i
    have hzero : ∀ a i, D a (i₀.succAbove i) i₀ = 0 := fun a i => by
      rw [hcol, if_neg (Fin.succAbove_ne i₀ i)]
    let η' : M →* Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun a => (D a).submatrix i₀.succAbove i₀.succAbove
        map_one' := by
          rw [hD1, Matrix.submatrix_one _ (Fin.succAbove_right_injective (p := i₀))]
        map_mul' := fun a b => by
          ext i j
          simp [hDmul, Matrix.mul_apply, Fin.sum_univ_succAbove _ i₀, hzero] }
    have hc' : Continuous η' := hDc.matrix_submatrix _ _
    have hη' : ∀ a b, Commute (η' a) (η' b) := fun a b => by
      have h1 : D (a * b) = D (b * a) := by simp only [D, map_mul, (hη a b).eq]
      show η' a * η' b = η' b * η' a
      rw [← map_mul, ← map_mul]
      exact congrArg (fun X : Matrix _ _ ℂ => X.submatrix i₀.succAbove i₀.succAbove) h1
    obtain ⟨c, hcc, hcs, hctr⟩ := ih η' hc' hη'
    let c₀ : M →* ℂ :=
      { toFun := fun a => D a i₀ i₀
        map_one' := by simp [hD1]
        map_mul' := fun a b => by
          simp [hDmul, Matrix.mul_apply, Fin.sum_univ_succAbove _ i₀, hzero] }
    refine ⟨Fin.cons c₀ c, fun i => ?_, fun a t h i => ?_, fun a => ?_⟩
    · induction i using Fin.cases with
      | zero => exact hDc.matrix_elem i₀ i₀
      | succ j => simpa using hcc j
    · induction i using Fin.cases with
      | zero => simp [c₀, hDsmul a t h]
      | succ j =>
        simp only [Fin.cons_succ]
        refine hcs a t ?_ j
        show (D a).submatrix i₀.succAbove i₀.succAbove = t • 1
        rw [hDsmul a t h, Matrix.submatrix_smul]
        exact congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => t • X)
          (Matrix.submatrix_one _ (Fin.succAbove_right_injective (p := i₀)))
    · have htr : Matrix.trace (η a) = Matrix.trace (D a) := by
        simp only [D]
        rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul]
      rw [htr, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hctr]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_succAbove _ i₀]
      rfl

/-- A continuous multiplicative function on the line that is one at the integers is an
exponential with integral frequency. -/
theorem exists_eq_exp_of_periodic {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (h1 : γ 1 = 1) :
    ∃ k : ℤ, ∀ t : ℝ, γ t = Complex.exp (2 * Real.pi * Complex.I * k * t) := by
  set Φ : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, γ s with hΦ
  have hderiv : ∀ t, HasDerivAt Φ (γ t) t := fun t => hc.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  obtain ⟨δ, hδ⟩ : ∃ δ, Φ δ ≠ 0 := by
    by_contra! h
    have hz : HasDerivAt Φ 0 0 := by
      rw [show Φ = fun _ => 0 from funext h]
      exact hasDerivAt_const _ _
    exact one_ne_zero (h0 ▸ (hderiv 0).unique hz)
  have hshift : ∀ t, γ t = (Φ δ)⁻¹ * (Φ (t + δ) - Φ t) := fun t => by
    have h2 : Φ (t + δ) - Φ t = γ t * Φ δ := by
      rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      simp only [← hadd, intervalIntegral.integral_comp_add_left, add_zero]
    rw [h2, mul_comm (γ t), ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  set κ : ℂ := (Φ δ)⁻¹ * (γ δ - 1) with hκ
  have hγ : ∀ t, HasDerivAt γ (γ t * κ) t := fun t => by
    have h2 : HasDerivAt (fun s => (Φ δ)⁻¹ * (Φ (s + δ) - Φ s))
        ((Φ δ)⁻¹ * (γ (t + δ) - γ t)) t :=
      (((hderiv (t + δ)).comp_add_const t δ).sub (hderiv t)).const_mul _
    rw [← funext hshift] at h2
    convert h2 using 1
    rw [hadd, hκ]
    ring
  have hexp : ∀ t : ℝ, γ t = Complex.exp (κ * t) := fun t => by
    have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => γ s * Complex.exp (-(κ * s))) 0 s := fun s => by
      have h3 : HasDerivAt (fun s : ℝ => -(κ * (s : ℂ))) (-κ) s := by
        simpa using (((hasDerivAt_id (s : ℂ)).comp_ofReal).const_mul κ).fun_neg
      exact ((hγ s).fun_mul h3.cexp).congr_deriv (by ring)
    have h4 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv)
      t 0
    simp only [h0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h4
    have h5 := congrArg (· * Complex.exp (κ * t)) h4
    simpa [mul_assoc, ← Complex.exp_add] using h5
  have hκ1 : Complex.exp κ = 1 := by simpa [h1] using (hexp 1).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hκ1
  exact ⟨k, fun t => (hexp t).trans (congrArg Complex.exp (by rw [hk]; ring))⟩

variable {ι : Type*} [Fintype ι]

/-- A continuous character of the coordinates of the torus that is one at the integral points is
the character of an integral weight. -/
theorem exists_eq_weightCharacter {ψ : (ι → ℝ) → ℂ} (hc : Continuous ψ) (h0 : ψ 0 = 1)
    (hadd : ∀ z w, ψ (z + w) = ψ z * ψ w) (hint : ∀ m, IsIntegral m → ψ m = 1) :
    ∃ c : ι → ℤ, ψ = weightCharacter c := by
  classical
  have hline : ∀ j : ι, ∃ k : ℤ, ∀ t : ℝ,
      ψ (Pi.single j t) = Complex.exp (2 * Real.pi * Complex.I * k * t) := fun j =>
    exists_eq_exp_of_periodic (hc.comp (continuous_single (A := fun _ : ι => ℝ) j)) (by simp [h0])
      (fun s t => by simp only [Pi.single_add, hadd]) (hint _ fun i => by
        rcases eq_or_ne i j with rfl | hij
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hij]⟩)
  choose c hcj using hline
  refine ⟨c, funext fun z => ?_⟩
  have hsum : ∀ s : Finset ι, ψ (∑ j ∈ s, Pi.single j (z j)) = ∏ j ∈ s, ψ (Pi.single j (z j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
  have h := hsum Finset.univ
  rw [Finset.univ_sum_single] at h
  rw [h, weightCharacter, weightForm_apply]
  simp only [hcj, ← Complex.exp_sum]
  push_cast
  rw [Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- **The trace of a representation of the torus is a sum of weights.** -/
theorem exists_trace_eq_weightSum {d : ℕ} {η : (ι → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    (hc : Continuous η) (h0 : η 0 = 1) (hadd : ∀ z w, η (z + w) = η z * η w)
    (hint : ∀ m, IsIntegral m → η m = 1) :
    ∃ g : (ι → ℤ) →₀ ℤ, ∀ z, Matrix.trace (η z) = weightSum g z := by
  let η' : Multiplicative (ι → ℝ) →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun z => η (Multiplicative.toAdd z)
      map_one' := h0
      map_mul' := fun z w => hadd _ _ }
  obtain ⟨c, hcc, hcs, hctr⟩ := exists_trace_eq_sum_hom η' (hc.comp continuous_toAdd) fun a b => by
    show η' a * η' b = η' b * η' a
    rw [← map_mul, mul_comm, map_mul]
  have hw : ∀ i, ∃ w : ι → ℤ, (fun z => c i (Multiplicative.ofAdd z)) = weightCharacter w :=
    fun i => exists_eq_weightCharacter ((hcc i).comp continuous_ofAdd)
      (by rw [ofAdd_zero, map_one]) (fun z w => by rw [ofAdd_add, map_mul])
      fun m hm => hcs _ 1 ((hint m hm).trans (one_smul ℂ 1).symm) i
  choose w hw using hw
  refine ⟨∑ i, Finsupp.single (w i) 1, fun z => ?_⟩
  rw [weightSum_sum_single]
  refine (hctr (Multiplicative.ofAdd z)).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrFun (hw i) z

end LieStrata
