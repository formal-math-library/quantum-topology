/-
The rows of the polynomials of matrices near the poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CoefficientLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleJacobian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The rows near the poles

If the second row of the polynomials of matrices has a simple pole at a point and the first row
converges, as multiples of the same polynomials `C₁` and `E₁`, then the coordinates near the poles
are holomorphic and converge, and the function `f` has a simple zero.  Conversely, a simple zero of
`f` gives such a pole.

## Main results

* `SymplecticKhovanov.tendsto_poleCoordinates`: the coordinates have no pole.
* `SymplecticKhovanov.differentiableAt_poleCoordinates`: they are holomorphic.
* `SymplecticKhovanov.coeffTendsto_poleMap`: the converse.
-/

open Filter Polynomial FurtherProofs.SeidelSmith
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} (hn : n ≠ 0) {u w : ℂ → Slice n} {a s q : ℂ} {P : Fin 2 → ℂ[X]}

include hn

/-- The coefficient of `x ^ (n - 2)` in the polynomial `C₁`. -/
theorem poleSum_eq (z : Slice n) : poleSum n z = (X * poleMatrix z 1 0).coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : poleMatrix z 1 0 = tail z 1 0 + -C (poleFunction _ z) * X ^ m + X ^ m := rfl
  rw [poleSum_apply, h1, mul_add, mul_add, mul_left_comm, ← pow_succ', coeff_add, coeff_add,
    ← C_neg, coeff_C_mul]
  simp [coeff_X_pow]

/-- The number `k` is determined by the first row. -/
theorem poleShift_eq (z : Slice n) : poleShift n z =
    -(blockPolynomial (poleMap z) 0 0).coeff (n - 1) - poleSum n z := by
  have h1 : blockPolynomial (poleMap z) 0 0 = C (poleFunction n z) * (poleTail n z 0 0 + 0) +
      (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 0 := by
    rw [blockPolynomial_poleMap hn]
    rfl
  have h2 := coeff_eq_zero_of_degree_lt
    (mem_degreeLT.1 (poleTail_mem (a := 0) (b := 0) hn z (by simp)))
  rw [h1, coeff_add, coeff_C_mul, add_zero, h2, sub_mul, coeff_sub, coeff_C_mul,
    coeff_poleMatrix hn, ← poleSum_eq hn]
  ring

/-- The polynomials `C₁`, `E₁`, `A₂` and `B₂` of a point of a fibre. -/
theorem poleMatrix_eq {z : Slice n} (hz : poleFunction n z ≠ 0) :
    poleMatrix z 1 0 = C (poleFunction n z) * blockPolynomial (poleMap z) 1 0 ∧
    poleMatrix z 1 1 = C (poleFunction n z) * (blockPolynomial (poleMap z) 1 1 -
      (X + C (poleShift n z)) * poleMatrix z 1 0) ∧
    C (poleFunction n z) * poleMatrix z 0 0 = blockPolynomial (poleMap z) 0 0 -
      (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 0 ∧
    C (poleFunction n z) * poleMatrix z 0 1 = blockPolynomial (poleMap z) 0 1 -
      C (poleFunction n z) * ((X + C (poleShift n z)) * blockPolynomial (poleMap z) 0 0) -
        (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 1 := by
  have h : C (poleFunction n z) * C (poleFunction n z)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hz, C_1]
  have h00 : poleProduct z 0 0 = C (poleFunction n z) * poleMatrix z 0 0 +
    (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 0 := rfl
  have h01 : poleProduct z 0 1 = C (poleFunction n z) * ((X + C (poleShift n z)) *
    poleProduct z 0 0 + poleMatrix z 0 1) +
      (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 1 := rfl
  have h10 : poleProduct z 1 0 = C (poleFunction n z)⁻¹ * poleMatrix z 1 0 := rfl
  have h11 : poleProduct z 1 1 = (X + C (poleShift n z)) * poleMatrix z 1 0 +
    C (poleFunction n z)⁻¹ * poleMatrix z 1 1 := rfl
  rw [blockPolynomial_poleMap hn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h10, ← mul_assoc, h, one_mul]
  · rw [h11, add_sub_cancel_left, ← mul_assoc, h, one_mul]
  · rw [h00, add_sub_cancel_right]
  · rw [h01]
    ring

omit hn in
/-- The first row at a pole is `x - q` times the monic polynomial `C₁` and `E₁`. -/
theorem coeff_eq_one_of_coeffTendsto (hn : n ≠ 0) {l : Filter ℂ} [l.NeBot] {P : ℂ[X]}
    (hP : P.degree < n)
    (h0 : CoeffTendsto (fun z => blockPolynomial (u z) 0 0) l ((X - C q) * P)) :
    P.coeff (n - 1) = 1 := by
  have h2 : ∀ z, (blockPolynomial (u z) 0 0).coeff n = 1 := fun z => by
    have h3 : blockPolynomial (u z) 0 0 = X ^ n - tail (u z) 0 0 := rfl
    rw [h3, coeff_sub, coeff_X_pow_self, coeff_eq_zero_of_degree_lt (degree_tail_lt _ _ _),
      sub_zero]
  have h3 := h0 n
  simp only [h2] at h3
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_eq_zero_of_degree_lt hP, mul_zero, sub_zero] at h4
  rwa [← coeff_X_mul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]

/-- **The pole coordinates** have no pole. -/
theorem tendsto_poleCoordinates (hs : s ≠ 0) (hP : ∀ b, (P b).degree < n)
    (h0 : ∀ b, CoeffTendsto (fun z => blockPolynomial (u z) 0 b) (𝓝[≠] a) ((X - C q) * P b))
    (h1 : ∀ b, CoeffTendsto (fun z => C (z - a) * blockPolynomial (u z) 1 b) (𝓝[≠] a)
      (C s * P b))
    (hw : ∀ᶠ z in 𝓝[≠] a, poleFunction n (w z) ≠ 0 ∧ poleMap (w z) = u z) :
    Tendsto (fun z => (z - a)⁻¹ * poleFunction n (w z)) (𝓝[≠] a) (𝓝 s⁻¹) ∧
      Tendsto (fun z => (z - a) • w z) (𝓝[≠] a) (𝓝 0) := by
  have hne : ∀ᶠ z in 𝓝[≠] a, z - a ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun z hz => sub_ne_zero.2 hz
  have ht := tendsto_sub_nhdsNE a
  have hev := hw.mono fun z hz => hz.2 ▸ poleMatrix_eq hn hz.1
  have hP1 := coeff_eq_one_of_coeffTendsto hn (hP 0) (h0 0)
  have hf : Tendsto (fun z => (z - a)⁻¹ * poleFunction n (w z)) (𝓝[≠] a) (𝓝 s⁻¹) := by
    have h2 := (h1 0 (n - 1)).inv₀ (by simpa [hP1] using hs)
    simp only [coeff_C_mul, hP1, mul_one] at h2
    refine h2.congr' (hw.mono fun z hz => ?_)
    rw [← hz.2, coeff_blockPolynomial_poleMap hn, mul_inv, inv_inv]
  refine ⟨hf, ?_⟩
  obtain ⟨hf', hf0⟩ := tendsto_of_simpleZero hs hf
  have h10 : CoeffTendsto (fun z => poleMatrix (w z) 1 0) (𝓝[≠] a) (P 0) := by
    have h2 := (CoeffTendsto.C hf).mul (h1 0)
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul] at h2
    refine h2.congr' ((hne.and hev).mono fun z hz => ?_)
    beta_reduce
    rw [hz.2.1, ← mul_assoc, ← C_mul, mul_right_comm, inv_mul_cancel₀ hz.1, one_mul]
  have hσ : Tendsto (fun z => poleSum n (w z)) (𝓝[≠] a) (𝓝 ((X * P 0).coeff (n - 1))) := by
    simp only [poleSum_eq hn]
    exact (CoeffTendsto.const X).mul h10 (n - 1)
  have hk : Tendsto (fun z => poleShift n (w z)) (𝓝[≠] a)
      (𝓝 (q - 2 * (X * P 0).coeff (n - 1))) := by
    have h2 := ((h0 0 (n - 1)).neg).sub hσ
    rw [sub_mul, coeff_sub, coeff_C_mul, hP1] at h2
    refine (h2.congr' (hw.mono fun z hz => ?_)).trans_eq (congrArg 𝓝 (by ring))
    rw [poleShift_eq hn, hz.2]
  have hq : Tendsto (fun z => poleShift n (w z) + 2 * poleSum n (w z)) (𝓝[≠] a) (𝓝 q) := by
    simpa using hk.add (hσ.const_mul 2)
  have h11 : CoeffTendsto (fun z => poleMatrix (w z) 1 1) (𝓝[≠] a) (P 1) := by
    have h2 := ((CoeffTendsto.C hf).mul (h1 1)).sub ((CoeffTendsto.C hf0).mul
      (((CoeffTendsto.const X).add (CoeffTendsto.C hk)).mul h10))
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul, C_0, zero_mul, sub_zero] at h2
    refine h2.congr' ((hne.and hev).mono fun z hz => ?_)
    beta_reduce
    rw [hz.2.2.1, ← mul_assoc, ← C_mul, mul_right_comm, inv_mul_cancel₀ hz.1, one_mul, mul_sub]
  have h00 : CoeffTendsto (fun z => C (z - a) * poleMatrix (w z) 0 0) (𝓝[≠] a) 0 := by
    have h2 := (CoeffTendsto.C hf').mul ((h0 0).sub
      (((CoeffTendsto.const X).sub (CoeffTendsto.C hq)).mul h10))
    rw [sub_self, mul_zero] at h2
    refine h2.congr' ((hw.and hev).mono fun z hz => ?_)
    beta_reduce
    rw [← hz.2.2.2.1, ← mul_assoc, ← C_mul, inv_mul_cancel_right₀ hz.1.1]
  have h01 : CoeffTendsto (fun z => C (z - a) * poleMatrix (w z) 0 1) (𝓝[≠] a) 0 := by
    have h2 := (CoeffTendsto.C hf').mul (((h0 1).sub ((CoeffTendsto.C hf0).mul
      (((CoeffTendsto.const X).add (CoeffTendsto.C hk)).mul (h0 0)))).sub
        (((CoeffTendsto.const X).sub (CoeffTendsto.C hq)).mul h11))
    rw [C_0, zero_mul, sub_zero, sub_self, mul_zero] at h2
    refine h2.congr' ((hw.and hev).mono fun z hz => ?_)
    beta_reduce
    rw [← hz.2.2.2.2, ← mul_assoc, ← C_mul, inv_mul_cancel_right₀ hz.1.1]
  have hC := CoeffTendsto.C ht
  have h2 : ∀ {F : ℂ → ℂ[X]} {Q : ℂ[X]}, CoeffTendsto F (𝓝[≠] a) Q →
      CoeffTendsto (fun z => C (z - a) * F z) (𝓝[≠] a) 0 := fun h => by
    have h3 := hC.mul h
    rwa [C_0, zero_mul] at h3
  have hX := fun i => CoeffTendsto.const (α := ℂ) (l := 𝓝[≠] a) (X ^ i : ℂ[X])
  refine tendsto_of_coeffTendsto fun b c => ?_
  have h3 : ∀ z, tail ((z - a) • w z) b c = C (z - a) * tail (w z) b c := fun z => by
    rw [map_smul, Matrix.smul_apply, smul_eq_C_mul]
  have h4 : ∀ z, tail (w z) = poleMatrix (w z) -
      !![C (poleShift n (w z)) * X ^ (n - 1), C (poleSum n (w z)) * X ^ n - X ^ (n + 1);
        X ^ (n - 1) - C (poleFunction n (w z)) * X ^ (n - 1),
          -(C (poleShift n (w z)) * X ^ (n - 1))] := fun z => by
    have h5 : poleMatrix (w z) = tail (w z) + !![C (poleShift n (w z)) * X ^ (n - 1),
      C (poleSum n (w z)) * X ^ n; -C (poleFunction n (w z)) * X ^ (n - 1),
        -C (poleShift n (w z)) * X ^ (n - 1)] + !![0, -X ^ (n + 1); X ^ (n - 1), 0] := rfl
    rw [h5]
    ext1 b c
    fin_cases b <;> fin_cases c <;> simp <;> ring
  simp only [h3, h4, Matrix.sub_apply, mul_sub, map_zero, Matrix.zero_apply]
  have h5 : CoeffTendsto (fun z => C (z - a) * poleMatrix (w z) b c) (𝓝[≠] a) 0 := by
    fin_cases b <;> fin_cases c
    exacts [h00, h01, h2 h10, h2 h11]
  rw [← sub_self 0]
  refine h5.sub ?_
  have hk' := (CoeffTendsto.C hk).mul (hX (n - 1))
  fin_cases b <;> fin_cases c
  · exact h2 hk'
  · exact h2 (((CoeffTendsto.C hσ).mul (hX n)).sub (hX (n + 1)))
  · exact h2 ((hX (n - 1)).sub ((CoeffTendsto.C hf0).mul (hX (n - 1))))
  · have h6 := h2 ((CoeffTendsto.const 0).sub hk')
    simp only [zero_sub] at h6
    exact h6

/-- The pole coordinates of a holomorphic curve are holomorphic. -/
theorem differentiableAt_poleCoordinates {z : ℂ} (hu : DifferentiableAt ℂ u z)
    (hw : ∀ᶠ y in 𝓝 z, poleFunction n (w y) ≠ 0 ∧ poleMap (w y) = u y) :
    DifferentiableAt ℂ w z := by
  have hz := hw.self_of_nhds
  let e : Slice n ≃L[ℂ] Slice n := (LinearEquiv.ofInjectiveEndo
    (fderiv ℂ poleMap (w z)).toLinearMap
      (injective_fderiv_poleMap hn hz.1)).toContinuousLinearEquiv
  have h1 : HasStrictFDerivAt poleMap (e : Slice n →L[ℂ] Slice n) (w z) :=
    (contDiffAt_poleMap hn hz.1).hasStrictFDerivAt (by simp)
  have h2 := h1.localInverse_tendsto
  have h3 := h1.eventually_right_inverse
  have h4 := h1.to_localInverse.hasFDerivAt.differentiableAt
  rw [hz.2] at h2 h3 h4
  refine (h4.comp z hu).congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ y in 𝓝 (w z), poleFunction n y ≠ 0 := (isOpen_ne_fun
    (LinearMap.toContinuousLinearMap (poleFunction n)).continuous continuous_const).mem_nhds hz.1
  filter_upwards [hw, hu.continuousAt.eventually h3, (h2.comp hu.continuousAt).eventually h5]
    with y hy h3 h5
  exact injOn_poleMap hn hy.1 h5 (hy.2.trans h3.symm)

/-- **The rows near a simple zero of `f`**: the first one converges, the second one has a pole. -/
theorem coeffTendsto_poleMap (hs : s ≠ 0) {y : Slice n} (hy : Tendsto w (𝓝[≠] a) (𝓝 y))
    (hf : Tendsto (fun z => (z - a)⁻¹ * poleFunction n (w z)) (𝓝[≠] a) (𝓝 s⁻¹))
    (hw : ∀ᶠ z in 𝓝[≠] a, poleMap (w z) = u z) :
    (∀ b, CoeffTendsto (fun z => blockPolynomial (u z) 0 b) (𝓝[≠] a)
      ((X - C (poleShift n y + 2 * poleSum n y)) * poleMatrix y 1 b)) ∧
    ∀ b, CoeffTendsto (fun z => C (z - a) * blockPolynomial (u z) 1 b) (𝓝[≠] a)
      (C s * poleMatrix y 1 b) := by
  have hne : ∀ᶠ z in 𝓝[≠] a, z - a ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun z hz => sub_ne_zero.2 hz
  have ht := tendsto_sub_nhdsNE a
  have hL : ∀ L : Slice n →ₗ[ℂ] ℂ, Tendsto (fun z => L (w z)) (𝓝[≠] a) (𝓝 (L y)) := fun L =>
    ((LinearMap.toContinuousLinearMap L).continuous.tendsto y).comp hy
  have hF : ∀ b c, CoeffTendsto (fun z => poleMatrix (w z) b c) (𝓝[≠] a) (poleMatrix y b c) :=
    fun b c => (coeffTendsto_linearMap hy (Matrix.entryLinearMap ℂ ℂ[X] b c ∘ₗ poleTail n)).add
      (CoeffTendsto.const _)
  obtain ⟨hf', hf0⟩ := tendsto_of_simpleZero hs hf
  have hX := CoeffTendsto.const (α := ℂ) (l := 𝓝[≠] a) X
  have hk := hX.add (CoeffTendsto.C (hL (poleShift n)))
  have hq := hX.sub (CoeffTendsto.C (hL (poleShift n + (2 : ℂ) • poleSum n)))
  have h00 : CoeffTendsto (fun z => poleProduct (w z) 0 0) (𝓝[≠] a)
      ((X - C (poleShift n y + 2 * poleSum n y)) * poleMatrix y 1 0) := by
    have h2 := ((CoeffTendsto.C hf0).mul (hF 0 0)).add (hq.mul (hF 1 0))
    rw [C_0, zero_mul, zero_add] at h2
    exact h2
  have h01 : CoeffTendsto (fun z => poleProduct (w z) 0 1) (𝓝[≠] a)
      ((X - C (poleShift n y + 2 * poleSum n y)) * poleMatrix y 1 1) := by
    have h2 := ((CoeffTendsto.C hf0).mul ((hk.mul h00).add (hF 0 1))).add (hq.mul (hF 1 1))
    rw [C_0, zero_mul, zero_add] at h2
    exact h2
  have h10 : CoeffTendsto (fun z => C (z - a) * poleProduct (w z) 1 0) (𝓝[≠] a)
      (C s * poleMatrix y 1 0) := by
    refine ((CoeffTendsto.C hf').mul (hF 1 0)).congr' (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [C_mul, mul_assoc]
    rfl
  have h11 : CoeffTendsto (fun z => C (z - a) * poleProduct (w z) 1 1) (𝓝[≠] a)
      (C s * poleMatrix y 1 1) := by
    have h2 := ((CoeffTendsto.C ht).mul (hk.mul (hF 1 0))).add ((CoeffTendsto.C hf').mul (hF 1 1))
    rw [C_0, zero_mul, zero_add] at h2
    refine h2.congr' (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [C_mul, mul_assoc, ← mul_add]
    rfl
  refine ⟨Fin.forall_fin_two.2 ⟨h00.congr' ?_, h01.congr' ?_⟩,
    Fin.forall_fin_two.2 ⟨h10.congr' ?_, h11.congr' ?_⟩⟩
  all_goals
    refine hw.mono fun z hz => ?_
    beta_reduce
    rw [← hz, blockPolynomial_poleMap hn]

end SymplecticKhovanov
