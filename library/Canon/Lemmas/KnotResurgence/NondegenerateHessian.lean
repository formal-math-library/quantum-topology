/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KnotResurgence.StationaryExponent

/-!
# The second derivative of the leading exponent

The non-degenerate critical points of the state integral are the stationary points of the leading
exponent at which its second derivative is non-degenerate.

## Main results

* `NeumannZagierDatum.mem_nondegenerateCriticalPoints_iff_fderiv`
-/

open Complex Matrix

open scoped Real Topology

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι]

/-- The second derivative of a branch of `Li₂(e^(-w))`. -/
theorem hasDerivAt_deriv_dilogarithm {L : ℂ → ℂ} {z : ℂ}
    (hL : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ L w ∧ exp (deriv L w) = 1 - exp (-w)) :
    HasDerivAt (deriv L) (-(1 / (1 - exp z))) z := by
  have hd : DifferentiableAt ℂ (deriv L) z :=
    (analyticAt_iff_eventually_differentiableAt.2 (hL.mono fun _ h => h.1)).deriv.differentiableAt
  have h1 := hd.hasDerivAt.cexp
  have h2 : HasDerivAt (fun w => exp (deriv L w)) (exp (-z)) z := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hL.mono fun _ h => h.2)
    simpa using ((hasDerivAt_neg z).cexp.const_sub 1)
  have h3 := h1.unique h2
  rw [hL.self_of_nhds.2, exp_neg] at h3
  have hz : 1 - exp z ≠ 0 := fun h => exp_ne_zero (deriv L z) <| by
    rw [hL.self_of_nhds.2, exp_neg, ← sub_eq_zero.1 h, inv_one, sub_self]
  have h4 : exp z * (exp z)⁻¹ = 1 := mul_inv_cancel₀ (exp_ne_zero z)
  refine hd.hasDerivAt.congr_deriv ?_
  rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff hz]
  linear_combination -exp z * h3 - (1 + deriv (deriv L) z) * h4

/-- The gradient of the leading exponent. -/
theorem hasFDerivAt_exponent {b : ι → ℂ} {Q : Matrix ι ι ℂ} (hQ : Qᵀ = Q) {L : ι → ℂ → ℂ}
    {Z : ι → ℂ} (hL : ∀ j, DifferentiableAt ℂ (L j) (Z j)) :
    HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => -(π * I) * (Y ⬝ᵥ b) + Y ⬝ᵥ Q *ᵥ Y / 2 + ∑ j, L j (Y j))
      (∑ j, (-(π * I) * b j + (Q *ᵥ Z) j + deriv (L j) (Z j)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) Z := by
  have hp : ∀ j, HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => Y j) (.proj j) Z :=
    fun j => hasFDerivAt_apply j Z
  have hf := ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hp j).mul_const (b j)).const_mul (-(π * I))).add
    (((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hp j).mul
      (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hp k).const_mul (Q j k))).mul_const
        (2 : ℂ)⁻¹).add
      (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hL j).hasDerivAt.comp_hasFDerivAt Z (hp j)))
  have hsymm : ∀ v : ι → ℂ, Z ⬝ᵥ Q *ᵥ v = v ⬝ᵥ Q *ᵥ Z := fun v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]
  refine (hf.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  · ext v
    have h := hsymm v
    simp only [dotProduct, mulVec, mul_comm (v _)] at h
    simp [mulVec, dotProduct, Finset.sum_add_distrib, add_mul, h, mul_assoc, ← Finset.mul_sum]
    ring
  · simp [dotProduct, mulVec, div_eq_mul_inv, add_assoc]

/-- The second derivative of the leading exponent. -/
theorem hasFDerivAt_fderiv_exponent {b : ι → ℂ} {Q : Matrix ι ι ℂ} (hQ : Qᵀ = Q) {L : ι → ℂ → ℂ}
    {Z : ι → ℂ} (hL : ∀ j, ∀ᶠ w in 𝓝 (Z j),
      DifferentiableAt ℂ (L j) w ∧ exp (deriv (L j) w) = 1 - exp (-w)) :
    HasFDerivAt (𝕜 := ℂ) (fderiv ℂ fun Y : ι → ℂ =>
        -(π * I) * (Y ⬝ᵥ b) + Y ⬝ᵥ Q *ᵥ Y / 2 + ∑ j, L j (Y j))
      (∑ j, (∑ k, Q j k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k +
          -(1 / (1 - exp (Z j))) • ContinuousLinearMap.proj j).smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)) Z := by
  have hev : ∀ᶠ Y : ι → ℂ in 𝓝 Z, ∀ j, DifferentiableAt ℂ (L j) (Y j) :=
    Filter.eventually_all.2 fun j =>
      (continuous_apply j).continuousAt.eventually ((hL j).mono fun _ h => h.1)
  refine HasFDerivAt.congr_of_eventuallyEq ?_
    (hev.mono fun Y h => (hasFDerivAt_exponent hQ h).fderiv)
  have hp : ∀ j, HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => Y j) (.proj j) Z :=
    fun j => hasFDerivAt_apply j Z
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have hg : HasFDerivAt (𝕜 := ℂ) (fun Y : ι → ℂ => -(π * I) * b j + (Q *ᵥ Y) j + deriv (L j) (Y j))
      (∑ k, Q j k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k +
        -(1 / (1 - exp (Z j))) • ContinuousLinearMap.proj j) Z :=
    ((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      (hp k).const_mul (Q j k)).const_add _).add
        (HasDerivAt.comp_hasFDerivAt (h₂ := deriv (L j)) (f := fun Y : ι → ℂ => Y j) Z
          (hasDerivAt_deriv_dilogarithm (hL j)) (hp j))
  exact hg.smul_const (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)

variable [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The one-loop invariant is non-zero exactly when the second derivative of the exponent is
non-degenerate. -/
theorem oneLoop_ne_zero_iff (hB : D.B.det ≠ 0) : D.oneLoop ≠ 0 ↔ ∀ v : ι → ℂ,
    (∀ j, (D.quadraticMatrix *ᵥ v) j = v j / (1 - D.z j)) → v = 0 := by
  have h0 : ∀ j, D.z j ≠ 0 := fun j => (D.z_ne j).1
  have h1 : ∀ j, 1 - D.z j ≠ 0 := fun j => sub_ne_zero.2 (D.z_ne j).2.symm
  have h2 : ∀ j, 1 - 1 / D.z j ≠ 0 := fun j h => h1 j <| by
    field_simp [h0 j] at h
    linear_combination -h
  set B := D.B.map (Int.cast : ℤ → ℂ) with hBc
  set A := D.A.map (Int.cast : ℤ → ℂ) with hAc
  have hu : IsUnit B.det :=
    isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  have hm : (∏ j, D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (zpow_ne_zero _ (h0 j)) (zpow_ne_zero _ (h2 j))
  have h3 : D.oneLoop ≠ 0 ↔
      (A * diagonal (fun j => 1 - 1 / D.z j) + B * diagonal (fun j => (D.z j)⁻¹)).det ≠ 0 := by
    rw [oneLoop, ← hAc, ← hBc, Ne, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero,
      or_iff_left hm]
  have key : ∀ w : ι → ℂ,
      (A * diagonal (fun j => 1 - 1 / D.z j) + B * diagonal (fun j => (D.z j)⁻¹)) *ᵥ w = 0 ↔
        ∀ j, (D.quadraticMatrix *ᵥ fun j => (1 - 1 / D.z j) * w j) j =
          (1 - 1 / D.z j) * w j / (1 - D.z j) := fun w => by
    have h4 : (A * diagonal (fun j => 1 - 1 / D.z j) + B * diagonal (fun j => (D.z j)⁻¹)) *ᵥ w =
        B *ᵥ (D.quadraticMatrix *ᵥ (fun j => (1 - 1 / D.z j) * w j) +
          fun j => (D.z j)⁻¹ * w j) := by
      have hd : ∀ c : ι → ℂ, diagonal c *ᵥ w = fun j => c j * w j :=
        fun c => funext fun j => mulVec_diagonal c w j
      rw [mulVec_add, mulVec_mulVec, quadraticMatrix, mul_nonsing_inv_cancel_left _ _ hu,
        add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hd, hd]
    rw [h4, ← mulVec_zero B,
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)).eq_iff, funext_iff]
    refine forall_congr' fun j => ?_
    have h5 : (1 - 1 / D.z j) * w j / (1 - D.z j) = -((D.z j)⁻¹ * w j) := by
      field_simp [h0 j, h1 j]
      ring
    rw [h5, Pi.add_apply, Pi.zero_apply, eq_neg_iff_add_eq_zero]
  rw [h3, Ne, ← exists_mulVec_eq_zero_iff, not_exists]
  constructor
  · intro h v hv
    by_contra hne
    have h6 : (fun j => (1 - 1 / D.z j) * (v j / (1 - 1 / D.z j))) = v :=
      funext fun j => mul_div_cancel₀ _ (h2 j)
    refine h (fun j => v j / (1 - 1 / D.z j)) ⟨fun h => hne ?_, (key _).2 fun j => ?_⟩
    · rw [← h6]
      exact funext fun j => by rw [show v j / (1 - 1 / D.z j) = 0 from congrFun h j, mul_zero]; rfl
    · rw [h6, mul_div_cancel₀ _ (h2 j)]
      exact hv j
  · intro h v ⟨hv, hv'⟩
    exact hv <| funext fun j =>
      (mul_eq_zero.1 (congrFun (h _ ((key v).1 hv')) j)).resolve_left (h2 j)

/-- A combination of the coordinates vanishes exactly when its coefficients do. -/
theorem sum_smulRight_proj_apply_eq_zero_iff (h : ι → (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) :
    (∑ j, (h j).smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)) v = 0 ↔
      ∀ j, h j v = 0 := by
  refine ⟨fun h0 j => ?_, fun h0 => by simp [h0]⟩
  simpa [_root_.sum_apply, Pi.single_apply] using
    congrArg (fun p : (ι → ℂ) →L[ℂ] ℂ => p (Pi.single j 1)) h0

/-- **The non-degenerate critical points** are the shapes of the points at which the leading
exponent `E` of the integrand is stationary, for some branches `L j` of the dilogarithms
`Li₂(e^(-w))`, with non-degenerate second derivative. -/
theorem mem_nondegenerateCriticalPoints_iff_fderiv (hB : D.B.det ≠ 0) {z : ι → ℂ} :
    z ∈ D.nondegenerateCriticalPoints ↔
      ∃ (Z : ι → ℂ) (L : ι → ℂ → ℂ) (E : (ι → ℂ) → ℂ), (∀ j, exp (Z j) = z j) ∧
        (∀ j, ∀ᶠ w in 𝓝 (Z j),
          DifferentiableAt ℂ (L j) w ∧ exp (deriv (L j) w) = 1 - exp (-w)) ∧
        (∀ Y, E Y = -(π * I) * (Y ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) +
          Y ⬝ᵥ ((D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ)) *ᵥ Y / 2 +
          ∑ j, L j (Y j)) ∧
        HasFDerivAt (𝕜 := ℂ) E 0 Z ∧ Function.Injective (fderiv ℂ (fderiv ℂ E) Z) := by
  have key : ∀ (h : z ∈ D.criticalShapes) (Z : ι → ℂ) (L : ι → ℂ → ℂ), (∀ j, exp (Z j) = z j) →
      (∀ j, ∀ᶠ w in 𝓝 (Z j),
        DifferentiableAt ℂ (L j) w ∧ exp (deriv (L j) w) = 1 - exp (-w)) →
      ((D.atCriticalPoint h).oneLoop ≠ 0 ↔ Function.Injective (fderiv ℂ (fderiv ℂ fun Y : ι → ℂ =>
        -(π * I) * (Y ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) +
          Y ⬝ᵥ ((D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ)) *ᵥ Y / 2 +
          ∑ j, L j (Y j)) Z)) := fun h Z L hZ hL => by
    have hQ : ((D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ))ᵀ =
        (D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ) :=
      ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB
    rw [(hasFDerivAt_fderiv_exponent hQ hL).fderiv, oneLoop_ne_zero_iff (D.atCriticalPoint h) hB,
      injective_iff_map_eq_zero]
    refine forall_congr' fun v => imp_congr_left ?_
    rw [sum_smulRight_proj_apply_eq_zero_iff]
    refine forall_congr' fun j => ?_
    simp only [mulVec, dotProduct, quadraticMatrix, atCriticalPoint, _root_.add_apply,
      _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      hZ, neg_mul, one_div_mul_eq_div]
    rw [← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨Z, hZ, hz⟩ := id h
    obtain ⟨L, hL, hE⟩ := (D.mem_criticalPoints_iff_stationary_exponent hB).1 hZ
    exact ⟨Z, L, _, hz, hL, fun _ => rfl, hE, (key h Z L hz hL).1 (h' h)⟩
  · rintro ⟨Z, L, E, hz, hL, hE, hE', hi⟩
    obtain rfl : E = _ := funext hE
    have h : z ∈ D.criticalShapes :=
      ⟨Z, (D.mem_criticalPoints_iff_stationary_exponent hB).2 ⟨L, hL, hE'⟩, hz⟩
    exact ⟨h, fun _ => (key h Z L hz hL).2 hi⟩

end NeumannZagierDatum
