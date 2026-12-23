/-
Averages of gauge transformations: the normalised average of unit functions which are near each
other, and the transform of a connection form by it.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion

/-!
# Averages of gauge transformations

A connection form on a vector space is a function `A` whose values are linear maps to the
imaginary quaternions.  The transform of `A` by a function `u` to the unit quaternions is
`u⁻¹ (du + A u)`, so its size is that of the covariant derivative `du + A u`.

## Main definitions

* `FurtherProofs.PropertyP.leftCovDeriv A u`: the covariant derivative `du + A u`.

## Main results

* `FurtherProofs.PropertyP.norm_leftCovDeriv_average_le`: the covariant derivative of the
  normalised average of unit functions.
* `FurtherProofs.PropertyP.norm_fderiv_star_mul_le`: the differential of the transition between
  two unit functions.
-/

open Filter Finset
open scoped Quaternion RightActions InnerProductSpace Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariant derivative `du + A u` of a function with values in the quaternions. -/
def leftCovDeriv (A : E → E →L[ℝ] ℍ[ℝ]) (u : E → ℍ[ℝ]) (x : E) : E →L[ℝ] ℍ[ℝ] :=
  fderiv ℝ u x + A x <• u x

variable {A : E → E →L[ℝ] ℍ[ℝ]} {u v : E → ℍ[ℝ]} {x : E}

theorem leftCovDeriv_apply (A : E → E →L[ℝ] ℍ[ℝ]) (u : E → ℍ[ℝ]) (x w : E) :
    leftCovDeriv A u x w = fderiv ℝ u x w + A x w * u x :=
  rfl

theorem continuousOn_leftCovDeriv {D : Set E} (hD : IsOpen D) (hA : ContinuousOn A D)
    (hu : ContDiffOn ℝ 1 u D) : ContinuousOn (leftCovDeriv A u) D :=
  (hu.continuousOn_fderiv_of_isOpen hD le_rfl).add
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp_continuousOn
      hu.continuousOn).clm_comp hA)

/-- The transform of `A` by a unit function has the size of the covariant derivative. -/
theorem norm_gaugeForm (hu : ‖u x‖ = 1) :
    ‖Local.gaugeForm u A x‖ = ‖leftCovDeriv A u x‖ := by
  have h (w : E) : ‖Local.gaugeForm u A x w‖ = ‖leftCovDeriv A u x w‖ := by
    rw [Local.gaugeForm_apply, mul_assoc, ← mul_add, norm_mul, norm_inv, hu, inv_one, one_mul,
      add_comm, leftCovDeriv_apply]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_)
  · exact (h w).trans_le ((leftCovDeriv A u x).le_opNorm w)
  · exact (h w).symm.trans_le ((Local.gaugeForm u A x).le_opNorm w)

/-- Multiplication by a constant from the right. -/
theorem leftCovDeriv_mul_const_apply (hu : DifferentiableAt ℝ u x) (c : ℍ[ℝ]) (w : E) :
    leftCovDeriv A (fun y => u y * c) x w = leftCovDeriv A u x w * c := by
  rw [leftCovDeriv_apply, leftCovDeriv_apply, fderiv_mul_const' hu, add_mul, mul_assoc]
  rfl

theorem norm_leftCovDeriv_mul_const (hu : DifferentiableAt ℝ u x) {c : ℍ[ℝ]} (hc : ‖c‖ = 1) :
    ‖leftCovDeriv A (fun y => u y * c) x‖ = ‖leftCovDeriv A u x‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_)
  · rw [leftCovDeriv_mul_const_apply hu, norm_mul, hc, mul_one]
    exact (leftCovDeriv A u x).le_opNorm w
  · have h := (leftCovDeriv A (fun y => u y * c) x).le_opNorm w
    rwa [leftCovDeriv_mul_const_apply hu, norm_mul, hc, mul_one] at h

/-- Multiplication by an imaginary quaternion is skew. -/
theorem inner_mul_self_of_re_eq_zero {a : ℍ[ℝ]} (ha : a.re = 0) (q : ℍ[ℝ]) :
    ⟪q, a * q⟫_ℝ = 0 := by
  rw [real_inner_comm, Quaternion.inner_def, mul_assoc, Quaternion.self_mul_star]
  simp [ha]

/-- The covariant derivative of a unit function is orthogonal to it. -/
theorem inner_leftCovDeriv_self (hA : ∀ w, (A x w).re = 0) (hu : DifferentiableAt ℝ u x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (w : E) : ⟪u x, leftCovDeriv A u x w⟫_ℝ = 0 := by
  rw [leftCovDeriv_apply, inner_add_right, inner_mul_self_of_re_eq_zero (hA w), add_zero]
  have h := hu.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun y => ‖u y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy => by simp [hy])
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L w) (h.unique h2)
  simpa using h3

/-- The covariant derivative of a normalised function. -/
theorem norm_leftCovDeriv_normalize_le (hA : ∀ w, (A x w).re = 0) (hu : DifferentiableAt ℝ u x)
    (h0 : u x ≠ 0) (w : E) (t : ℝ) :
    ‖leftCovDeriv A (fun y => ‖u y‖⁻¹ • u y) x w‖ ≤ ‖u x‖⁻¹ * ‖leftCovDeriv A u x w - t • u x‖ := by
  have hn : DifferentiableAt ℝ (fun y => ‖u y‖⁻¹) x := (hu.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  set U := fun y => ‖u y‖⁻¹ • u y with hU
  have hUd : DifferentiableAt ℝ U x := hn.smul hu
  have h1 : leftCovDeriv A U x w =
      ‖u x‖⁻¹ • leftCovDeriv A u x w + fderiv ℝ (fun y => ‖u y‖⁻¹) x w • u x := by
    rw [leftCovDeriv_apply, leftCovDeriv_apply, hU, fderiv_fun_smul hn hu]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, mul_smul_comm, smul_add]
    abel
  have h2 : ⟪u x, leftCovDeriv A U x w⟫_ℝ = 0 := by
    have h := inner_leftCovDeriv_self hA hUd (u := U) (by
      filter_upwards [hu.continuousAt.eventually_ne h0] with y hy
      rw [hU, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]) w
    rw [hU, real_inner_smul_left] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h0))
  set X := leftCovDeriv A U x w
  rcases eq_or_ne X 0 with h3 | h3
  · rw [h3, norm_zero]
    positivity
  have h4 : ‖X‖ * ‖X‖ = ⟪X, ‖u x‖⁻¹ • (leftCovDeriv A u x w - t • u x)⟫_ℝ := by
    have h5 : ⟪X, u x⟫_ℝ = 0 := by rw [real_inner_comm, h2]
    rw [← real_inner_self_eq_norm_mul_norm, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, h5, mul_zero, sub_zero, ← real_inner_smul_right]
    nth_rw 2 [h1]
    rw [inner_add_right, real_inner_smul_right _ (u x), h5, mul_zero, add_zero]
  refine le_of_mul_le_mul_left (h4.trans_le ((real_inner_le_norm _ _).trans_eq ?_))
    (norm_pos_iff.2 h3)
  rw [norm_smul, norm_inv, norm_norm]

theorem contDiffAt_normalize {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u x) (h0 : u x ≠ 0) :
    ContDiffAt ℝ n (fun y => ‖u y‖⁻¹ • u y) x :=
  ((hu.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hu

/-- **The covariant derivative of an average**: for unit functions `v i` near each other and weights
`ψ i` with sum at least one. -/
theorem norm_leftCovDeriv_average_le {ι : Type*} [Fintype ι] {ψ : ι → E → ℝ} {v : ι → E → ℍ[ℝ]}
    {J : Finset ι} {η : ℝ} (hA : ∀ w, (A x w).re = 0) (h0 : ∀ i ∉ J, ψ i =ᶠ[𝓝 x] 0)
    (hψ : ∀ i ∈ J, DifferentiableAt ℝ (ψ i) x) (hψ0 : ∀ i ∈ J, 0 ≤ ψ i x)
    (h1 : 1 ≤ ∑ i ∈ J, ψ i x) (hv : ∀ i ∈ J, DifferentiableAt ℝ (v i) x)
    (hn : ∀ i ∈ J, ‖v i x‖ = 1) (hη : ∀ i ∈ J, ∀ j ∈ J, ‖v i x - v j x‖ ≤ η) (hη2 : η ≤ 1 / 2) :
    1 / 2 ≤ ‖∑ i, ψ i x • v i x‖ ∧
      ‖leftCovDeriv A (fun y => ‖∑ i, ψ i y • v i y‖⁻¹ • ∑ i, ψ i y • v i y) x‖ ≤
        2 * ∑ i ∈ J, (‖leftCovDeriv A (v i) x‖ + η * ‖fderiv ℝ (ψ i) x‖) := by
  set Ψ := ∑ i ∈ J, ψ i x
  set V := fun y => ∑ i, ψ i y • v i y with hV
  have hVJ : V =ᶠ[𝓝 x] fun y => ∑ i ∈ J, ψ i y • v i y := by
    have : ∀ᶠ y in 𝓝 x, ∀ i, i ∉ J → ψ i y = 0 := eventually_all.2 fun i => by
      by_cases hi : i ∈ J
      · simp [hi]
      · filter_upwards [h0 i hi] with y hy _ using hy
    filter_upwards [this] with y hy
    exact (Finset.sum_subset (subset_univ J) fun i _ hi => by rw [hy i hi, zero_smul]).symm
  have hVx : V x = ∑ i ∈ J, ψ i x • v i x := hVJ.eq_of_nhds
  have hΨ : 0 < Ψ := one_pos.trans_le h1
  have hdist (i) (hi : i ∈ J) : ‖Ψ • v i x - V x‖ ≤ Ψ * η := by
    rw [hVx, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hψ0 j hj)]
    exact mul_le_mul_of_nonneg_left (hη i hi j hj) (hψ0 j hj)
  obtain ⟨i₀, hi₀⟩ : J.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [Ψ, h] at hΨ
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη i₀ hi₀ i₀ hi₀)
  have hVn : Ψ / 2 ≤ ‖V x‖ := by
    have h2 := norm_sub_norm_le (Ψ • v i₀ x) (V x)
    rw [norm_smul, hn i₀ hi₀, Real.norm_of_nonneg hΨ.le, mul_one] at h2
    nlinarith [hdist i₀ hi₀]
  have hV0 : V x ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨by linarith, ?_⟩
  have hVd : DifferentiableAt ℝ V x := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hVJ
    exact DifferentiableAt.fun_sum fun i hi => (hψ i hi).smul (hv i hi)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine (norm_leftCovDeriv_normalize_le hA hVd hV0 w
    ((∑ i ∈ J, fderiv ℝ (ψ i) x w) / Ψ)).trans ?_
  have hDV : leftCovDeriv A V x w - ((∑ i ∈ J, fderiv ℝ (ψ i) x w) / Ψ) • V x =
      ∑ i ∈ J, (ψ i x • leftCovDeriv A (v i) x w +
        (fderiv ℝ (ψ i) x w / Ψ) • (Ψ • v i x - V x)) := by
    have h2 : fderiv ℝ V x w = ∑ i ∈ J, (ψ i x • fderiv ℝ (v i) x w +
        fderiv ℝ (ψ i) x w • v i x) := by
      rw [hVJ.fderiv_eq, fderiv_fun_sum fun i hi => (hψ i hi).fun_smul (hv i hi),
        _root_.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [fderiv_fun_smul (hψ i hi) (hv i hi)]
      rfl
    rw [leftCovDeriv_apply, h2, Finset.sum_div, Finset.sum_smul]
    nth_rw 1 [hVx]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [leftCovDeriv_apply, smul_sub, smul_smul, div_mul_cancel₀ _ hΨ.ne', smul_add,
      mul_smul_comm]
    abel
  have hterm : ‖∑ i ∈ J, (ψ i x • leftCovDeriv A (v i) x w +
      (fderiv ℝ (ψ i) x w / Ψ) • (Ψ • v i x - V x))‖ ≤
      Ψ * ((∑ i ∈ J, (‖leftCovDeriv A (v i) x‖ + η * ‖fderiv ℝ (ψ i) x‖)) * ‖w‖) := by
    rw [Finset.sum_mul J fun i => ‖leftCovDeriv A (v i) x‖ + η * ‖fderiv ℝ (ψ i) x‖,
      Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i hi => (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_div, Real.norm_of_nonneg (hψ0 i hi), Real.norm_of_nonneg hΨ.le,
      add_mul, mul_add]
    have h3 : ψ i x ≤ Ψ := Finset.single_le_sum hψ0 hi
    have h4 := (leftCovDeriv A (v i) x).le_opNorm w
    have h5 := (fderiv ℝ (ψ i) x).le_opNorm w
    refine add_le_add (mul_le_mul h3 h4 (norm_nonneg _) hΨ.le) ?_
    calc ‖fderiv ℝ (ψ i) x w‖ / Ψ * ‖Ψ • v i x - V x‖
        ≤ ‖fderiv ℝ (ψ i) x‖ * ‖w‖ / Ψ * (Ψ * η) := by
          gcongr
          exact hdist i hi
      _ = 1 * (η * ‖fderiv ℝ (ψ i) x‖ * ‖w‖) := by
          field_simp
      _ ≤ _ := by gcongr
  rw [hDV]
  calc ‖V x‖⁻¹ * _ ≤ (Ψ / 2)⁻¹ * (Ψ * ((∑ i ∈ J, (‖leftCovDeriv A (v i) x‖ +
        η * ‖fderiv ℝ (ψ i) x‖)) * ‖w‖)) := by gcongr
    _ = _ := by field_simp

/-- **The transition between two unit functions**: its differential is bounded by the covariant
derivatives. -/
theorem norm_fderiv_star_mul_le (hA : ∀ w, (A x w).re = 0) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (hu1 : ‖u x‖ = 1) (hv1 : ‖v x‖ = 1) :
    ‖fderiv ℝ (fun y => star (u y) * v y) x‖ ≤ ‖leftCovDeriv A u x‖ + ‖leftCovDeriv A v x‖ := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h : fderiv ℝ (fun y => star (u y) * v y) x w =
      star (leftCovDeriv A u x w) * v x + star (u x) * leftCovDeriv A v x w := by
    have h1 : star (A x w) = -A x w := Quaternion.star_eq_neg.2 (hA w)
    rw [fderiv_fun_mul' hu.star hv, fderiv_star, leftCovDeriv_apply, leftCovDeriv_apply, star_add,
      star_mul, h1]
    simp [add_mul, mul_add, mul_assoc]
    abel
  rw [h, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_star, hv1, mul_one]
    exact (leftCovDeriv A u x).le_opNorm w
  · rw [norm_mul, norm_star, hu1, one_mul]
    exact (leftCovDeriv A v x).le_opNorm w

/-- The square of the differential of the transition between two unit functions. -/
theorem enorm_fderiv_star_mul_sq_le (hA : ∀ w, (A x w).re = 0) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (hu1 : ‖u x‖ = 1) (hv1 : ‖v x‖ = 1) :
    ‖fderiv ℝ (fun y => star (u y) * v y) x‖ₑ ^ 2 ≤
      2 * ‖leftCovDeriv A u x‖ₑ ^ 2 + 2 * ‖leftCovDeriv A v x‖ₑ ^ 2 := by
  have h := norm_fderiv_star_mul_le hA hu hv hu1 hv1
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_)
  exact (add_sq_le).trans_eq (mul_add _ _ _)

end FurtherProofs.PropertyP
