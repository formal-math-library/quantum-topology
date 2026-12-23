/-
Lower bounds far out on an end for operators without kernel on the slices.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompactInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndFlow

/-!
# Lower bounds far out

Let `T` be a symmetric operator with compact resolvent and without kernel.  Solutions of
`u' + T u = z` on a half line with values in its Hilbert space which vanish near the end of the half
line are bounded by `z`: for each eigenvector this is an equation for real functions.

## Main results

* `FurtherProofs.PropertyP.exists_norm_le_halfLine`: the equation `u' + μ u = z`.
* `FurtherProofs.PropertyP.exists_forall_norm_le`: the lower bound, with a uniform constant.
* `FurtherProofs.PropertyP.exists_norm_le_of_injective`: the lower bound.
-/

open Set MeasureTheory
open ContinuousLinearMap (adjoint)
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

/-- Functions which are orthogonal to the exponential are limits of `μ h - h'`. -/
theorem mem_closure_of_inner_exp {μ : ℝ} (hμ : 0 < μ) {y : HalfLineL2}
    (hy : ⟪(memLp_exp hμ).toLp _, y⟫ = 0) :
    y ∈ closure (range fun h => halfLineToLp (μ • h - halfLineDeriv h)) := by
  set w : HalfLineL2 := (memLp_exp hμ).toLp _
  have hw : w =ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-μ * t) := (memLp_exp hμ).coeFn_toLp
  set f : halfLineTests →ₗ[ℝ] HalfLineL2 := halfLineToLp ∘ₗ (μ • LinearMap.id - halfLineDeriv)
  have h1 : (range fun h => halfLineToLp (μ • h - halfLineDeriv h)) = f.range := rfl
  rw [h1, ← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
  intro u hu
  obtain ⟨c, hc⟩ := exists_ae_eq_exp (μ := -μ) (u := u) fun h => by
    have h2 := hu (f h) ⟨h, rfl⟩
    rw [show halfLineDeriv h + (-μ) • h = -(μ • h - halfLineDeriv h) by module, map_neg,
      inner_neg_left]
    exact neg_eq_zero.2 h2
  have h3 : u = c • w := Lp.ext (hc.trans (by
    filter_upwards [Lp.coeFn_smul c w, hw] with t ht ht'
    rw [ht, Pi.smul_apply, ht', smul_eq_mul]))
  rw [h3, real_inner_smul_left, hy, mul_zero]

/-- Test functions are bounded by their images. -/
theorem norm_le_norm_halfLineStep (μ : ℝ) (h : halfLineTests) :
    |μ| * ‖halfLineToLp h‖ ≤ ‖halfLineToLp (μ • h - halfLineDeriv h)‖ := by
  have h0 : ⟪halfLineToLp h, halfLineToLp (halfLineDeriv h)⟫ = 0 := by
    have h1 := inner_halfLineDeriv h h
    rw [real_inner_comm] at h1
    linarith
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_left, h0, mul_pow, norm_smul, mul_pow,
    Real.norm_eq_abs]
  nlinarith [sq_nonneg ‖halfLineToLp (halfLineDeriv h)‖]

/-- **The equation `u' + μ u = z` on a half line** for functions which vanish near its end: the
solution is bounded by the right side. -/
theorem exists_norm_le_halfLine {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ,
    δ ≤ |μ| → ∀ u z : HalfLineL2, (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≤ R → u t = 0) →
      (∀ h, ⟪halfLineToLp h, z⟫ = ⟪halfLineToLp (μ • h - halfLineDeriv h), u⟫) → ‖u‖ ≤ C * ‖z‖ := by
  have hexp : ∀ μ, δ ≤ μ → Real.exp (-2 * μ * R) ≤ Real.exp (-2 * δ * R) := fun μ hμ =>
    Real.exp_le_exp.2 (by nlinarith)
  have hδR : Real.exp (-2 * δ * R) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hδ hR])
  refine ⟨δ⁻¹ * (1 + (1 - Real.exp (-2 * δ * R))⁻¹), by
    have := inv_pos.2 (sub_pos.2 hδR)
    positivity, fun μ hμ u z hu h => ?_⟩
  have hμ0 : 0 < |μ| := hδ.trans_le hμ
  -- pairings with limits of the functions `μ h - h'`
  have key : ∀ y ∈ closure (range fun h => halfLineToLp (μ • h - halfLineDeriv h)),
      ⟪y, u⟫ ≤ δ⁻¹ * ‖y‖ * ‖z‖ := by
    refine fun y hy => closure_minimal (t := {y : HalfLineL2 | ⟪y, u⟫ ≤ δ⁻¹ * ‖y‖ * ‖z‖}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) hy
    rintro _ ⟨k, rfl⟩
    show ⟪halfLineToLp (μ • k - halfLineDeriv k), u⟫ ≤ _
    rw [← h]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    rw [← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]
    exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (norm_le_norm_halfLineStep μ k)
  have hfin : ∀ (y : HalfLineL2) (c : ℝ), 1 ≤ c → c ≤ 1 + (1 - Real.exp (-2 * δ * R))⁻¹ →
      y ∈ closure (range fun h => halfLineToLp (μ • h - halfLineDeriv h)) → ⟪y, u⟫ = ‖u‖ ^ 2 →
      ‖y‖ ≤ c * ‖u‖ → ‖u‖ ≤ δ⁻¹ * (1 + (1 - Real.exp (-2 * δ * R))⁻¹) * ‖z‖ := by
    intro y c hc1 hc hy h1 h2
    have h3 := key y hy
    rw [h1] at h3
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]
      have := inv_pos.2 (sub_pos.2 hδR)
      positivity
    · refine le_of_mul_le_mul_left ?_ h0
      calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq _).symm
        _ ≤ δ⁻¹ * ‖y‖ * ‖z‖ := h3
        _ ≤ δ⁻¹ * ((1 + (1 - Real.exp (-2 * δ * R))⁻¹) * ‖u‖) * ‖z‖ := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_right hc h0.le)
        _ = _ := by ring
  rcases lt_or_gt_of_ne (abs_pos.1 hμ0) with hneg | hpos
  · refine hfin u 1 le_rfl (by
      have := inv_pos.2 (sub_pos.2 hδR)
      linarith) ?_ (real_inner_self_eq_norm_sq u) (one_mul _).ge
    refine closure_mono ?_ (denseRange_halfLineStep (neg_pos.2 hneg) u)
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, congrArg halfLineToLp (show μ • -k - halfLineDeriv (-k) =
      halfLineDeriv k + (-μ) • k by rw [map_neg]; module)⟩
  · set w : HalfLineL2 := (memLp_exp hpos).toLp _ with hw_def
    have hw : w =ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-μ * t) :=
      (memLp_exp hpos).coeFn_toLp
    have hm : MemLp ((Iic R).indicator fun t => Real.exp (-μ * t)) 2
      (volume.restrict (Ioi (0 : ℝ))) := (memLp_exp hpos).indicator measurableSet_Iic
    set w₀ : HalfLineL2 := hm.toLp _
    have hw₀ : w₀ =ᵐ[volume.restrict (Ioi 0)] (Iic R).indicator fun t => Real.exp (-μ * t) :=
      hm.coeFn_toLp
    have h1 : ⟪w₀, u⟫ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw₀, hu] with t h1 h2
      rw [h1]
      rcases le_or_gt t R with ht | ht
      · rw [h2 ht, inner_zero_right, Pi.zero_apply]
      · rw [indicator_of_notMem (notMem_Iic.2 ht), inner_zero_left, Pi.zero_apply]
    have hsq : ∀ t : ℝ, Real.exp (-μ * t) * Real.exp (-μ * t) = Real.exp (-2 * μ * t) := fun t => by
      rw [← Real.exp_add]
      ring_nf
    have hneg : -2 * μ < 0 := by linarith
    have h2 : ‖w‖ ^ 2 = (2 * μ)⁻¹ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine (integral_congr_ae (g := fun t => Real.exp (-2 * μ * t)) ?_).trans
        ((integral_exp_mul_Ioi hneg 0).trans ?_)
      · filter_upwards [hw] with t ht
        rw [ht, ← hsq]
        rfl
      · rw [mul_zero, Real.exp_zero]
        field_simp
    have h3 : ⟪w₀, w⟫ = (1 - Real.exp (-2 * μ * R)) * (2 * μ)⁻¹ := by
      have hi : IntegrableOn (fun t => Real.exp (-2 * μ * t)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi hneg 0
      rw [L2.inner_def]
      refine (integral_congr_ae (g := (Iic R).indicator fun t => Real.exp (-2 * μ * t)) ?_).trans ?_
      · filter_upwards [hw, hw₀] with t ht ht'
        rw [ht, ht']
        rcases le_or_gt t R with h | h
        · rw [indicator_of_mem (mem_Iic.2 h), indicator_of_mem (mem_Iic.2 h), ← hsq]
          rfl
        · rw [indicator_of_notMem (notMem_Iic.2 h), indicator_of_notMem (notMem_Iic.2 h),
            inner_zero_left]
      · rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
          ← intervalIntegral.integral_of_le hR.le]
        have h4 := intervalIntegral.integral_interval_add_Ioi hi
          (hi.mono_set (Ioi_subset_Ioi hR.le))
        rw [integral_exp_mul_Ioi hneg, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero] at h4
        rw [eq_sub_of_add_eq h4]
        field_simp
    have h4 : ‖w₀‖ ≤ ‖w‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hw, hw₀] with t ht ht'
      rw [ht, ht']
      exact norm_indicator_le_norm_self _ _
    have h5 : 0 < 1 - Real.exp (-2 * μ * R) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith [mul_pos hpos hR]
    have h6 : 0 < ⟪w₀, w⟫ := by
      rw [h3]
      positivity
    refine hfin (u - (⟪w, u⟫ / ⟪w₀, w⟫) • w₀) (1 + (1 - Real.exp (-2 * μ * R))⁻¹) ?_ ?_
      (mem_closure_of_inner_exp hpos ?_) ?_ ?_
    · exact le_add_of_nonneg_right (inv_nonneg.2 h5.le)
    · have h7 := hexp μ (by rwa [abs_of_pos hpos] at hμ)
      have h8 := sub_pos.2 hδR
      gcongr
    · show ⟪w, _⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm w₀ w, div_mul_cancel₀ _ h6.ne',
        sub_self]
    · rw [inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
    · refine (norm_sub_le _ _).trans ?_
      rw [add_mul, one_mul, norm_smul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h6]
      refine add_le_add_right ?_ _
      calc |⟪w, u⟫| / ⟪w₀, w⟫ * ‖w₀‖ ≤ ‖w‖ * ‖u‖ / ⟪w₀, w⟫ * ‖w‖ := by
            gcongr
            exact abs_real_inner_le_norm w u
        _ = ‖w‖ ^ 2 / ⟪w₀, w⟫ * ‖u‖ := by ring
        _ = _ := by
          rw [h2, h3]
          field_simp

variable {X 𝓗 𝓕 𝓖 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓕] [InnerProductSpace ℝ 𝓕] [CompleteSpace 𝓕]
  [NormedAddCommGroup 𝓖] [InnerProductSpace ℝ 𝓖] [CompleteSpace 𝓖]
  {b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕} {b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖} {j : X →L[ℝ] 𝓗}

omit [CompleteSpace 𝓗] [CompleteSpace 𝓕] in
/-- The norm of a product. -/
theorem IsProductMap.norm_apply (h : IsProductMap b) (v : 𝓗) (f : HalfLineL2) :
    ‖b v f‖ = ‖v‖ * ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, h,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

omit [CompleteSpace 𝓗] [CompleteSpace 𝓕] in
/-- Sums of products with orthonormal vectors. -/
theorem IsProductMap.inner_sum (h : IsProductMap b) {ι : Type*} {φ : ι → 𝓗}
    (hφ : Orthonormal ℝ φ) (F : Finset ι) (f g : ι → HalfLineL2) :
    ⟪∑ k ∈ F, b (φ k) (f k), ∑ k ∈ F, b (φ k) (g k)⟫ = ∑ k ∈ F, ⟪f k, g k⟫ := by
  classical
  simp only [sum_inner, _root_.inner_sum, h _ _ _ _, orthonormal_iff_ite.1 hφ, ite_mul, one_mul,
    zero_mul]
  exact Finset.sum_congr rfl fun k hk => by rw [Finset.sum_ite_eq', if_pos hk]

/-- An operator with compact resolvent and without kernel is bounded below. -/
theorem exists_le_norm_of_injective {T : X →L[ℝ] 𝓗}
    (hT : CompactResolvent j T) (hinj : Function.Injective T) :
    ∃ δ > 0, ∀ a, δ * ‖j a‖ ≤ ‖T a‖ := by
  have hbij : Function.Bijective (T - (0 : ℝ) • j) :=
    hT.bijective_of_injective (by rwa [zero_smul, sub_zero])
  set S := CompactResolvent.resolventMap j T 0
  refine ⟨(‖S‖ + 1)⁻¹, by positivity, fun a => ?_⟩
  have h1 : S (T a) = j a := by
    simpa using CompactResolvent.resolventMap_apply_sub (j := j) hbij a
  rw [inv_mul_le_iff₀ (by positivity), ← h1]
  nlinarith [S.le_opNorm (T a), norm_nonneg (T a)]

/-- **Lower bound far out on an end**, the same for all operators on the slices with the same lower
bound. -/
theorem exists_forall_norm_le (hb : IsProductMap b) (hb' : IsProductMap b') {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : X →L[ℝ] 𝓗, CompactResolvent j T → (∀ a, δ * ‖j a‖ ≤ ‖T a‖) →
      ∀ (u : 𝓕) (z : 𝓖), (∀ w, (∀ v f, ⟪b v f, w⟫ = 0) → ⟪u, w⟫ = 0) →
        (∀ v (f : HalfLineL2), (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), R < t → f t = 0) →
          ⟪b v f, u⟫ = 0) →
        (∀ a h, ⟪b' (j a) (halfLineToLp h), z⟫ =
          ⟪b (T a) (halfLineToLp h) - b (j a) (halfLineToLp (halfLineDeriv h)), u⟫) →
        ‖u‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_halfLine hδ hR
  refine ⟨C, hC0, fun T hT hTδ u z hu huR hz => ?_⟩
  -- a basis of eigenvectors
  have hbij : Function.Bijective (T - (0 : ℝ) • j) := hT.bijective_of_injective (by
    rw [zero_smul, sub_zero]
    refine (injective_iff_map_eq_zero _).2 fun a ha => hT.injective ?_
    have h1 := hTδ a
    rw [ha, norm_zero] at h1
    rw [map_zero, ← norm_le_zero_iff]
    nlinarith [norm_nonneg (j a)])
  set S := CompactResolvent.resolventMap j T 0
  have hST : ∀ a, S (T a) = j a := fun a => by
    simpa using CompactResolvent.resolventMap_apply_sub (j := j) hbij a
  obtain ⟨ι, φ, μ, hμ0, hφ, -⟩ := Cylinder.exists_eigenBasis_inverse
    (hT.isCompactOperator_resolventMap 0)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hT.isSelfAdjoint_resolventMap hbij))
    fun v w hvw => by
      obtain ⟨a, rfl⟩ := hbij.2 v
      obtain ⟨c, rfl⟩ := hbij.2 w
      simp only [zero_smul, sub_zero] at hvw ⊢
      rw [hT.injective ((hST a).symm.trans (hvw.trans (hST c)))]
  choose a ha using fun k => hbij.2 (μ k • φ k)
  simp only [zero_smul, sub_zero] at ha
  have hja : ∀ k, j (a k) = φ k := fun k => by
    rw [← hST, ha, map_smul, hφ, smul_smul, mul_inv_cancel₀ (hμ0 k), one_smul]
  have hone : ∀ k, ‖φ k‖ = 1 := φ.orthonormal.1
  have hμ : ∀ k, δ ≤ |μ k| := fun k => by
    have h1 := hTδ (a k)
    rwa [hja, ha, norm_smul, hone, mul_one, mul_one, Real.norm_eq_abs] at h1
  -- the coefficients
  set U : ι → HalfLineL2 := fun k => adjoint (hb.isometry (hone k)).toContinuousLinearMap u
  set Z : ι → HalfLineL2 := fun k => adjoint (hb'.isometry (hone k)).toContinuousLinearMap z
  have hU : ∀ k f, ⟪f, U k⟫ = ⟪b (φ k) f, u⟫ := fun k f =>
    ContinuousLinearMap.adjoint_inner_right (hb.isometry (hone k)).toContinuousLinearMap _ _
  have hZ : ∀ k f, ⟪f, Z k⟫ = ⟪b' (φ k) f, z⟫ := fun k f =>
    ContinuousLinearMap.adjoint_inner_right (hb'.isometry (hone k)).toContinuousLinearMap _ _
  have hle : ∀ k, ‖U k‖ ≤ C * ‖Z k‖ := fun k => by
    refine hC (μ k) (hμ k) (U k) (Z k) ?_ fun h => ?_
    · have hm := (Lp.memLp (U k)).indicator (measurableSet_Iic (a := R))
      have h1 : ⟪hm.toLp _, U k⟫ = 0 := (hU k _).trans (huR _ _ (by
        filter_upwards [hm.coeFn_toLp] with t ht hRt
        rw [ht, indicator_of_notMem (notMem_Iic.2 hRt)]))
      have h2 : ⟪hm.toLp _, hm.toLp _⟫ = ⟪hm.toLp _, U k⟫ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp] with t ht
        rw [ht]
        by_cases h : t ∈ Iic R
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h, inner_zero_left, inner_zero_left]
      have h3 : hm.toLp _ = 0 := inner_self_eq_zero.1 (h2.trans h1)
      filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ)))]
        with t h4 h5 ht
      rw [h3, h5, indicator_of_mem (mem_Iic.2 ht)] at h4
      exact h4.symm
    · rw [hU, hZ, map_sub, map_smul, map_sub, map_smul, ← hja, hz, ha, ← hja, map_smul,
        LinearMap.smul_apply]
  -- finite sums
  have hZle : ∀ F : Finset ι, ∑ k ∈ F, ‖Z k‖ ^ 2 ≤ ‖z‖ ^ 2 := fun F => by
    have h1 := hb'.inner_sum φ.orthonormal F Z Z
    simp only [real_inner_self_eq_norm_sq] at h1
    have h2 : ⟪∑ k ∈ F, b' (φ k) (Z k), z⟫ = ∑ k ∈ F, ‖Z k‖ ^ 2 := by
      simp only [sum_inner, ← hZ, real_inner_self_eq_norm_sq]
    have h3 := real_inner_le_norm (∑ k ∈ F, b' (φ k) (Z k)) z
    rw [h2] at h3
    nlinarith [norm_nonneg (∑ k ∈ F, b' (φ k) (Z k)), norm_nonneg z]
  have hsum : ∀ (F : Finset ι) (f : ι → HalfLineL2), ⟪∑ k ∈ F, b (φ k) (f k), u⟫ ≤
      C * ‖∑ k ∈ F, b (φ k) (f k)‖ * ‖z‖ := fun F f => by
    have h1 := hb.inner_sum φ.orthonormal F f f
    simp only [real_inner_self_eq_norm_sq] at h1
    calc ⟪∑ k ∈ F, b (φ k) (f k), u⟫ = ∑ k ∈ F, ⟪f k, U k⟫ := by simp only [sum_inner, hU]
      _ ≤ ∑ k ∈ F, C * (‖f k‖ * ‖Z k‖) := Finset.sum_le_sum fun k _ => by
        refine (real_inner_le_norm _ _).trans ?_
        nlinarith [hle k, norm_nonneg (f k)]
      _ = C * ∑ k ∈ F, ‖f k‖ * ‖Z k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (√(∑ k ∈ F, ‖f k‖ ^ 2) * √(∑ k ∈ F, ‖Z k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt F _ _) hC0
      _ ≤ C * (‖∑ k ∈ F, b (φ k) (f k)‖ * ‖z‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _)) hC0
        · rw [← h1, Real.sqrt_sq (norm_nonneg _)]
        · exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hZle F⟩
      _ = _ := (mul_assoc _ _ _).symm
  -- the function is a limit of such sums
  set N : Submodule ℝ 𝓕 := ⨆ k, (b (φ k)).range
  have hN : ∀ y ∈ N, ⟪y, u⟫ ≤ C * ‖y‖ * ‖z‖ := fun y hy => by
    obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy
    choose f hf using hg
    have h1 : (g.sum fun _ y => y) = ∑ k ∈ g.support, b (φ k) (f k) :=
      Finset.sum_congr rfl fun k _ => (hf k).symm
    rw [h1]
    exact hsum _ _
  have huN : u ∈ closure (N : Set 𝓕) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    intro w hw
    rw [real_inner_comm]
    refine hu w fun v f => ?_
    have h1 : ∀ k, ⟪b (φ k) f, w⟫ = 0 := fun k =>
      hw _ (Submodule.mem_iSup_of_mem k ⟨f, rfl⟩)
    let L : 𝓗 →L[ℝ] ℝ := LinearMap.mkContinuous
      ((innerSL ℝ w).toLinearMap ∘ₗ b.flip f) (‖w‖ * ‖f‖) fun v => by
        refine (norm_inner_le_norm w (b v f)).trans_eq ?_
        rw [hb.norm_apply]
        ring
    have h2 : L.ker = ⊤ := by
      refine top_le_iff.1 (φ.dense_span.ge.trans (Submodule.topologicalClosure_minimal _ ?_
        L.isClosed_ker))
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (real_inner_comm _ _).trans (h1 k)
    exact (real_inner_comm _ _).trans (show v ∈ L.ker from h2 ▸ Submodule.mem_top)
  have h1 : ⟪u, u⟫ ≤ C * ‖u‖ * ‖z‖ := closure_minimal (t := {y : 𝓕 | ⟪y, u⟫ ≤ C * ‖y‖ * ‖z‖}) hN
    (isClosed_le (by fun_prop) (by fun_prop)) huN
  rw [real_inner_self_eq_norm_sq] at h1
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left (by linarith [sq ‖u‖]) h0

/-- **Lower bound far out on an end** if the operator on the slices has no kernel. -/
theorem exists_norm_le_of_injective {T : X →L[ℝ] 𝓗} (hT : CompactResolvent j T)
    (hinj : Function.Injective T) (hb : IsProductMap b) (hb' : IsProductMap b') {R : ℝ}
    (hR : 0 < R) :
    ∃ C : ℝ, ∀ (u : 𝓕) (z : 𝓖), (∀ w, (∀ v f, ⟪b v f, w⟫ = 0) → ⟪u, w⟫ = 0) →
      (∀ v (f : HalfLineL2), (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), R < t → f t = 0) →
        ⟪b v f, u⟫ = 0) →
      (∀ a h, ⟪b' (j a) (halfLineToLp h), z⟫ =
        ⟪b (T a) (halfLineToLp h) - b (j a) (halfLineToLp (halfLineDeriv h)), u⟫) →
      ‖u‖ ≤ C * ‖z‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_le_norm_of_injective hT hinj
  obtain ⟨C, -, hC⟩ := exists_forall_norm_le (j := j) hb hb' hR hδ
  exact ⟨C, hC T hT h⟩

end FurtherProofs.PropertyP
