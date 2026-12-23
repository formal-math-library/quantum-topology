/-
Holomorphic homeomorphisms between open sets of complex coordinate spaces are biholomorphic.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.SymmetricProduct.Discriminant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The inverse of a holomorphic homeomorphism

Let `f` be a holomorphic homeomorphism between open sets of `ℂ^n`, with inverse `g` and Jacobian
determinant `h`.  Where `h ∘ g` does not vanish, `g` is holomorphic, and the product of `h ∘ g` and
its derivative is given by the adjugate matrix, so it stays bounded.  Hence the derivative of
`(h ∘ g) ^ 3` tends to zero at the zeros of `h ∘ g`, and `(h ∘ g) ^ 3` is holomorphic.  It vanishes
on no open set, as the image of the critical points has measure zero.  By Riemann's extension
theorem `g` is holomorphic.

## Main results

* `FurtherNotions.hasFDerivAt_zero_of_eventually`: a zero at which the derivative tends to zero.
* `FurtherNotions.differentiableOn_of_forall_ne_zero`: Riemann's extension theorem for continuous maps.
* `FurtherNotions.differentiableOn_symm`: the inverse of a holomorphic homeomorphism is holomorphic.
-/

open Set Filter Topology Metric

universe u

namespace FurtherNotions

/-- A continuous map is differentiable with derivative zero at a zero where its derivative at the
points that are no zeros tends to zero. -/
theorem hasFDerivAt_zero_of_eventually {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E → F} {u' : E → E →L[ℂ] F} {W : Set E} {p : E}
    (hW : IsOpen W) (hp : p ∈ W) (hu : ContinuousOn u W) (hup : u p = 0)
    (hd : ∀ x ∈ W, u x ≠ 0 → HasFDerivAt u (u' x) x)
    (h' : ∀ ε > 0, ∀ᶠ x in 𝓝 p, u x ≠ 0 → ‖u' x‖ ≤ ε) : HasFDerivAt u (0 : E →L[ℂ] F) p := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h' ε hε).and (hW.mem_nhds hp))
  filter_upwards [ball_mem_nhds p hδ] with x hx
  rw [hup, sub_zero, zero_apply, sub_zero]
  set γ : ℝ → E := fun t => x + t • (p - x)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = p := by simp [γ]
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p δ := fun t ht => by
    rw [mem_ball_iff_norm] at hx ⊢
    have h1 : γ t - p = (1 - t) • (x - p) := by simp only [γ]; module
    rw [h1, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt hx
  have hc : ContinuousOn (u ∘ γ) (Icc 0 1) :=
    hu.comp (by fun_prop) fun t ht => (hball _ (hγ t ht)).2
  set T := Icc (0 : ℝ) 1 ∩ (u ∘ γ) ⁻¹' {0} with hTdef
  have hT : IsClosed T := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simp [hγ1, hup]⟩
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hs : sInf T ∈ T := hT.csInf_mem ⟨1, h1T⟩ hbdd
  set s := sInf T
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.1.2
  have hne : ∀ t ∈ Ico 0 s, u (γ t) ≠ 0 := fun t ht h0 =>
    (csInf_le hbdd ⟨hsub (Ico_subset_Icc_self ht), h0⟩).not_gt ht.2
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := u ∘ γ)
    (f' := fun t => u' (γ t) (p - x)) (C := ε * ‖x - p‖) (hc.mono hsub) (fun t ht => by
      have hmem := hball _ (hγ t (hsub (Ico_subset_Icc_self ht)))
      have hγ' : HasDerivAt γ (p - x) t := by
        simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const (p - x)).const_add x
      exact (((hd _ hmem.2 (hne t ht)).restrictScalars ℝ).comp_hasDerivAt t hγ').hasDerivWithinAt)
    (fun t ht => by
      have hmem := hball _ (hγ t (hsub (Ico_subset_Icc_self ht)))
      rw [norm_sub_rev x p]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hmem.1 (hne t ht)) (norm_nonneg _))) s ⟨hs.1.1, le_rfl⟩
  have h0 : u (γ s) = 0 := hs.2
  simp only [Function.comp_apply, h0, hγ0, zero_sub, norm_neg, sub_zero] at key
  exact key.trans (mul_le_of_le_one_right (by positivity) hs.1.2)


/-- **Riemann's extension theorem** for continuous maps: a continuous map which is holomorphic off
the zeros of a holomorphic function that vanishes on no open set is holomorphic. -/
theorem differentiableOn_of_forall_ne_zero {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {u : E → ℂ} {U : Set E} (hU : IsOpen U) (hu : DifferentiableOn ℂ u U)
    (hne : ∀ x ∈ U, ∃ᶠ y in 𝓝 x, u y ≠ 0) (hf : ContinuousOn f U)
    (hd : ∀ x ∈ U, u x ≠ 0 → DifferentiableAt ℂ f x) : DifferentiableOn ℂ f U := by
  intro p hp
  refine DifferentiableAt.differentiableWithinAt ?_
  have := FiniteDimensional.proper ℂ E
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨q, hq, hqr⟩ := ((hne p hp).and_eventually (ball_mem_nhds p (half_pos hr))).exists
  set v := q - p
  by_cases hv : v = 0
  · exact hd p hp (by rwa [sub_eq_zero.1 hv] at hq)
  have hv' : ‖v‖ < r / 2 := by simpa [v, dist_eq_norm] using hqr
  have hqU : p + v ∈ U := hrU (by simpa [v] using hqr.trans (half_lt_self hr))
  have hnear : ∀ᶠ x in 𝓝 p, u (x + v) ≠ 0 := by
    have h1 : ContinuousAt (fun x => u (x + v)) p :=
      ContinuousAt.comp (g := u) ((hu.continuousOn).continuousAt (hU.mem_nhds hqU)) (by fun_prop)
    exact h1.eventually_ne (by simpa [v] using hq)
  obtain ⟨δ, hδ, hδr, hδu⟩ : ∃ δ > 0, δ < r / 2 ∧ ∀ x ∈ closedBall p δ, u (x + v) ≠ 0 := by
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.eventually_iff.1 hnear
    refine ⟨min ε (r / 4), by positivity, (min_le_right _ _).trans_lt (by linarith), fun x hx => ?_⟩
    exact h (closedBall_subset_closedBall (min_le_left _ _) hx)
  have hsub : closedBall p δ ⊆ U :=
    (closedBall_subset_ball (hδr.trans (half_lt_self hr))).trans hrU
  set Z := closedBall p δ ∩ u ⁻¹' {0}
  have hZ : IsClosed Z := (hu.continuousOn.mono hsub).preimage_isClosed_of_isClosed
    isClosed_closedBall isClosed_singleton
  refine (differentiableOn_of_continuousOn_diff_of_finite_lines (v := v) (Z := Z) isOpen_ball hZ
    (fun x => ?_) (hf.mono (ball_subset_closedBall.trans hsub)) fun x hx => ?_).differentiableAt
    (ball_mem_nhds p hδ)
  · by_contra hinf
    obtain ⟨t₀, ht₀⟩ := Set.Infinite.nonempty hinf
    set K := (fun t : ℂ => x + t • v) ⁻¹' closedBall p δ
    have hK : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedBall.preimage (by fun_prop)) ?_
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨(δ + ‖x - p‖) / ‖v‖, fun t ht => ?_⟩
      rw [mem_closedBall_zero_iff, le_div_iff₀ (norm_pos_iff.2 hv), ← norm_smul]
      have h1 := mem_closedBall_iff_norm.1 ht
      calc ‖t • v‖ = ‖(x + t • v - p) - (x - p)‖ := by congr 1; abel
        _ ≤ δ + ‖x - p‖ := (norm_sub_le _ _).trans (by gcongr)
    obtain ⟨a, ha, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun t ht => ht.1
    set S := (fun t : ℂ => x + t • v) ⁻¹' ball p r
    have hSo : IsOpen S := isOpen_ball.preimage (by fun_prop)
    have hSc : Convex ℝ S := fun s hs t ht a b ha hb hab => by
      have h1 := convex_ball p r hs ht ha hb hab
      have h2 : a • (x + s • v) + b • (x + t • v) = x + (a • s + b • t) • v := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_smul, smul_assoc,
          smul_assoc]
      rwa [h2] at h1
    have hline : DifferentiableOn ℂ (fun t : ℂ => x + t • v) S := by fun_prop
    have hg : AnalyticOnNhd ℂ (fun t : ℂ => u (x + t • v)) S :=
      (hu.comp hline fun t ht => hrU ht).analyticOnNhd hSo
    have haS : a ∈ S := closedBall_subset_ball (hδr.trans (half_lt_self hr)) ha
    have h0 := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected haS
      ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun t ht => ht.2)
    have h1S : t₀ + 1 ∈ S := by
      refine mem_ball_iff_norm.2 ?_
      have h2 := (mem_closedBall_iff_norm.1 ht₀.1).trans hδr.le
      calc ‖x + (t₀ + 1) • v - p‖ = ‖(x + t₀ • v - p) + v‖ := by congr 1; module
        _ < r / 2 + r / 2 := (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h2 hv')
        _ = r := add_halves r
    refine hδu _ ht₀.1 ?_
    have h3 := h0 h1S
    simp only [Pi.zero_apply] at h3
    rw [← h3]
    congr 1
    module
  · have hxU := hsub (ball_subset_closedBall hx.1)
    exact (hd x hxU fun h => hx.2 ⟨ball_subset_closedBall hx.1, h⟩).differentiableWithinAt


/-- **Osgood's theorem.**  The inverse of a holomorphic homeomorphism between open sets of `ℂ^n` is
holomorphic. -/
theorem differentiableOn_symm {n : ℕ} (f : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ))
    (hf : DifferentiableOn ℂ f f.source) : DifferentiableOn ℂ f.symm f.target := by
  set M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun x => LinearMap.toMatrix' (fderiv ℂ f x : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) with hMdef
  have hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) f.source := fun i j => by
    have h1 := StableMappingClass.Moduli.differentiableOn_fderiv_apply f.open_source hf
      (Pi.single j 1)
    have h2 := differentiableOn_pi.1 h1 i
    refine h2.congr fun x _ => ?_
    simp [hMdef, LinearMap.toMatrix'_apply]
  set h : (Fin n → ℂ) → ℂ := fun x => (M x).det with hhdef
  have hh : DifferentiableOn ℂ h f.source := by
    simp only [hhdef, Matrix.det_apply]
    refine DifferentiableOn.fun_sum fun σ _ => DifferentiableOn.const_smul (fun x hx => ?_) _
    exact (HasFDerivWithinAt.finsetProd fun i _ =>
      (hM (σ i) i x hx).hasFDerivWithinAt).differentiableWithinAt
  have hfd : ∀ x ∈ f.source, HasFDerivAt f (fderiv ℂ f x) x := fun x hx =>
    ((hf x hx).differentiableAt (f.open_source.mem_nhds hx)).hasFDerivAt
  have hhd : ∀ x ∈ f.source, HasFDerivAt h (fderiv ℂ h x) x := fun x hx =>
    ((hh x hx).differentiableAt (f.open_source.mem_nhds hx)).hasFDerivAt
  -- the derivative of the inverse, times the determinant, is the adjugate
  set A : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    fun x => LinearMap.toContinuousLinearMap (Matrix.toLin' (M x).adjugate) with hAdef
  have hinv : ∀ w ∈ f.target, h (f.symm w) ≠ 0 →
      HasFDerivAt f.symm ((h (f.symm w))⁻¹ • A (f.symm w)) w := fun w hw hne => by
    set x := f.symm w
    have hdet : (fderiv ℂ f x).det ≠ 0 := by
      rwa [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    set L := (fderiv ℂ f x).toContinuousLinearEquivOfDetNeZero hdet
    have hL := f.hasFDerivAt_symm (f' := L) hw (by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hfd x (f.map_target hw))
    have hAL : (h x)⁻¹ • A x = (L.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
      refine ContinuousLinearMap.ext fun v => L.injective ?_
      have h1 : ∀ y, L y = (M x).mulVec y := fun y => by
        rw [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply, hMdef]
        exact (congrArg (fun T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => T y)
          (Matrix.toLin'_toMatrix' (fderiv ℂ f x : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))).symm
      have h2 : A x v = (M x).adjugate.mulVec v := rfl
      simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, smul_apply]
      rw [map_smul, h1, h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hAL]
    exact hL
  have hA : ContinuousOn A f.source := by
    have h1 : ContinuousOn (fun x => (M x).adjugate) f.source :=
      continuous_id.matrix_adjugate.comp_continuousOn
        (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hM i j).continuousOn)
    exact (LinearMap.continuous_of_finiteDimensional
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
        (Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).toLinearMap)).comp_continuousOn h1
  -- the cube of the determinant at the inverse is holomorphic
  have hmaps : MapsTo f.symm f.target f.source := fun w hw => f.map_target hw
  have hG : ContinuousOn f.symm f.target := f.continuousOn_symm
  have hk : ContinuousOn (fun w => h (f.symm w)) f.target := hh.continuousOn.comp hG hmaps
  set u' : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] ℂ :=
    fun w => (3 * h (f.symm w)) • (fderiv ℂ h (f.symm w)).comp (A (f.symm w))
  have hu' : ContinuousOn u' f.target := by
    refine (continuousOn_const.mul hk).smul (ContinuousOn.clm_comp ?_ (hA.comp hG hmaps))
    exact (StableMappingClass.Moduli.differentiableOn_fderiv f.open_source hh).continuousOn.comp
      hG hmaps
  have hud : ∀ w ∈ f.target, h (f.symm w) ^ 3 ≠ 0 →
      HasFDerivAt (fun w => h (f.symm w) ^ 3) (u' w) w := fun w hw hne => by
    have hne' : h (f.symm w) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have h1 := ((hhd _ (f.map_target hw)).comp w (hinv w hw hne')).pow 3
    refine h1.congr_fderiv ?_
    ext v
    simp [u']
    field_simp
  have hu : DifferentiableOn ℂ (fun w => h (f.symm w) ^ 3) f.target := fun w hw => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : h (f.symm w) ^ 3 = 0
    · refine (hasFDerivAt_zero_of_eventually f.open_target hw (hk.pow 3) h0 hud
        fun ε hε => ?_).differentiableAt
      have h1 : ContinuousAt u' w := hu'.continuousAt (f.open_target.mem_nhds hw)
      have h2 : u' w = 0 := by
        ext v
        simp [u', (pow_eq_zero_iff three_ne_zero).1 h0]
      have h3 := h1.norm.eventually_lt (continuousAt_const (y := ε)) (by simpa [h2] using hε)
      exact h3.mono fun x hx _ => hx.le
    · exact (hud w hw h0).differentiableAt
  refine differentiableOn_of_forall_ne_zero f.open_target hu (fun w hw => ?_) hG fun w hw hne => ?_
  · -- otherwise the image of an open set of critical points would be open
    refine fun hzero => ?_
    obtain ⟨O, hO, hOo, hwO⟩ := _root_.eventually_nhds_iff.1
      (hzero.and (f.open_target.mem_nhds hw))
    have himage : f '' (f.symm '' O) = O := by
      rw [image_image]
      exact (image_congr fun y hy => f.right_inv (hO y hy).2).trans (image_id' O)
    have hmeas := MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℂ)) (f := f) (s := f.symm '' O)
      (f' := fun x => (fderiv ℂ f x).restrictScalars ℝ) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        exact ((hfd _ (f.map_target (hO y hy).2)).restrictScalars ℝ).hasFDerivWithinAt)
      fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        have h1 : h (f.symm y) = 0 := by simpa using (hO y hy).1
        have h2 : LinearMap.det (fderiv ℂ f (f.symm y) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = 0 := by
          rwa [← LinearMap.det_toMatrix']
        have h3 := LinearMap.det_restrictScalars (R := ℝ)
          (f := (fderiv ℂ f (f.symm y) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
        rw [h2, Algebra.norm_zero] at h3
        exact h3
    rw [himage] at hmeas
    exact (hOo.measure_pos _ ⟨w, hwO⟩).ne' hmeas
  · exact (hinv w hw fun h0 => hne (by rw [h0]; ring)).differentiableAt

end FurtherNotions
