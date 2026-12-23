import Canon.Lemmas.Geometry.Manifold.SphericalPeriods
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.Integral.SmoothFundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SeibergWitten.SpinorConjugation

/-!
# Twice the degree is an integer

For maps `θ : M → S¹` and `n : M → S²` of a closed oriented three-manifold the map
`Ψ = (re θ, im θ • n) : M → S³` pulls the volume form back to `2π (im θ)² η ∧ n^* area`, where
`η = θ^* dt / 2π`.  Now `(im θ)² = 1/2 - re θ² / 2` and `(re θ²) η = d (im θ² / 4π)` is exact, so
the integral of the pull-back is `4π²` times the degree of `(θ, n)`.  It is a multiple of the
volume `2π²` of `S³`, as the manifold has a smooth fundamental cycle and the periods of the
volume form are such multiples.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.exists_int_two_mul_degree`: twice the
  degree is an integer. -/

open scoped Manifold ContDiff Topology Real Matrix

open Set Manifold FurtherProofs.DInvariant.Manifold Module MeasureTheory RadialCone

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible

open _root_.SeibergWitten FurtherProofs.DInvariant.SeibergWitten

/-- The determinant of a point `(c, s n)` and of the three velocities of a motion in which the
angle moves at rate `2π a` and `n` with velocity `d`. -/
theorem det_suspension (c s : ℝ) (n a : Fin 3 → ℝ) (d : Fin 3 → Fin 3 → ℝ) :
    (Matrix.of (Matrix.vecCons (Matrix.vecCons c (s • n)) fun k : Fin 3 =>
      Matrix.vecCons (-(2 * π * a k) * s) ((2 * π * a k * c) • n + s • d k))).det =
      2 * π * s ^ 2 * (c ^ 2 + s ^ 2) * (∑ k : Fin 3, a k * (n ⬝ᵥ (d (k + 1) ⨯₃ d (k + 2)))) +
        c * s ^ 3 * (Matrix.of d).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [Matrix.det_fin_three, crossProduct, dotProduct, Fin.sum_univ_three, Fin.succAbove]
  ring

/-- Three vectors orthogonal to a unit vector are linearly dependent. -/
theorem det_eq_zero_of_dotProduct_eq_zero {n : Fin 3 → ℝ} (hn : n ≠ 0) {d : Fin 3 → Fin 3 → ℝ}
    (h : ∀ k, n ⬝ᵥ d k = 0) : (Matrix.of d).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨n, hn, funext fun k => by
    simpa [Matrix.mulVec, dotProduct_comm] using h k⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a map to the unit circle along a field is `2π i` times the angular form
times the map. -/
theorem frameDeriv_eq_angularForm_mul {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) (k : Fin 3) (x : M) :
    frameDeriv e k θ x = θ x *
      (((2 * π * angularForm (𝓡 3) θ x (fun _ => e k x) : ℝ) : ℂ) * Complex.I) := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ x := (hθ x).mdifferentiableAt (by simp)
  have hdc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => starRingEnd ℂ (θ y)) x :=
    ((Complex.conjCLE.contDiff.comp_contMDiff hθ) x).mdifferentiableAt (by simp)
  have h1 : (fun y => starRingEnd ℂ (θ y) * θ y) = fun _ => (1 : ℂ) := funext fun y => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hθ1]
    simp
  have h2 := frameDeriv_fun_mul e k hdc hd
  have hconj : frameDeriv e k (fun y => starRingEnd ℂ (θ y)) x =
      starRingEnd ℂ (frameDeriv e k θ x) :=
    frameDeriv_clm_apply e k (Complex.conjCLE : ℂ →L[ℝ] ℂ) hd
  rw [h1, frameDeriv_fun_const, hconj] at h2
  set w := starRingEnd ℂ (θ x) * frameDeriv e k θ x with hw
  have hre : w.re = 0 := by
    have hww : starRingEnd ℂ (frameDeriv e k θ x) * θ x = starRingEnd ℂ w := by
      rw [hw, map_mul, Complex.conj_conj, mul_comm]
    rw [hww] at h2
    have := congrArg Complex.re h2
    simp at this
    linarith
  have hA : 2 * π * angularForm (𝓡 3) θ x (fun _ => e k x) = w.im := by
    rw [angularForm_apply_frame, ← hw]
    field_simp
  rw [hA, show ((w.im : ℝ) : ℂ) * Complex.I = w from Complex.ext (by simp [hre]) (by simp),
    hw, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ1]
  simp

/-- Twice the degree of `(θ, u / |u|) : M → S¹ × S²` is an integer. -/
theorem exists_int_two_mul_degree (o : Manifold.Orientation (𝓡 3) M)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ m : ℤ, (m : ℝ) = 2 * IsTuraevClass.degree o he θ u := by
  borelize M
  set n := direction he u with hn'
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hn1 : ∀ x, ∑ j, n x j ^ 2 = 1 := fun x => sum_sq_direction he u (hu0 x)
  have hnn : ∀ x, n x ⬝ᵥ n x = 1 := fun x => by
    simpa [dotProduct, sq] using hn1 x
  let Ψ : M → Fin 4 → ℝ := fun x => Matrix.vecCons (θ x).re ((θ x).im • n x)
  have hrew : ∀ i : Fin 3, (fun x => Ψ x i.succ) = fun x => (θ x).im * n x i := fun i => rfl
  have hreD : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (θ x).re :=
    Complex.reCLM.contDiff.comp_contMDiff hθ
  have himD : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (θ x).im :=
    Complex.imCLM.contDiff.comp_contMDiff hθ
  have hni : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => n x i := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp_contMDiff hn
  have hΨ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) ∞ Ψ := by
    refine contMDiff_pi_space.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hreD
    · rw [hrew]
      exact himD.mul (hni j)
  have hS : ∀ x, ∑ i, Ψ x i ^ 2 = 1 := by
    intro x
    have h := Complex.normSq_eq_norm_sq (θ x)
    rw [hθ1, Complex.normSq_apply] at h
    simp only [Ψ, Fin.sum_univ_succ (n := 3), Matrix.cons_val_zero, Matrix.cons_val_succ,
      Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hn1]
    linarith
  let Ω := pullback (𝓡 3) 𝓘(ℝ, (Fin 4 → ℝ)) Ψ (coordForm sphereForm)
  have hsph : ContDiff ℝ ∞ sphereForm := detForm.curryLeft.contDiff
  have hΩs : IsSmoothForm (𝓡 3) Ω :=
    ((isSmoothForm_modelSpace_iff 𝓘(ℝ, Fin 4 → ℝ) (coordForm sphereForm)).2
      hsph.contDiffOn).pullback hΨ
  set a : Fin 3 → M → ℝ := fun k x => angularForm (𝓡 3) θ x (fun _ => e k x) with ha
  set A : Fin 3 → M → ℝ := fun k => areaComponent e n (k + 1) (k + 2) with hA
  have hΩv : ∀ x, Ω x ![e 0 x, e 1 x, e 2 x] =
      2 * π * (θ x).im ^ 2 * ∑ k, a k x * A k x := by
    intro x
    have hDθ : ∀ k, frameDeriv e k θ x = θ x * (((2 * π * a k x : ℝ) : ℂ) * Complex.I) :=
      fun k => frameDeriv_eq_angularForm_mul hθ hθ1 k x
    have hd : ∀ k, mfderiv (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) Ψ x (e k x) =
        (Matrix.vecCons (-(2 * π * a k x) * (θ x).im)
          ((2 * π * a k x * (θ x).re) • n x + (θ x).im • frameDeriv e k n x) : Fin 4 → ℝ) := by
      intro k
      funext i
      have hproj : ∀ i : Fin 4, (mfderiv (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) Ψ x (e k x) : Fin 4 → ℝ) i =
          frameDeriv e k (fun y => Ψ y i) x := fun i =>
        (frameDeriv_clm_apply e k (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)
          ((hΨ x).mdifferentiableAt (by simp))).symm
      rw [hproj]
      refine Fin.cases ?_ (fun j => ?_) i
      · have := frameDeriv_clm_apply e k Complex.reCLM ((hθ x).mdifferentiableAt (by simp))
        refine this.trans ?_
        simp [hDθ, mul_comm]
      · rw [hrew]
        have him := frameDeriv_clm_apply e k Complex.imCLM ((hθ x).mdifferentiableAt (by simp))
        have hnd := frameDeriv_clm_apply e k
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
          ((hn x).mdifferentiableAt (by simp))
        rw [frameDeriv_fun_mul e k ((himD x).mdifferentiableAt (by simp))
          ((hni j x).mdifferentiableAt (by simp))]
        simp only [Complex.imCLM_apply, ContinuousLinearMap.proj_apply] at him hnd
        rw [him, hnd, hDθ]
        simp
        ring
    rw [pullback_apply]
    show detForm (Matrix.vecCons (Ψ x) fun k =>
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) Ψ x (![e 0 x, e 1 x, e 2 x] k)) = _
    have hv : ∀ k : Fin 3, ![e 0 x, e 1 x, e 2 x] k = e k x := by
      intro k
      fin_cases k <;> rfl
    simp only [hv, hd]
    rw [detForm_apply, Basis.det_apply]
    have hmat : ∀ v : Fin 4 → Fin 4 → ℝ,
        (Pi.basisFun ℝ (Fin 4)).toMatrix v = (Matrix.of v).transpose := fun v => by
      ext i j
      simp [Basis.toMatrix]
    rw [hmat, Matrix.det_transpose]
    refine (det_suspension (θ x).re (θ x).im (n x) (fun k => a k x)
      fun k => frameDeriv e k n x).trans ?_
    rw [det_eq_zero_of_dotProduct_eq_zero (fun h => by
        have := hnn x
        rw [hn', h] at this
        simp at this)
      fun k => direction_dotProduct_frameDeriv_of_unit hn hnn k x]
    have h := Complex.normSq_eq_norm_sq (θ x)
    rw [hθ1, Complex.normSq_apply] at h
    rw [show (θ x).re ^ 2 + (θ x).im ^ 2 = 1 by nlinarith]
    simp [hA, areaComponent]
  obtain ⟨z, hz, hzint⟩ := exists_smoothCycle_integral_eq o
  obtain ⟨m, hm⟩ := exists_chainIntegral_sphereForm_eq hΨ hS z hz
  refine ⟨m, ?_⟩
  have hI : ∫ x, 2 * π * (θ x).im ^ 2 * ∑ k, a k x * A k x ∂frameVolume e = 2 * π ^ 2 * m := by
    rw [← hm, ← hzint Ω hΩs, integral_eq_integral_frameVolume_three (𝓡 3) o he ho
      hΩs.continuousInCharts]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hΩv x).symm)
  -- the exact part
  let g : M → ℝ := fun x => (θ x ^ 2).im / (4 * π)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g :=
    (((Complex.imCLM.contDiff.comp ((contDiff_id (𝕜 := ℝ) (E := ℂ)).pow 2)).div_const
      (4 * π)).comp_contMDiff hθ)
  have hexp : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * π * g x * Complex.I) :=
    ((((contDiff_const (c := (2 * π : ℂ))).mul Complex.ofRealCLM.contDiff).mul
      (contDiff_const (c := Complex.I))).cexp).comp_contMDiff hg
  have hdg : ∀ k x, frameDeriv e k g x = a k x * (θ x ^ 2).re := by
    intro k x
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ x := (hθ x).mdifferentiableAt (by simp)
    have hsq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => θ y * θ y) x :=
      (((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ)) x).mdifferentiableAt
        (by simp)
    have hge : g = fun y => ((4 * π)⁻¹ • Complex.imCLM) (θ y * θ y) := funext fun y => by
      simp [g, sq, div_eq_inv_mul]
    rw [hge, frameDeriv_clm_apply e k ((4 * π)⁻¹ • Complex.imCLM) hsq,
      frameDeriv_fun_mul e k hd hd, frameDeriv_eq_angularForm_mul hθ hθ1 k x]
    simp [sq, ha]
    field_simp
    ring
  have hz0 : ∫ x, ∑ k, frameDeriv e k g x * A k x ∂frameVolume e = 0 := by
    have h0 := degree_exp_eq_zero o he ho hg hexp hu hu0
    unfold IsTuraevClass.degree at h0
    rw [integral_wedgeOne_angularForm_halfChernForm o he ho hexp he u hu hu0] at h0
    have h4 : (4 * π)⁻¹ ≠ 0 := by positivity
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      ((mul_eq_zero.1 h0).resolve_left h4)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [angularForm_exp_apply _ ((hg x).mdifferentiableAt (by simp))]
    rfl
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f (frameVolume e) := fun {f} hf => by
    have := isLocallyFiniteMeasure_frameVolume he
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAc : ∀ k, Continuous (A k) := fun k =>
    (contMDiff_areaComponent he hn _ _).continuous
  have hac : ∀ k, Continuous (a k) := fun k => (contMDiff_angularForm_frame he hθ k).continuous
  have hc1 : Continuous fun x => ∑ k, a k x * A k x :=
    continuous_finsetSum _ fun k _ => (hac k).mul (hAc k)
  have hc2 : Continuous fun x => ∑ k, frameDeriv e k g x * A k x := by
    simp only [hdg]
    exact continuous_finsetSum _ fun k _ =>
      ((hac k).mul (Complex.continuous_re.comp (hθ.continuous.pow 2))).mul (hAc k)
  have hsplit : ∀ x, 2 * π * (θ x).im ^ 2 * ∑ k, a k x * A k x =
      π * (∑ k, a k x * A k x) - π * ∑ k, frameDeriv e k g x * A k x := by
    intro x
    have h := Complex.normSq_eq_norm_sq (θ x)
    rw [hθ1, Complex.normSq_apply] at h
    simp only [hdg, sq, Complex.mul_re, mul_right_comm _ _ (A _ x), ← Finset.sum_mul]
    linear_combination (π * ∑ k, a k x * A k x) * h
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    MeasureTheory.integral_sub ((hint hc1).const_mul π) ((hint hc2).const_mul π),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hz0, mul_zero,
    sub_zero] at hI
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu hu0]
  change (m : ℝ) = 2 * ((4 * π)⁻¹ * ∫ x, ∑ k, a k x * A k x ∂frameVolume e)
  set J := ∫ x, ∑ k, a k x * A k x ∂frameVolume e
  have hJ : J = 2 * π * m := mul_left_cancel₀ Real.pi_ne_zero (by rw [hI]; ring)
  rw [hJ]
  field_simp
  ring

end FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible
