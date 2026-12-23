/-
The integral of a one-form along a closed curve, weighted by the jumps of a function across it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ChainVanishing
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Local

/-!
# Weighted integrals along closed curves

For a function `f` that is locally constant off some curves, the boundary term of Stokes' theorem
at a closed curve `c` is the integral of the one-form along `c`, weighted by the jump of `f`.  For a
form with support in a straightening chart, in which `c` is an axis, it is an integral along this
axis.

## Main definitions

* `FurtherProofs.TautFoliation.edgeIntegral f c η`: the weighted integral.

## Main result

* `FurtherProofs.TautFoliation.edgeIntegral_eq`: its value in a straightening chart.
-/

open MeasureTheory Set Filter Topology Metric Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The integral along the closed curve `c` of the one-form `η`, weighted by the jump of `f`. -/
def edgeIntegral (f : S → ℤ) (c : Circle → S)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, (arcJump f c θ : ℝ) *
    η (c (Circle.exp θ)) fun _ => velocity c (Circle.exp θ)

variable [RiemannSurface S]

/-- The real and the complex changes of coordinates of tangent vectors agree. -/
theorem tangentCoordChange_real {x y z : S} (hx : z ∈ (chartAt ℂ x).source)
    (hy : z ∈ (chartAt ℂ y).source) (w : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) x y z w = tangentCoordChange 𝓘(ℂ) x y z w := by
  have hR := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (x := x) (y := y) (z := z)
    ⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩
  have hC := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := x) (y := y) (z := z)
    ⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hR hC
  rw [hR.unique (hC.restrictScalars ℝ)]
  rfl

/-- The area spanned by the images of a vector and its quarter turn. -/
theorem im_conj_map_mul_map (L : ℂ →L[ℝ] ℂ) (e : ℂ) :
    (conj (L e) * L (Complex.I * e)).im = L.det * ‖e‖ ^ 2 := by
  set m : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight e + Complex.imCLM.smulRight (Complex.I * e) with hm
  have h1 : L.comp m = Complex.reCLM.smulRight (L e) +
      Complex.imCLM.smulRight (L (Complex.I * e)) := by
    ext z
    simp [hm, -Complex.real_smul]
  have h2 : m.det = ‖e‖ ^ 2 := by
    rw [hm, det_reCLM_smulRight_add, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.I_mul_im, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← det_reCLM_smulRight_add, ← h1, ← h2]
  exact LinearMap.det_comp _ _

section

variable {c : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
  {p : S} {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening ⊤ p Ψ)
  {e : ℂ} (he : ‖e‖ = 1) {θ₀ r : ℝ}
  (hpar : ∀ u : ℝ, |u| < 1 → Ψ.symm (u * e) = c (Circle.exp (θ₀ + r * u)))

include he in
/-- The points of an axis near the centre lie in the disc. -/
theorem mul_mem_ball {u : ℝ} (hu : |u| < 1) : (u : ℂ) * e ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, he, mul_one, Complex.norm_real]

include hc hΨ he hpar

/-- The derivative of a straightening chart along an axis is the velocity of the curve. -/
theorem fderiv_axis {u : ℝ} (hu : |u| < 1) :
    fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (u * e) e =
      r * coordVelocity c p (Circle.exp (θ₀ + r * u)) := by
  have hb := mul_mem_ball he hu
  have hs : c (Circle.exp (θ₀ + r * u)) ∈ (chartAt ℂ p).source := by
    rw [← hpar u hu]
    exact hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hb))
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * e) e u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const e
  have h2 := ((hΨ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt u h1
  have h3 : HasDerivAt (fun u : ℝ => θ₀ + r * u) r u := by
    simpa using ((hasDerivAt_id u).const_mul r).const_add θ₀
  have h4 := (hasDerivAt_coordVelocity hc hs).scomp u h3
  have h5 : ((chartAt ℂ p ∘ Ψ.symm) ∘ fun u : ℝ => (u : ℂ) * e) =ᶠ[𝓝 u]
      (fun φ : ℝ => chartAt ℂ p (c (Circle.exp φ))) ∘ fun u : ℝ => θ₀ + r * u := by
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show u ∈ abs ⁻¹' Iio 1 from hu)] with v hv
    simp only [Function.comp_apply, hpar v hv]
  rw [h2.unique (h4.congr_of_eventuallyEq h5), Complex.real_smul]

/-- A one-form along an axis of a straightening chart is the form along the curve. -/
theorem straightForm_axis (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) {u : ℝ}
    (hu : |u| < 1) :
    straightForm p Ψ η (u * e) ![e] =
      r * η (c (Circle.exp (θ₀ + r * u))) fun _ => velocity c (Circle.exp (θ₀ + r * u)) := by
  have hb := mul_mem_ball he hu
  have hs : c (Circle.exp (θ₀ + r * u)) ∈ (chartAt ℂ p).source := by
    rw [← hpar u hu]
    exact hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hb))
  set s := Circle.exp (θ₀ + r * u) with hsdef
  have hx : (extChartAt 𝓘(ℝ, ℂ) p).symm (chartAt ℂ p (c s)) = c s := by
    simpa only [mfld_simps] using (chartAt ℂ p).left_inv hs
  have hv : tangentCoordChange 𝓘(ℝ, ℂ) p (c s) (c s)
      (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (u * e) e) = r • velocity c s := by
    rw [fderiv_axis hc hΨ he hpar hu, tangentCoordChange_real hs (mem_chart_source ℂ _),
      coordVelocity, ← smul_eq_mul, map_smul, tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _), smul_eq_mul, Complex.real_smul]
  rw [straightForm, indicator_of_mem hb, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    formInChartB, hpar u hu, hx]
  have h1 := (η (c s)).map_smul_univ (fun _ : Fin 1 => r) fun _ => velocity c s
  simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one,
    smul_eq_mul] at h1
  refine (congrArg (η (c s)) (funext fun i => ?_)).trans h1
  fin_cases i
  exact hv

/-- The jump across an axis of a straightening chart. -/
theorem arcJump_axis (hinj : Function.Injective c) (hv : ∀ s, velocity c s ≠ 0) (hr : 0 < r)
    {f : S → ℤ} {u : ℝ} (hu : |u| < 1)
    (hf : ∀ᶠ y in 𝓝 (c (Circle.exp (θ₀ + r * u))), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y)
    {L R : ℤ} (hLR : ∀ᶠ ε : ℝ in 𝓝[>] 0, f (Ψ.symm (u * e + ε * (Complex.I * e))) = L ∧
      f (Ψ.symm (u * e - ε * (Complex.I * e))) = R) :
    arcJump f c (θ₀ + r * u) = L - R := by
  have hb := mul_mem_ball he hu
  have ht : (u : ℂ) * e ∈ Ψ.target := hΨ.target_eq ▸ hb
  have hs : c (Circle.exp (θ₀ + r * u)) ∈ (chartAt ℂ p).source := by
    rw [← hpar u hu]
    exact hΨ.source_subset (Ψ.map_target ht)
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump hinj hc hv hs hf
  obtain ⟨hn1, hn2⟩ := hn.self_of_nhds
  rw [arcJump_eq hn1]
  set σ : ℝ → S := fun ε => Ψ.symm (u * e + ε * (Complex.I * e)) with hσ
  have hl : HasDerivAt (fun ε : ℝ => (u : ℂ) * e + ε * (Complex.I * e)) (Complex.I * e) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I * e)).const_add ((u : ℂ) * e)
  have hl0 : (u : ℂ) * e + ((0 : ℝ) : ℂ) * (Complex.I * e) = u * e := by simp
  have h1 : σ 0 = c (Circle.exp (θ₀ + r * u)) := by
    rw [← hpar u hu]
    exact congrArg Ψ.symm hl0
  have h2 : ContinuousAt σ 0 :=
    ContinuousAt.comp_of_eq (Ψ.continuousAt_symm ht) hl.continuousAt hl0
  have h3 : HasDerivAt (fun ε => chartAt ℂ p (σ ε))
      (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (u * e) (Complex.I * e)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hΨ.contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt hl hl0.symm
  have h4 := im_conj_map_mul_map (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (u * e)) e
  rw [fderiv_axis hc hΨ he hpar hu, he, one_pow, mul_one, map_mul, Complex.conj_ofReal, mul_assoc,
    Complex.im_ofReal_mul] at h4
  have h5 : 0 < (conj (coordVelocity c p (Circle.exp (θ₀ + r * u))) *
      fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (u * e) (Complex.I * e)).im :=
    (mul_pos_iff_of_pos_left hr).1 (h4 ▸ hΨ.det_pos _ hb)
  obtain ⟨ε, h6, h7⟩ := (((hn2 σ h1 h2 _ h3).1 h5).and hLR).exists
  rw [← h6, ← h7.1, ← h7.2]
  simp only [hσ, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

/-- **The boundary term of a curve that is an axis of a straightening chart**, for a one-form with
compact support in the chart. -/
theorem edgeIntegral_eq (hinj : Function.Injective c) (hv : ∀ s, velocity c s ≠ 0) (hr : 0 < r)
    (hr1 : r < 1) (hrange : ∀ x ∈ Ψ.source, x ∈ range c → ∃ u : ℝ, |u| < 1 ∧ Ψ x = u * e)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (h0 : ∀ x ∉ Ψ.source, η x = 0)
    {f : S → ℤ} {L R : SignType → ℤ} (hf : ∀ u : ℝ, |u| < 1 → u ≠ 0 →
      (∀ᶠ y in 𝓝 (c (Circle.exp (θ₀ + r * u))), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, f (Ψ.symm (u * e + ε * (Complex.I * e))) = L (SignType.sign u) ∧
        f (Ψ.symm (u * e - ε * (Complex.I * e))) = R (SignType.sign u)) :
    edgeIntegral f c η = ∫ t : ℝ, ((L (SignType.sign t) : ℝ) - R (SignType.sign t)) *
      straightForm p Ψ η (t * e) ![e] := by
  set W : Circle → ℝ := fun s => η (c s) fun _ => velocity c s with hW
  set F : ℝ → ℝ := fun θ => (arcJump f c θ : ℝ) * W (Circle.exp θ) with hF
  have hper : Function.Periodic F (2 * π) := fun θ => by
    simp only [hF, arcJump_add_two_pi, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hzero : ∀ θ, |θ - θ₀| ≤ π → r ≤ |θ - θ₀| → F θ = 0 := by
    intro θ h1 h2
    have h4 : c (Circle.exp θ) ∉ Ψ.source := by
      intro hs
      obtain ⟨u, hu, hu'⟩ := hrange _ hs ⟨_, rfl⟩
      have h3 : c (Circle.exp θ) = c (Circle.exp (θ₀ + r * u)) := by
        rw [← hpar u hu, ← hu', Ψ.left_inv hs]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj h3)
      have hu2 : |r * u| < r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr hu
      have h5 : θ - θ₀ = r * u + m * (2 * π) := by linarith
      have hπ := Real.two_le_pi
      have hm0 : m = 0 := by
        obtain ⟨h6, h7⟩ := abs_le.1 h1
        obtain ⟨h8, h9⟩ := abs_lt.1 hu2
        have h10 : (m : ℝ) < 1 := by nlinarith
        have h11 : (-1 : ℝ) < m := by nlinarith
        have h10' : m < 1 := by exact_mod_cast h10
        have h11' : -1 < m := by exact_mod_cast h11
        omega
      rw [h5, hm0, Int.cast_zero, zero_mul, add_zero] at h2
      exact absurd h2 (not_le.2 hu2)
    have h5 : W (Circle.exp θ) = 0 := by
      rw [hW]
      simp only [h0 _ h4]
      rfl
    rw [hF]
    simp only [h5, mul_zero]
  have hR : ∀ t : ℝ, 1 ≤ |t| → straightForm p Ψ η (t * e) = 0 := fun t ht =>
    indicator_of_notMem (by
      rw [mem_ball_zero_iff, norm_mul, he, mul_one, Complex.norm_real, not_lt]
      exact ht) _
  have h1 : edgeIntegral f c η = ∫ θ in Ioc (θ₀ - r) (θ₀ + r), F θ := by
    have h2 : edgeIntegral f c η = ∫ θ in (θ₀ - π)..(θ₀ + π), F θ := by
      have := hper.intervalIntegral_add_eq 0 (θ₀ - π)
      rw [zero_add, show θ₀ - π + 2 * π = θ₀ + π by ring] at this
      exact this
    rw [h2, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hπ := Real.two_le_pi
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc (by linarith) (by linarith)) fun θ hθ => hzero θ ?_ ?_
    · exact abs_le.2 ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
    · by_contra h
      obtain ⟨h3, h4⟩ := abs_lt.1 (not_le.1 h)
      exact hθ.2 ⟨by linarith, by linarith⟩
  have h2 : ∫ θ in Ioc (θ₀ - r) (θ₀ + r), F θ = ∫ u in Ioc (-1 : ℝ) 1, r * F (θ₀ + r * u) := by
    rw [← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_mul F hr.ne', smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
    congr 1 <;> ring
  have h3 : ∫ t : ℝ, ((L (SignType.sign t) : ℝ) - R (SignType.sign t)) *
      straightForm p Ψ η (t * e) ![e] = ∫ t in Ioc (-1 : ℝ) 1,
      ((L (SignType.sign t) : ℝ) - R (SignType.sign t)) * straightForm p Ψ η (t * e) ![e] := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [hR t (not_lt.1 fun h => ht ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩)]
    exact mul_zero _
  rw [h1, h2, h3]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with t ht0 ht1 ht
  have hlt : |t| < 1 := abs_lt.2 ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  obtain ⟨h4, h5⟩ := hf t hlt ht0
  rw [straightForm_axis hc hΨ he hpar η hlt, hF]
  simp only [arcJump_axis hc hΨ he hpar hinj hv hr hlt h4 h5, hW]
  push_cast
  ring

end

end FurtherProofs.TautFoliation
