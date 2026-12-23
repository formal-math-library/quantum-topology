/-
Discs in smooth loops of the plane, and embeddings given near such loops.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Schoenflies.Smooth.Orientation

/-!
# Discs in smooth loops

A smooth loop of the plane is the image of the round circle, with any given parametrisation,
under a diffeomorphism of the plane, which takes the round disc onto the closed inside of the
loop.  After a change of parameter a given proper closed part of the loop comes from the lower
half of the circle.  A map near a loop, with positive Jacobian, that takes the outer side to
outside the image loop agrees near the loop with a diffeomorphism of the plane.

## Main results

* `Standardisation.exists_disc_param`, `Standardisation.exists_disc_lower_half`.
* `Standardisation.exists_diffeomorph_near_loop`.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Real Topology ContDiff Manifold

namespace FurtherProofs.RationalSurgery.Standardisation

open Canon.PlaneCurves

/-- The Jacobian of a diffeomorphism of the plane is nowhere zero. -/
theorem det_fderiv_ne_zero (D : ℂ ≃ₘ[ℝ] ℂ) (z : ℂ) : (fderiv ℝ D z).det ≠ 0 :=
  Schoenflies.det_fderiv_ne_zero D.toHomeomorph D.contDiff.contDiffAt D.symm.contDiff.contDiffAt

/-- The Jacobian of a diffeomorphism of the plane has one sign. -/
theorem det_fderiv_pos_of_exists (D : ℂ ≃ₘ[ℝ] ℂ) {z₀ : ℂ} (h : 0 < (fderiv ℝ D z₀).det) (z : ℂ) :
    0 < (fderiv ℝ D z).det := by
  by_contra hz
  have hc : Continuous fun w => (fderiv ℝ D w).det :=
    ContinuousLinearMap.continuous_det.comp (D.contDiff.continuous_fderiv (by simp))
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ z₀)
    hc.continuousOn ⟨not_lt.1 hz, h.le⟩
  exact det_fderiv_ne_zero D w hw

/-- The round parametrisation covers the unit circle. -/
theorem range_circleMap_two_pi :
    range (fun t : ℝ => circleMap 0 1 (2 * π * t)) = sphere (0 : ℂ) 1 := by
  have h2 : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
  exact (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one])

/-- A loop with its parameter is carried from the round circle by a diffeomorphism. -/
theorem exists_disc_param {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ D : ℂ ≃ₘ[ℝ] ℂ, ∀ t, D (circleMap 0 1 (2 * π * t)) = c t := by
  obtain ⟨T, -, hT⟩ := h.exists_motion_circle
  let D : ℂ ≃ₘ[ℝ] ℂ := ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩,
    T.contMDiff_toFun_apply 1, T.contMDiff_invFun_apply 1⟩
  rcases hT with hT | hT
  · exact ⟨D, hT⟩
  · refine ⟨Complex.conjCLE.toDiffeomorph.trans D, fun t => ?_⟩
    rw [← hT t]
    show T.toFun 1 (Complex.conjCLE (circleMap 0 1 (2 * π * t))) = _
    congr 1
    apply Complex.ext <;> simp [circleMap, Complex.exp_re, Complex.exp_im]

variable {c : ℝ → ℂ} {D : ℂ ≃ₘ[ℝ] ℂ}

/-- A disc of a loop takes the circle onto the loop. -/
theorem image_sphere_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) :
    D '' sphere 0 1 = range c := by
  rw [← range_circleMap_two_pi, ← range_comp]
  exact congrArg range (funext hD)

/-- A disc of a loop takes the open disc onto its inside. -/
theorem inside_range_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) :
    Jordan.inside (range c) = D '' ball 0 1 := by
  rw [← image_sphere_of_param hD]
  exact (Jordan.inside_image D.toHomeomorph _).trans (by rw [Jordan.inside_sphere one_pos]; rfl)

/-- A disc of a loop takes what is outside the closed disc outside the loop. -/
theorem mem_outside_range_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) {z : ℂ}
    (hz : 1 < ‖z‖) : D z ∈ Jordan.outside (range c) := by
  have hn : D z ∉ range c := fun h => by
    rw [← image_sphere_of_param hD] at h
    obtain ⟨y, hy, he⟩ := h
    rw [D.injective he, mem_sphere_zero_iff_norm] at hy
    linarith
  refine (Jordan.mem_inside_or_mem_outside hn).resolve_left fun h => ?_
  rw [inside_range_of_param hD] at h
  obtain ⟨y, hy, he⟩ := h
  rw [D.injective he, mem_ball_zero_iff] at hy
  linarith

/-- **An embedding given near a loop.**  A map near a loop, injective on it and with positive
Jacobian, which takes no nearby point outside the loop inside the image loop, agrees near the
loop with a diffeomorphism of the plane of positive Jacobian, which takes inside to inside. -/
theorem exists_diffeomorph_near_loop (h : IsLoop c) {U : Set ℂ} (hU : IsOpen U)
    (hcU : range c ⊆ U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f (range c))
    (hdet : ∀ z ∈ range c, 0 < (fderiv ℝ f z).det)
    (hside : ∀ z ∈ U ∩ Jordan.outside (range c), f z ∉ Jordan.inside (f '' range c)) :
    ∃ Q : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ Q z).det) ∧ (∀ z ∈ range c, Q =ᶠ[𝓝 z] f) ∧
      Q '' Jordan.inside (range c) = Jordan.inside (f '' range c) := by
  have hd : ∀ {z}, z ∈ U → DifferentiableAt ℝ f z := fun hz =>
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hfl : IsLoop (f ∘ c) := by
    refine ⟨hf.comp_contDiff h.contDiff fun t => hcU ⟨t, rfl⟩, fun t => by simp [h.periodic _],
      fun s t he => h.inj s t (hinj ⟨s, rfl⟩ ⟨t, rfl⟩ he), fun t => ?_⟩
    rw [((hd (hcU ⟨t, rfl⟩)).hasFDerivAt.comp_hasDerivAt t
      (h.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
    intro h0
    exact h.deriv_ne t (((fderiv ℝ f (c t)).toContinuousLinearEquivOfDetNeZero
      (hdet _ ⟨t, rfl⟩).ne').injective (by simpa using h0))
  obtain ⟨D₀, hD₀⟩ := exists_disc_param h
  obtain ⟨D₁, hD₁⟩ := exists_disc_param hfl
  rw [← range_comp] at hside ⊢
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun z => D₁.symm (f (D₀ z)) := ⟨_, rfl⟩
  set V := D₀ ⁻¹' U
  have hV : IsOpen V := hU.preimage D₀.continuous
  have hgs : ContDiffOn ℝ ∞ g V := hg ▸
    D₁.symm.contDiff.comp_contDiffOn (hf.comp D₀.contDiff.contDiffOn fun z hz => hz)
  have hsV : sphere (0 : ℂ) 1 ⊆ V := fun z hz =>
    hcU (image_sphere_of_param hD₀ ▸ mem_image_of_mem D₀ hz)
  have hfix : ∀ z : ℂ, ‖z‖ = 1 → g z = z := fun z hz => by
    obtain ⟨t, rfl⟩ : z ∈ range fun t : ℝ => circleMap 0 1 (2 * π * t) := by
      rw [range_circleMap_two_pi]
      exact mem_sphere_zero_iff_norm.2 hz
    simp only [hg]
    rw [hD₀, ← Function.comp_apply (f := f), ← hD₁, D₁.symm_apply_apply]
  have hgd : ∀ z, ‖z‖ = 1 → DifferentiableAt ℝ g z := fun z hz =>
    (hgs.contDiffAt (hV.mem_nhds (hsV (mem_sphere_zero_iff_norm.2 hz)))).differentiableAt (by simp)
  have hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ g z).det := fun z hz => by
    have hzV := hsV (mem_sphere_zero_iff_norm.2 hz)
    have hz0 : D₀ z ∈ range c :=
      image_sphere_of_param hD₀ ▸ mem_image_of_mem D₀ (mem_sphere_zero_iff_norm.2 hz)
    have hne : (fderiv ℝ g z).det ≠ 0 := by
      have h1 : fderiv ℝ g z = (fderiv ℝ D₁.symm (f (D₀ z))).comp
          ((fderiv ℝ f (D₀ z)).comp (fderiv ℝ D₀ z)) := by
        rw [hg]
        exact (((D₁.symm.contDiff.differentiable (by simp) _).hasFDerivAt).comp z
          ((hd hzV).hasFDerivAt.comp z
            (D₀.contDiff.differentiable (by simp) z).hasFDerivAt)).fderiv
      rw [h1, Canon.det_clm_comp, Canon.det_clm_comp]
      exact mul_ne_zero (det_fderiv_ne_zero _ _)
        (mul_ne_zero (hdet _ hz0).ne' (det_fderiv_ne_zero _ _))
    have hL := Canon.fderiv_apply_mul_I_of_fix hz (hgd z hz) hfix
    refine lt_of_le_of_ne ?_ hne.symm
    rw [Canon.det_eq_of_fix_tangent hz hL]
    -- the radial derivative points outwards
    have hray : HasDerivAt (fun s : ℝ => g (((1 + s : ℝ) : ℂ) * z)) (fderiv ℝ g z z) 0 := by
      have h0 : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) z 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z
      exact (show HasFDerivAt g (fderiv ℝ g z) (((1 + (0 : ℝ) : ℝ) : ℂ) * z) by
        simpa using (hgd z hz).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h0
    have hn := hray.norm_sq
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 ≤ ‖g (((1 + s : ℝ) : ℂ) * z)‖ ^ 2 := by
      have hc : ContinuousAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) 0 := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.eventually (hV.mem_nhds (show
        ((1 + (0 : ℝ) : ℝ) : ℂ) * z ∈ V by simpa using hzV))), self_mem_nhdsWithin] with s hs hs0
      have h1 : 1 < ‖((1 + s : ℝ) : ℂ) * z‖ := by
        rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact lt_of_lt_of_le (by linarith [mem_Ioi.1 hs0]) (le_abs_self _)
      have h2 := hside _ ⟨hs, mem_outside_range_of_param hD₀ h1⟩
      rw [inside_range_of_param hD₁] at h2
      have h3 : ¬ ‖g (((1 + s : ℝ) : ℂ) * z)‖ < 1 := fun hlt => h2
        ⟨g (((1 + s : ℝ) : ℂ) * z), mem_ball_zero_iff.2 hlt, by
          simp only [hg, D₁.apply_symm_apply]⟩
      exact one_le_pow₀ (not_lt.1 h3)
    have hslope := hn.tendsto_slope.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from
      nhdsWithin_mono (0 : ℝ) fun s hs => ne_of_gt hs)
    have hge := ge_of_tendsto hslope (hev.mp (eventually_mem_nhdsWithin.mono fun s hs h1 => by
      rw [slope_def_field]
      refine div_nonneg ?_ (by linarith [mem_Ioi.1 hs])
      simp [hfix z hz, hz]
      simpa using h1))
    simp only [add_zero, ofReal_one, one_mul, hfix z hz, Complex.inner] at hge
    simp at hge
    linarith
  obtain ⟨G, η, hη, hG, -, -⟩ := Canon.exists_diffeomorph_eqOn_of_fix_circle hV hsV hgs hfix hpos
  refine ⟨(D₀.symm.trans G).trans D₁, ?_, ?_, ?_⟩
  rotate_left
  · intro z hz
    rw [← image_sphere_of_param hD₀] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have ho : IsOpen {w : ℂ | |‖w‖ - 1| < η} :=
      isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
    have hw : ∀ᶠ w in 𝓝 (D₀ y), |‖D₀.symm w‖ - 1| < η := by
      refine (ho.preimage D₀.symm.continuous).mem_nhds ?_
      simpa [mem_sphere_zero_iff_norm.1 hy] using hη
    filter_upwards [hw] with w hw
    show D₁ (G (D₀.symm w)) = f w
    rw [hG _ hw, hg]
    simp
  · have hGs : G '' sphere 0 1 = sphere 0 1 := by
      refine (image_congr fun w hw => ?_).trans (image_id _)
      have h1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      rw [hG w (by simpa [h1] using hη), hfix w h1]
      rfl
    have hGb : G '' ball 0 1 = ball 0 1 := by
      have := Jordan.inside_image G.toHomeomorph (sphere 0 1)
      rw [Jordan.inside_sphere one_pos] at this
      rw [show (G.toHomeomorph : ℂ → ℂ) = G from rfl, hGs, Jordan.inside_sphere one_pos] at this
      exact this.symm
    rw [inside_range_of_param hD₀, inside_range_of_param hD₁, ← image_comp]
    conv_rhs => rw [← hGb, ← image_comp]
    exact image_congr fun w _ => by simp
  · have hev : ((D₀.symm.trans G).trans D₁ : ℂ → ℂ) =ᶠ[𝓝 (c 0)] f := by
      have ho : IsOpen {w : ℂ | |‖w‖ - 1| < η} :=
        isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
      filter_upwards [(ho.preimage D₀.symm.continuous).mem_nhds (show
        |‖D₀.symm (c 0)‖ - 1| < η by
          rw [← hD₀ 0, D₀.symm_apply_apply]
          simpa using hη)] with w hw
      show D₁ (G (D₀.symm w)) = f w
      rw [hG _ hw, hg]
      simp
    refine fun z => det_fderiv_pos_of_exists _ (z₀ := c 0) ?_ z
    rw [hev.fderiv_eq]
    exact hdet _ ⟨0, rfl⟩

end FurtherProofs.RationalSurgery.Standardisation
