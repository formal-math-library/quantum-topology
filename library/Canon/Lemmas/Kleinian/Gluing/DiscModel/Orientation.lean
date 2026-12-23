/-
The sense in which two half-plane maps run along their common boundary.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscModel.HalfPlaneMap

/-!
# The two sides of a boundary

Half-plane maps of the two sides of a curve run along it in opposite senses.  Seen from a point
of the other side, each boundary parametrisation turns once, in the positive sense: its centred
inverse is a Cayley coordinate times an exponential with equal limits at both ends.  The product
of the two centred inverses is constant, so the change of parameter cannot be increasing.

## Main results

* `Kleinian.Gluing.exists_boundaryLog`: the turning of one side.
* `Kleinian.Gluing.strictAnti_boundaryMap`: the change of parameter decreases.
-/

open Set Filter Topology Metric Complex Kleinian.Uniformisation
open scoped Real

noncomputable section

namespace Kleinian.Gluing

/-- The Cayley coordinate of a real number as an exponential. -/
theorem cayleyCoord_ofReal (t : ℝ) :
    cayleyCoord t = exp (((2 * Real.arctan t + π : ℝ) : ℂ) * I) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hc : Real.cos (2 * Real.arctan t + π) = (t ^ 2 - 1) / (1 + t ^ 2) := by
    rw [Real.cos_add_pi, Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have hs : Real.sin (2 * Real.arctan t + π) = -(2 * t) / (1 + t ^ 2) := by
    rw [Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp
    rw [Real.sq_sqrt h.le]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, hc]
    simp [cayleyCoord, Complex.div_re, normSq_apply]
    field_simp
    ring
  · rw [exp_ofReal_mul_I_im, hs]
    simp [cayleyCoord, Complex.div_im, normSq_apply]
    field_simp
    ring

/-- The Cayley coordinate of a real number lies on the circle and is not one. -/
theorem norm_cayleyCoord_ofReal (t : ℝ) : ‖cayleyCoord t‖ = 1 ∧ cayleyCoord t ≠ 1 := by
  refine ⟨by rw [cayleyCoord_ofReal, norm_exp_ofReal_mul_I], fun h => ?_⟩
  have ht : (t : ℂ) + I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  rw [cayleyCoord, div_eq_one_iff_eq ht] at h
  have h5 := congrArg Complex.im h
  norm_num at h5

/-- The Cayley coordinate tends to one at both ends of the line. -/
theorem tendsto_cayleyCoord_ofReal :
    Tendsto (fun t : ℝ => cayleyCoord t) (cocompact ℝ) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (t : ℂ) + I) (cocompact ℝ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_norm_cocompact_atTop (E := ℝ))
    calc ‖t‖ = |((t : ℂ) + I).re| := by simp
      _ ≤ _ := abs_re_le_norm _
  have h2 : Tendsto (fun t : ℝ => 1 - 2 * I * ((t : ℂ) + I)⁻¹) (cocompact ℝ) (𝓝 (1 - 2 * I * 0)) :=
    ((tendsto_inv₀_cobounded.comp h).const_mul _).const_sub 1
  rw [mul_zero, sub_zero] at h2
  refine h2.congr fun t => ?_
  have ht : (t : ℂ) + I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  rw [cayleyCoord, eq_div_iff ht, sub_mul, mul_assoc, inv_mul_cancel₀ ht]
  ring

/-- **The turning of one side**: seen from a point off the closed half-plane's image, the boundary
of a half-plane map turns as the Cayley coordinate does, up to an exponential with equal limits
at both ends. -/
theorem exists_boundaryLog {R : ℂ → ℂ} {W : Set ℂ} (h : IsHalfPlaneMap R W) {p : ℂ}
    (hp : p ∉ R '' closedHalfPlane) :
    ∃ (θ : ℝ → ℂ) (L : ℂ), Continuous θ ∧ Tendsto θ (cocompact ℝ) (𝓝 L) ∧
      ∀ t : ℝ, (R t - p)⁻¹ - (R I - p)⁻¹ = exp (θ t) * cayleyCoord t := by
  classical
  set G : ℂ → ℂ := fun u => if u = 1 then 0 else (R (cayleyPoint u) - p)⁻¹
  have hne : ∀ z ∈ closedHalfPlane, R z - p ≠ 0 := fun z hz h0 =>
    hp ⟨z, hz, sub_eq_zero.1 h0⟩
  have him : ∀ u ∈ closedBall (0 : ℂ) 1, u ≠ 1 → cayleyPoint u ∈ closedHalfPlane := by
    intro u hu hu1
    have h1 : 0 < normSq (1 - u) := normSq_pos.2 (sub_ne_zero.2 hu1.symm)
    have h2 : u.re * u.re + u.im * u.im ≤ 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)
    show 0 ≤ (cayleyPoint u).im
    rw [show (cayleyPoint u).im = (1 - (u.re * u.re + u.im * u.im)) / normSq (1 - u) by
      simp only [cayleyPoint, div_im, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im,
        one_re, one_im]
      ring]
    exact div_nonneg (by linarith) h1.le
  have hcp : ∀ u : ℂ, u ≠ 1 → ContinuousAt cayleyPoint u := fun u hu =>
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hu.symm)
  have hG : ContinuousOn G (closedBall 0 1) := by
    intro u hu
    by_cases hu1 : u = 1
    · subst hu1
      have hlim : Tendsto (fun w => (R (cayleyPoint w) - p)⁻¹) (𝓝[closedBall 0 1 \ {1}] (1 : ℂ))
          (𝓝 0) := by
        refine tendsto_inv₀_cobounded.comp ?_
        have hcp' : Tendsto cayleyPoint (𝓝[closedBall 0 1 \ {1}] (1 : ℂ))
            (cocompact ℂ ⊓ 𝓟 closedHalfPlane) := by
          refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (eventually_nhdsWithin_of_forall
            fun w hw => him w hw.1 hw.2)⟩
          rw [← Metric.cobounded_eq_cocompact]
          have hnum : Tendsto (fun w : ℂ => I * (1 + w)) (𝓝[closedBall 0 1 \ {1}] 1)
              (𝓝 (I * (1 + 1))) :=
            ((continuous_const.mul (continuous_const.add continuous_id)).tendsto _).mono_left
              nhdsWithin_le_nhds
          have hden : Tendsto (fun w : ℂ => 1 - w) (𝓝[closedBall 0 1 \ {1}] 1) (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
              fun w hw h0 => hw.2 (sub_eq_zero.1 h0).symm⟩
            have hc : Continuous fun w : ℂ => 1 - w := by fun_prop
            simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
          rw [← tendsto_norm_atTop_iff_cobounded]
          have hq := (tendsto_norm_atTop_iff_cobounded.2 (tendsto_inv₀_nhdsNE_zero.comp hden))
          have := Tendsto.pos_mul_atTop (C := ‖I * (1 + 1 : ℂ)‖) (by simp) hnum.norm hq
          exact this.congr fun w => by simp [cayleyPoint, div_eq_mul_inv]
        have := h.tendsto.comp hcp'
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at this
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun w => ?_)
          (tendsto_atTop_add_const_right _ (-‖p‖) this)
        simpa [Function.comp_apply, ← sub_eq_add_neg] using norm_sub_norm_le (R (cayleyPoint w)) p
      rw [← continuousWithinAt_diff_singleton, ContinuousWithinAt]
      simp only [G, if_pos rfl]
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun w hw => (if_neg hw.2).symm)
    · have h1 : ContinuousWithinAt (fun w => (R (cayleyPoint w) - p)⁻¹) (closedBall 0 1) u := by
        refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := closedBall 0 1 \ {1}) ?_
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hu1)))
        refine (((h.continuousOn _ (him u hu hu1)).comp (hcp u hu1).continuousWithinAt
          fun w hw => him w hw.1 hw.2).sub continuousWithinAt_const).inv₀ (hne _ (him u hu hu1))
      refine h1.congr_of_eventuallyEq ?_ (if_neg hu1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hu1)] with w hw using if_neg hw
  have hcpi : ∀ u v : ℂ, u ≠ 1 → v ≠ 1 → cayleyPoint u = cayleyPoint v → u = v := fun u v hu hv e => by
    rw [cayleyPoint, cayleyPoint, div_eq_div_iff (sub_ne_zero.2 hu.symm) (sub_ne_zero.2 hv.symm)] at e
    linear_combination (-I / 2) * e + (u - v) * I_mul_I
  have hGi : InjOn G (closedBall 0 1) := fun u hu v hv e => by
    simp only [G] at e
    split_ifs at e with hu1 hv1 hv1
    · rw [hu1, hv1]
    · exact absurd e.symm (inv_ne_zero (hne _ (him v hv hv1)))
    · exact absurd e (inv_ne_zero (hne _ (him u hu hu1)))
    · exact hcpi u v hu1 hv1 (h.injOn (him u hu hu1) (him v hv hv1) (sub_left_inj.1 (inv_inj.1 e)))
  have hb1 : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 1 := fun u hu h1 => by simp [h1] at hu
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    refine DifferentiableOn.congr ?_ fun u hu => if_neg (hb1 u hu)
    refine ((h.differentiableOn.comp ?_ fun u hu => im_cayleyPoint_pos (mem_ball_zero_iff.1 hu)
      ).sub_const p).inv fun u hu =>
        hne _ (mem_closedHalfPlane_of_pos (im_cayleyPoint_pos (mem_ball_zero_iff.1 hu)))
    exact ((differentiableOn_id.const_add 1).const_mul I).div (differentiableOn_id.const_sub 1)
      fun u hu => sub_ne_zero.2 (hb1 u hu).symm
  have hd0 : deriv G 0 ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hGd
    (hGi.mono ball_subset_closedBall) (mem_ball_self one_pos)
  have hq0 : ∀ u ∈ closedBall (0 : ℂ) 1, dslope G 0 u ≠ 0 := fun u hu => by
    by_cases hu0 : u = 0
    · rwa [hu0, dslope_same]
    · intro hz
      refine hu0 (hGi hu (mem_closedBall_self zero_le_one) ?_)
      have := sub_smul_dslope G 0 u
      rw [hz, smul_zero] at this
      exact sub_eq_zero.1 this.symm
  obtain ⟨θ, hθc, hθ⟩ := Port.hasLogOn_of_convex (convex_closedBall (0 : ℂ) 1)
    ((continuousOn_dslope (closedBall_mem_nhds _ one_pos)).2
      ⟨hG, hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))⟩) hq0
  have hmem : ∀ t : ℝ, cayleyCoord t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_cayleyCoord_ofReal t).1.le
  refine ⟨fun t => θ (cayleyCoord t), θ 1, hθc.comp_continuous ?_ hmem, ?_, fun t => ?_⟩
  · exact (continuous_ofReal.sub continuous_const).div (continuous_ofReal.add continuous_const)
      fun t h0 => by simpa using congrArg Complex.im h0
  · exact (hθc 1 (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_cayleyCoord_ofReal, Eventually.of_forall hmem⟩)
  · have hnc := (norm_cayleyCoord_ofReal t).2
    have ht : cayleyPoint (cayleyCoord t) = (t : ℂ) := by
      have h0 : (t : ℂ) + I ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
      have hI := I_ne_zero
      rw [cayleyPoint, cayleyCoord, div_eq_iff]
      · field_simp
        ring
      · exact sub_ne_zero.2 hnc.symm
    rw [hθ _ (hmem t), mul_comm, ← smul_eq_mul]
    refine Eq.trans ?_ (Eq.trans (sub_smul_dslope G 0 (cayleyCoord t)).symm (by rw [sub_zero]))
    simp only [G, if_neg hnc, if_neg (zero_ne_one' ℂ), ht]
    simp [cayleyPoint]

/-- **The two sides run in opposite senses.** -/
theorem strictAnti_boundaryMap {R₁ R₂ : ℂ → ℂ} {W₁ W₂ : Set ℂ} (h₁ : IsHalfPlaneMap R₁ W₁)
    (h₂ : IsHalfPlaneMap R₂ W₂) (hd : Disjoint W₁ W₂) {b : ℝ → ℝ} (hb : Continuous b)
    (hbs : Function.Surjective b) (heq : ∀ t : ℝ, R₂ (b t) = R₁ t) : StrictAnti b := by
  have hinj : Function.Injective b := fun s t e => Complex.ofReal_injective
    (h₁.injOn (ofReal_mem_closedHalfPlane s) (ofReal_mem_closedHalfPlane t)
      (by rw [← heq, ← heq, e]))
  refine (hb.strictMono_of_inj hinj).resolve_left fun hmono => ?_
  set p₁ := R₁ I
  set p₂ := R₂ I
  have hI : I ∈ {z : ℂ | 0 < z.im} := by simp
  have hp₁ : p₁ ∈ W₁ := h₁.image_upper ▸ mem_image_of_mem R₁ hI
  have hp₂ : p₂ ∈ W₂ := h₂.image_upper ▸ mem_image_of_mem R₂ hI
  have hn₂ : p₂ ∉ R₁ '' closedHalfPlane := h₁.image_closedHalfPlane.symm ▸
    fun hh => disjoint_left.1 (hd.closure_left h₂.isOpen) hh hp₂
  have hn₁ : p₁ ∉ R₂ '' closedHalfPlane := h₂.image_closedHalfPlane.symm ▸
    fun hh => disjoint_left.1 (hd.symm.closure_left h₁.isOpen) hh hp₁
  obtain ⟨θ₁, L₁, hc₁, hl₁, he₁⟩ := exists_boundaryLog h₁ hn₂
  obtain ⟨θ₂, L₂, hc₂, hl₂, he₂⟩ := exists_boundaryLog h₂ hn₁
  set a : ℝ → ℂ := fun t => ((2 * Real.arctan t + π : ℝ) : ℂ) * I
  set S : ℝ → ℂ := fun t => θ₁ t + θ₂ (b t) + (a t + a (b t))
  have hne : p₁ - p₂ ≠ 0 := sub_ne_zero.2 fun e => disjoint_left.1 hd hp₁ (e ▸ hp₂)
  have hS : ∀ t, exp (S t) = -((p₁ - p₂)⁻¹ ^ 2) := fun t => by
    have hR2 : R₁ t - p₂ ≠ 0 :=
      sub_ne_zero.2 fun e => hn₂ ⟨t, ofReal_mem_closedHalfPlane t, e⟩
    have hR1 : R₁ t - p₁ ≠ 0 :=
      sub_ne_zero.2 fun e => hn₁ ⟨b t, ofReal_mem_closedHalfPlane _, by rw [heq]; exact e⟩
    have h21 : p₂ - p₁ ≠ 0 := by simpa using neg_ne_zero.2 hne
    rw [exp_add, exp_add, exp_add, ← cayleyCoord_ofReal, ← cayleyCoord_ofReal,
      mul_mul_mul_comm, ← he₁, ← he₂, heq, inv_sub_inv hR2 hne, inv_sub_inv hR1 h21]
    field_simp
    ring
  have hac : Continuous a := by
    simp only [a]
    fun_prop
  have hScont : Continuous S := (hc₁.add (hc₂.comp hb)).add (hac.add (hac.comp hb))
  have hconst : ∀ t, S t = S 0 := fun t =>
    Port.eqOn_of_isPreconnected isPreconnected_univ hScont.continuousOn continuousOn_const
      (fun x _ => (hS x).trans (hS 0).symm) (mem_univ 0) rfl (mem_univ t)
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective b hmono hbs
  have hup : Tendsto a atTop (𝓝 (((2 * (π / 2) + π : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto _).comp (((Real.tendsto_arctan_atTop.mono_right
      nhdsWithin_le_nhds).const_mul 2).add_const π)).mul_const I
  have hdown : Tendsto a atBot (𝓝 (((2 * -(π / 2) + π : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto _).comp (((Real.tendsto_arctan_atBot.mono_right
      nhdsWithin_le_nhds).const_mul 2).add_const π)).mul_const I
  have htop := ((hl₁.mono_left atTop_le_cocompact).add ((hl₂.mono_left atTop_le_cocompact).comp
    e.tendsto_atTop)).add (hup.add (hup.comp e.tendsto_atTop))
  have hbot := ((hl₁.mono_left atBot_le_cocompact).add ((hl₂.mono_left atBot_le_cocompact).comp
    e.tendsto_atBot)).add (hdown.add (hdown.comp e.tendsto_atBot))
  have h1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hconst t).symm) htop
  have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hconst t).symm) hbot
  have h3 := h1.symm.trans h2
  have h4 := congrArg Complex.im h3
  simp at h4
  linarith [Real.pi_pos]

end Kleinian.Gluing
