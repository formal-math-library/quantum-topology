/-
Functions with strictly convex level sets have no maximum inside a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.MaximumPrinciple
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.LeviForm

/-!
# Barriers for holomorphic curves

The Laplacian of a function along a holomorphic curve is its Levi form at the derivative of the
curve.  Where the level set is strictly convex, the Levi form is positive up to a multiple of the
squares of the derivatives along the complex tangent line, so by Hopf's maximum principle a curve
that touches the level set from below is constant near the point of contact.

## Main results

* `HolomorphicCurve.IsHolomorphicOn.complexLaplacian_comp`: the Laplacian along a curve.
* `HolomorphicCurve.IsHolomorphicOn.eventually_eq_of_isConvexAt`: the maximum principle.
-/

open Set Filter Topology FloerAnalysis EmbeddedContact
open scoped ContDiff

namespace HolomorphicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → E →L[ℝ] E} {f : E → ℝ}
  {u : ℂ → E} {Ω : Set ℂ} {U : Set E} {x : E}

/-- The form `df ∘ J` is smooth. -/
theorem contDiffAt_fderiv_comp (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ f y).comp (J y)) x :=
  ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_comp
    (hJ.contDiffAt (hU.mem_nhds hx))

/-- The Levi form as the exterior derivative of a form. -/
theorem leviForm_eq (hθ : DifferentiableAt ℝ (fun y => (fderiv ℝ f y).comp (J y)) x) (v : E) :
    leviForm J f x v = fderiv ℝ (fun y => (fderiv ℝ f y).comp (J y)) x (J x v) v -
      fderiv ℝ (fun y => (fderiv ℝ f y).comp (J y)) x v (J x v) := by
  have h : ∀ w ζ : E, fderiv ℝ (fun y => fderiv ℝ f y (J y w)) x ζ =
      fderiv ℝ (fun y => (fderiv ℝ f y).comp (J y)) x ζ w := fun w ζ => by
    have := fderiv_clm_apply hθ (differentiableAt_const w)
    simpa using DFunLike.congr_fun this ζ
  rw [leviForm, h, h]

/-- The derivatives of a holomorphic curve along the two axes. -/
theorem IsHolomorphicOn.dirDeriv_I (hu : IsHolomorphicOn J u Ω) {z : ℂ} (hz : z ∈ Ω)
    (hJJ : ∀ v, J (u z) (J (u z) v) = -v) : dirDeriv Complex.I u z = J (u z) (dirDeriv 1 u z) := by
  simpa [dirDeriv] using hu.fderiv_mul_I hz hJJ 1

/-- **The Laplacian along a holomorphic curve** is the Levi form at its derivative. -/
theorem IsHolomorphicOn.complexLaplacian_comp (hu : IsHolomorphicOn J u Ω) (hΩ : IsOpen Ω)
    (hU : IsOpen U) (huU : MapsTo u Ω U) (hJ : ContDiffOn ℝ ∞ J U)
    (hJJ : ∀ x ∈ U, ∀ v, J x (J x v) = -v) (hf : ContDiffOn ℝ ∞ f U) {z : ℂ} (hz : z ∈ Ω) :
    complexLaplacian (fun w => f (u w)) z = leviForm J f (u z) (fderiv ℝ u z 1) := by
  have hθ := (contDiffAt_fderiv_comp hU hJ hf (huU hz)).differentiableAt (by simp)
  have hc : ContDiffAt ℝ 2 u z := mod_cast contDiffAt_infty.1 (hu.1.contDiffAt (hΩ.mem_nhds hz)) 2
  have hd : ∀ w ∈ Ω, DifferentiableAt ℝ u w := fun w hw =>
    (hu.1.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hfd : ∀ w ∈ Ω, DifferentiableAt ℝ f (u w) := fun w hw =>
    (hf.contDiffAt (hU.mem_nhds (huU hw))).differentiableAt (by simp)
  have hI (w : ℂ) (hw : w ∈ Ω) := hu.dirDeriv_I hw (hJJ _ (huU hw))
  have h1 : dirDeriv 1 (fun w => f (u w)) =ᶠ[𝓝 z]
      fun w => -(fderiv ℝ f (u w)).comp (J (u w)) (dirDeriv Complex.I u w) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    rw [dirDeriv_comp (hfd w hw) (hd w hw), ContinuousLinearMap.comp_apply, hI w hw,
      hJJ _ (huU hw), map_neg, neg_neg]
  have h2 : dirDeriv Complex.I (fun w => f (u w)) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ f (u w)).comp (J (u w)) (dirDeriv 1 u w) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    rw [dirDeriv_comp (hfd w hw) (hd w hw), ContinuousLinearMap.comp_apply, hI w hw]
  have hθu : DifferentiableAt ℝ (fun w => (fderiv ℝ f (u w)).comp (J (u w))) z :=
    hθ.comp z (hd z hz)
  have hdd : ∀ e, DifferentiableAt ℝ (dirDeriv e u) z := fun e =>
    (contDiffAt_dirDeriv (m := 1) hc (by norm_num)).differentiableAt (by norm_num)
  rw [complexLaplacian, (dirDeriv_congr h1).eq_of_nhds, (dirDeriv_congr h2).eq_of_nhds,
    dirDeriv_neg, dirDeriv_clm_apply hθu (hdd _), dirDeriv_clm_apply hθu (hdd _), dirDeriv_comm hc,
    dirDeriv_comp (φ := fun y => (fderiv ℝ f y).comp (J y)) hθ (hd z hz),
    dirDeriv_comp (φ := fun y => (fderiv ℝ f y).comp (J y)) hθ (hd z hz), leviForm_eq hθ, hI z hz]
  simp only [dirDeriv]
  ring

/-- A function that is positive on the zeros of a nonnegative one is positive, on a compact set and
for all parameters near a given one, after a multiple of that function is added. -/
theorem exists_forall_pos_add_mul {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {L Q : X × Y → ℝ} {x : X} (hL : ∀ v, ContinuousAt L (x, v))
    (hQ : ∀ v, ContinuousAt Q (x, v)) (h0 : ∀ q, 0 ≤ Q q)
    (h : ∀ v ∈ K, Q (x, v) = 0 → 0 < L (x, v)) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ v ∈ K, 0 < L (y, v) + C * Q (y, v) := by
  have hloc : ∀ v ∈ K, ∀ᶠ q : Y × ℝ × X in 𝓝 v ×ˢ (atTop ×ˢ 𝓝 x),
      0 < L (q.2.2, q.1) + q.2.1 * Q (q.2.2, q.1) := fun v hv => by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 < L (x, v) + C * Q (x, v) := by
      rcases (h0 (x, v)).eq_or_lt with e | e
      · exact ⟨0, by simpa using h v hv e.symm⟩
      · exact ⟨(1 - L (x, v)) / Q (x, v), by simp [div_mul_cancel₀ _ e.ne']⟩
    have h1 : ∀ᶠ q : Y × ℝ × X in 𝓝 v ×ˢ (atTop ×ˢ 𝓝 x), C ≤ q.2.1 :=
      (tendsto_fst.comp tendsto_snd).eventually (eventually_ge_atTop C)
    have h2 : Tendsto (fun q : Y × ℝ × X => (q.2.2, q.1)) (𝓝 v ×ˢ (atTop ×ˢ 𝓝 x)) (𝓝 (x, v)) :=
      (tendsto_snd.comp tendsto_snd).prodMk_nhds tendsto_fst
    have h3 : ∀ᶠ q in 𝓝 (x, v), 0 < L q + C * Q q :=
      ((hL v).add ((hQ v).const_mul C)).eventually (lt_mem_nhds hC)
    filter_upwards [h1, h2.eventually h3] with q hq hq'
    nlinarith [h0 (q.2.2, q.1)]
  have hK' : ∀ᶠ q : Y × ℝ × X in 𝓝ˢ K ×ˢ (atTop ×ˢ 𝓝 x),
      0 < L (q.2.2, q.1) + q.2.1 * Q (q.2.2, q.1) := by
    rw [hK.nhdsSet_prod_eq_biSup]
    simpa using hloc
  exact ((eventually_swap_iff.1 hK').curry.mono fun q hq => hq.self_of_nhdsSet).curry.exists

/-- Near a point where the level set is strictly convex the Levi form is positive up to a multiple
of the squares of the derivatives along the complex line. -/
theorem IsConvexAt.exists_pos [FiniteDimensional ℝ E] (hc : IsConvexAt J f x) (hU : IsOpen U)
    (hJ : ContDiffOn ℝ ∞ J U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ v ≠ 0,
      0 < leviForm J f y v + C * (fderiv ℝ f y v ^ 2 + fderiv ℝ f y (J y v) ^ 2) := by
  set θ : E → E →L[ℝ] ℝ := fun y => (fderiv ℝ f y).comp (J y)
  have hθ := contDiffAt_fderiv_comp hU hJ hf hx
  have hθ' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ θ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (contDiffAt_fderiv_comp hU hJ hf hy).differentiableAt (by simp)
  have h0 (v : E) : ContinuousAt (fun q : E × E => J q.1 q.2) (x, v) :=
    ((hJ.contDiffAt (hU.mem_nhds hx)).continuousAt.comp (x := (x, v)) continuousAt_fst).clm_apply
      continuousAt_snd
  have h1 (v : E) : ContinuousAt (fun q : E × E => fderiv ℝ f q.1) (x, v) :=
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (x := (x, v)) continuousAt_fst
  have h2 (v : E) : ContinuousAt (fun q : E × E => fderiv ℝ θ q.1) (x, v) :=
    (hθ.fderiv_right (m := ∞) (by simp)).continuousAt.comp (x := (x, v)) continuousAt_fst
  obtain ⟨C, hC⟩ := exists_forall_pos_add_mul (isCompact_sphere (0 : E) 1)
    (L := fun q => fderiv ℝ θ q.1 (J q.1 q.2) q.2 - fderiv ℝ θ q.1 q.2 (J q.1 q.2))
    (Q := fun q => fderiv ℝ f q.1 q.2 ^ 2 + fderiv ℝ f q.1 (J q.1 q.2) ^ 2) (x := x)
    (fun v => (((h2 v).clm_apply (h0 v)).clm_apply continuousAt_snd).sub
      (((h2 v).clm_apply continuousAt_snd).clm_apply (h0 v)))
    (fun v => (((h1 v).clm_apply continuousAt_snd).pow 2).add (((h1 v).clm_apply (h0 v)).pow 2))
    (fun q => by positivity) fun v hv h => by
      have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      rw [← leviForm_eq hθ'.self_of_nhds]
      exact hc v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) (pow_eq_zero_iff two_ne_zero |>.1 h3.1)
        (pow_eq_zero_iff two_ne_zero |>.1 h3.2)
  refine ⟨C, ?_⟩
  filter_upwards [hC, hθ'] with y hy hθy v hv
  have h3 := hy (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  rw [leviForm_eq hθy]
  have h4 : 0 < ‖v‖⁻¹ ^ 2 := by positivity
  refine (mul_pos_iff_of_pos_left h4).1 (h3.trans_eq ?_)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- Convexity at a point depends only on the structure near it. -/
theorem IsConvexAt.congr_of_eventuallyEq {J' : E → E →L[ℝ] E} (h : IsConvexAt J f x)
    (hJ : J' =ᶠ[𝓝 x] J) : IsConvexAt J' f x := by
  intro v hv h1 h2
  have h3 (v : E) : (fun y => fderiv ℝ f y (J' y v)) =ᶠ[𝓝 x] fun y => fderiv ℝ f y (J y v) := by
    filter_upwards [hJ] with y hy
    rw [hy]
  rw [leviForm, (h3 _).fderiv_eq, (h3 _).fderiv_eq, hJ.eq_of_nhds]
  exact h v hv h1 (by rwa [hJ.eq_of_nhds] at h2)

/-- **Curves do not touch strictly convex level sets from below.** -/
theorem IsHolomorphicOn.eventually_eq_of_isConvexAt [FiniteDimensional ℝ E]
    (hu : IsHolomorphicOn J u Ω) (hΩ : IsOpen Ω) (hU : IsOpen U) (huU : MapsTo u Ω U)
    (hJ : ContDiffOn ℝ ∞ J U) (hJJ : ∀ x ∈ U, ∀ v, J x (J x v) = -v) (hf : ContDiffOn ℝ ∞ f U)
    {z : ℂ} (hz : z ∈ Ω) (hc : IsConvexAt J f (u z)) (hmax : ∀ w ∈ Ω, f (u w) ≤ f (u z)) :
    ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨C, hC⟩ := hc.exists_pos hU hJ hf (huU hz)
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hC
  have hΩV : IsOpen (Ω ∩ u ⁻¹' V) := hu.1.continuousOn.isOpen_inter_preimage hΩ hVo
  set g : ℂ → ℝ := fun w => f (u w)
  have hg : ContDiffOn ℝ ∞ g Ω := hf.comp hu.1 huU
  have hI (w : ℂ) (hw : w ∈ Ω) := hu.dirDeriv_I hw (hJJ _ (huU hw))
  have hd (e w : ℂ) (hw : w ∈ Ω) : dirDeriv e g w = fderiv ℝ f (u w) (dirDeriv e u w) :=
    dirDeriv_comp ((hf.contDiffAt (hU.mem_nhds (huU hw))).differentiableAt (by simp))
      ((hu.1.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp))
  have hpos : ∀ w ∈ Ω ∩ u ⁻¹' V, dirDeriv 1 u w ≠ 0 →
      0 < complexLaplacian g w + C * (dirDeriv 1 g w ^ 2 + dirDeriv Complex.I g w ^ 2) := by
    intro w hw h
    rw [hu.complexLaplacian_comp hΩ hU huU hJ hJJ hf hw.1, hd _ _ hw.1, hd _ _ hw.1, hI w hw.1]
    exact hV _ hw.2 _ h
  have hsub : IsSubharmonicOn g (Ω ∩ u ⁻¹' V) := by
    have hcont (e w : ℂ) (hw : w ∈ Ω) : ContinuousAt (fun v => -C * dirDeriv e g v) w :=
      continuousAt_const.mul (contDiffAt_dirDeriv (m := ∞) (hg.contDiffAt (hΩ.mem_nhds hw))
        (by simp)).continuousAt
    refine ⟨(contDiffOn_infty.1 hg 2).mono inter_subset_left, fun w hw =>
      ⟨_, _, hcont 1 w hw.1, hcont Complex.I w hw.1, ?_⟩⟩
    filter_upwards [hΩV.mem_nhds hw] with v hv
    by_cases h : dirDeriv 1 u v = 0
    · rw [hu.complexLaplacian_comp hΩ hU huU hJ hJJ hf hv.1, hd _ _ hv.1, hd _ _ hv.1, hI v hv.1,
        show fderiv ℝ u v 1 = 0 from h, h]
      simp [leviForm]
    · linarith [hpos v hv h]
  have hconst := eventually_eq_of_le_planeLaplacian hΩV hsub ⟨hz, hzV⟩ fun w hw => hmax w hw.1
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hconst.and (hΩV.mem_nhds ⟨hz, hzV⟩))
  have h0 : ∀ w ∈ Metric.ball z r, fderiv ℝ u w = 0 := fun w hw => by
    have h1 (e : ℂ) : dirDeriv e g =ᶠ[𝓝 w] fun _ => 0 := by
      have : g =ᶠ[𝓝 w] fun _ => g z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv using (hB v hv).1
      exact (dirDeriv_congr this).trans (.of_eq (funext fun v => by simp [dirDeriv]))
    have h2 (e : ℂ) : dirDeriv e (dirDeriv e g) w = 0 := by
      rw [(dirDeriv_congr (h1 e)).eq_of_nhds]
      simp [dirDeriv]
    have h3 : dirDeriv 1 u w = 0 := by
      by_contra h
      have := hpos w (hB w hw).2 h
      rw [complexLaplacian, h2, h2, (h1 _).eq_of_nhds, (h1 _).eq_of_nhds] at this
      simp at this
    have h4 := hI w (hB w hw).2.1
    rw [h3, map_zero] at h4
    refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i => ?_)
    fin_cases i
    · simpa using! h3
    · simpa using! h4
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    ((hu.1.differentiableOn (by simp)).mono fun v hv => (hB v hv).2.1) h0 hw
    (Metric.mem_ball_self hr)

end HolomorphicCurve
