/-
A regular zero set homeomorphic to the plane, horizontal outside a disc, is the image of the
standard plane under a diffeomorphism with compact support.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.PlaneFlatten

/-!
# Flattening a plane given by an equation

A surface of space given by a regular equation that is the height outside a cylinder, parametrised
continuously by the plane, inverts with the pole to a surface with a defining function that is the
continuous injective image of the round sphere, so by Alexander's theorem to a roundable one.

## Main results

* `FloerLinks.GrigsbyNi.IsFlatPlane`: such a surface.
* `FloerLinks.GrigsbyNi.IsFlatPlane.exists_diffeomorph`: its flattening.
-/

open Set Metric Topology Filter Function Bornology
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Port.Alexander

/-- A surface cut out in the open set `V` by a regular equation `g`, equal to the height over the
outside of the disc of radius `R` and bounded over the disc, with a proper parametrisation `c`. -/
structure IsFlatPlane (P V : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ) (c : ℂ → ℂ × ℝ) (R : ℝ) : Prop where
  isOpen : IsOpen V
  subset : P ⊆ V
  contDiffOn : ContDiffOn ℝ ∞ g V
  mem_iff : ∀ p ∈ V, p ∈ P ↔ g p = 0
  regular : ∀ p ∈ P, fderiv ℝ g p ≠ 0
  outside : ∀ p : ℂ × ℝ, R ≤ ‖p.1‖ → p ∈ V ∧ g p = p.2
  bounded : ∀ p ∈ P, ‖p.1‖ < R → |p.2| ≤ R
  continuous : Continuous c
  injective : Injective c
  range_eq : range c = P
  proper : Tendsto c (cocompact ℂ) (cocompact (ℂ × ℝ))

/-- Far away the inversion is near the pole. -/
theorem tendsto_southInversion_cocompact :
    Tendsto southInversion (cocompact (ℂ × ℝ)) (𝓝 south) := by
  refine Metric.tendsto_nhds.2 fun e he => ?_
  have hfar : ∀ᶠ p in cocompact (ℂ × ℝ), 2 / e + 2 < ‖p‖ :=
    tendsto_norm_cocompact_atTop.eventually_gt_atTop _
  filter_upwards [hfar] with p hp
  have he' : 0 < 2 / e := by positivity
  have hps : p ≠ south := fun h => by
    rw [h] at hp
    simp [south, Prod.norm_def] at hp
    linarith
  have hbig : (2 / e) ^ 2 < sqNorm (p - south) := by
    rw [sqNorm_sub_south]
    rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at hp
    rcases hp with hp | hp
    · nlinarith [sq_nonneg (p.2 + 1), norm_nonneg p.1]
    · have h1 : 2 / e < |p.2 + 1| := by
        have := abs_sub_abs_le_abs_sub p.2 (-1)
        simp at this
        linarith
      nlinarith [sq_nonneg ‖p.1‖, sq_abs (p.2 + 1)]
  have himg : sqNorm (southInversion p - south) < e ^ 2 := by
    rw [sqNorm_southInversion_sub hps, div_lt_iff₀ (sqNorm_sub_south_pos hps)]
    rw [div_pow, div_lt_iff₀ (by positivity)] at hbig
    linarith
  rw [sqNorm] at himg
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  exact ⟨lt_of_pow_lt_pow_left₀ 2 he.le (by nlinarith [sq_nonneg (southInversion p - south).2]),
    lt_of_pow_lt_pow_left₀ 2 he.le (by
      rw [sq_abs]
      nlinarith [sq_nonneg ‖(southInversion p - south).1‖])⟩

/-- Near the pole the inversion is far away. -/
theorem tendsto_southInversion_south :
    Tendsto southInversion (𝓝[≠] south) (cocompact (ℂ × ℝ)) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => sqNorm (p - south))
    (contDiff_sqNorm.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hlt : ∀ᶠ q in 𝓝 south, sqNorm (q - south) < 4 / (|C| + 1) :=
    (((contDiff_sqNorm.continuous.comp (continuous_id.sub continuous_const))).tendsto'
      south 0 (by simp [sqNorm])).eventually_lt_const (by positivity)
  filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqs hmem
  have h1 := (Real.le_norm_self _).trans ((hC _ hmem).trans (le_abs_self C))
  have hd := sqNorm_sub_south_pos hqs
  rw [sqNorm_southInversion_sub hqs, div_le_iff₀ hd] at h1
  rw [lt_div_iff₀ (by positivity)] at hq
  nlinarith

namespace IsFlatPlane

variable {P V : Set (ℂ × ℝ)} {g : ℂ × ℝ → ℝ} {c : ℂ → ℂ × ℝ} {R : ℝ}
  (h : IsFlatPlane P V g c R)
include h

/-- Outside the disc the surface is horizontal. -/
theorem mem_iff_snd {p : ℂ × ℝ} (hp : |R| < ‖p‖) : p ∈ P ↔ p.2 = 0 := by
  rcases le_or_gt R ‖p.1‖ with h1 | h1
  · rw [h.mem_iff p (h.outside p h1).1, (h.outside p h1).2]
  · refine ⟨fun hP => absurd hp (not_lt.2 ?_), fun h0 => absurd hp (not_lt.2 ?_)⟩
    · rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (h1.le.trans (le_abs_self R)) ((h.bounded p hP h1).trans (le_abs_self R))
    · rw [Prod.norm_def, h0, norm_zero]
      exact max_le (h1.le.trans (le_abs_self R)) (abs_nonneg R)

/-- The surface is closed. -/
theorem isClosed : IsClosed P := by
  have hc : IsProperMap c := (isProperMap_iff_tendsto_cocompact.2 ⟨h.continuous, h.proper⟩)
  rw [← h.range_eq]
  exact hc.isClosedMap.isClosed_range

/-- The surface is closed and regular near the pole: with the pole it inverts to a surface with a
defining function. -/
theorem nonempty_definingFunction (hsouth : south ∉ P) :
    Nonempty (DefiningFunction (insert south (southInversion '' P))) := by
  classical
  set M := |R| + 1
  -- the equation continued by the height
  set W : Set (ℂ × ℝ) := (V ∩ {p | ‖p‖ < M}) ∪ {p | R < ‖p.1‖} ∪ {p | M < ‖p‖}
  set g' : ℂ × ℝ → ℝ := fun p => if ‖p‖ < M then g p else p.2
  have hW : IsOpen W := ((h.isOpen.inter (isOpen_lt continuous_norm continuous_const)).union
    (isOpen_lt continuous_const continuous_fst.norm)).union
      (isOpen_lt continuous_const continuous_norm)
  have hout : ∀ p : ℂ × ℝ, R < ‖p.1‖ ∨ M < ‖p‖ → g' =ᶠ[𝓝 p] Prod.snd := by
    rintro p (hp | hp)
    · filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds hp] with q hq
      show (if ‖q‖ < M then g q else q.2) = q.2
      rw [(h.outside q (le_of_lt hq)).2, ite_self]
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
      exact if_neg (not_lt.2 (le_of_lt hq))
  have hin : ∀ p : ℂ × ℝ, ‖p‖ < M → g' =ᶠ[𝓝 p] g := fun p hp => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with q hq
    exact if_pos hq
  have hgs : ∀ p ∈ W, ContDiffAt ℝ ∞ g' p := by
    rintro p ((⟨hV, hp⟩ | hp) | hp)
    · exact (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hV)).congr_of_eventuallyEq (hin p hp)
    · exact contDiffAt_snd.congr_of_eventuallyEq (hout p (Or.inl hp))
    · exact contDiffAt_snd.congr_of_eventuallyEq (hout p (Or.inr hp))
  have hgW : ∀ p ∈ W, p ∈ P ↔ g' p = 0 := by
    rintro p ((⟨hV, hp⟩ | hp) | hp)
    · rw [(hin p hp).self_of_nhds, h.mem_iff p hV]
    · rw [(hout p (Or.inl hp)).self_of_nhds, h.mem_iff p (h.outside p hp.le).1,
        (h.outside p hp.le).2]
    · rw [(hout p (Or.inr hp)).self_of_nhds,
        h.mem_iff_snd ((lt_add_one _).trans (show M < ‖p‖ from hp))]
  have hgd : ∀ p ∈ P, p ∈ W ∧ fderiv ℝ g' p ≠ 0 := fun p hp => by
    rcases lt_or_ge ‖p‖ M with hM | hM
    · exact ⟨Or.inl (Or.inl ⟨h.subset hp, hM⟩),
        by rw [(hin p hM).fderiv_eq]; exact h.regular p hp⟩
    · have h0 : p.2 = 0 := (h.mem_iff_snd ((lt_add_one _).trans_le hM)).1 hp
      have h1 : R < ‖p.1‖ := by
        rw [Prod.norm_def, h0, norm_zero, max_eq_left (norm_nonneg _)] at hM
        linarith [le_abs_self R]
      refine ⟨Or.inl (Or.inr h1), fun hd => ?_⟩
      rw [(hout p (Or.inl h1)).fderiv_eq, fderiv_snd] at hd
      simpa using DFunLike.congr_fun hd ((0 : ℂ), (1 : ℝ))
  -- read through the inversion, near the pole it is the height of the sphere
  set u : ℂ × ℝ → ℝ := fun x =>
    if x = south then 0 else g' (southInversion x) * sqNorm (x - south)
  have hnear : ∀ᶠ x in 𝓝 south, x ≠ south → M < ‖southInversion x‖ :=
    eventually_nhdsWithin_iff.1 (tendsto_southInversion_south.eventually
      (tendsto_norm_cocompact_atTop.eventually_gt_atTop M))
  have hus : u =ᶠ[𝓝 south] fun x => 1 - sqNorm x := by
    filter_upwards [hnear] with x hx
    rcases eq_or_ne x south with rfl | hxs
    · simp [u, sqNorm, south]
    · show (if x = south then 0 else _) = _
      rw [if_neg hxs, (hout _ (Or.inr (hx hxs))).self_of_nhds, southInversion_snd hxs,
        div_mul_cancel₀ _ (sqNorm_sub_south_pos hxs).ne']
  set Z : Set (ℂ × ℝ) := {x | x = south ∨ x ≠ south ∧ southInversion x ∈ W}
  have hZ : IsOpen Z := isOpen_iff_mem_nhds.2 fun x hx => by
    rcases hx with rfl | ⟨hxs, hxW⟩
    · filter_upwards [hnear] with y hy
      exact (eq_or_ne y south).imp id fun hys => ⟨hys, Or.inr (hy hys)⟩
    · filter_upwards [eventually_ne_nhds hxs,
        (contDiffAt_southInversion hxs).continuousAt.preimage_mem_nhds (hW.mem_nhds hxW)] with y hy hyW
      exact Or.inr ⟨hy, hyW⟩
  have hoff : ∀ x : ℂ × ℝ, x ≠ south →
      u =ᶠ[𝓝 x] fun y => g' (southInversion y) * sqNorm (y - south) := fun x hx => by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact if_neg hy
  refine ⟨⟨u, Z, hZ, ?_, fun x hx => ContDiffAt.contDiffWithinAt ?_, fun x hx => ?_,
    fun x hx => ?_⟩⟩
  · rintro x (rfl | ⟨p, hp, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨southInversion_ne_south fun e => hsouth (e ▸ hp),
        by rw [southInversion_southInversion]; exact (hgd p hp).1⟩
  · rcases hx with rfl | ⟨hxs, hxW⟩
    · exact (contDiffAt_const.sub contDiff_sqNorm.contDiffAt).congr_of_eventuallyEq hus
    · exact (((hgs _ hxW).comp x (contDiffAt_southInversion hxs)).mul
        (contDiff_sqNorm.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
        (hoff x hxs)
  · rcases hx with rfl | ⟨hxs, hxW⟩
    · simp [u]
    · rw [(hoff x hxs).self_of_nhds, mul_eq_zero, or_iff_left (sqNorm_sub_south_pos hxs).ne',
        ← hgW _ hxW, mem_insert_iff, or_iff_right hxs]
      exact ⟨fun ⟨p, hp, e⟩ => by rwa [← e, southInversion_southInversion],
        fun hp => ⟨_, hp, southInversion_southInversion x⟩⟩
  · rcases hx with rfl | ⟨p, hp, rfl⟩
    · rw [hus.fderiv_eq, fderiv_const_sub, neg_ne_zero]
      intro h0
      have hl : HasDerivAt (fun t : ℝ => ((0 : ℂ), t)) ((0 : ℂ), (1 : ℝ)) (-1) :=
        (hasDerivAt_const (-1 : ℝ) (0 : ℂ)).prodMk (hasDerivAt_id' (-1 : ℝ))
      have h1 : HasDerivAt (fun t : ℝ => sqNorm ((0 : ℂ), t))
          (fderiv ℝ sqNorm south ((0 : ℂ), (1 : ℝ))) (-1) :=
        HasFDerivAt.comp_hasDerivAt (l := sqNorm) (-1 : ℝ)
          (contDiff_sqNorm.differentiable (by simp) south).hasFDerivAt hl
      have h2 : HasDerivAt (fun t : ℝ => sqNorm ((0 : ℂ), t)) (-2) (-1) := by
        rw [show (fun t : ℝ => sqNorm ((0 : ℂ), t)) = fun t => t ^ 2 from
          funext fun t => by simp [sqNorm]]
        exact (hasDerivAt_pow 2 (-1 : ℝ)).congr_deriv (by norm_num)
      have := h1.unique h2
      rw [h0] at this
      simp at this
    · have hps : p ≠ south := fun e => hsouth (e ▸ hp)
      have hxs := southInversion_ne_south hps
      obtain ⟨hpW, hpd⟩ := hgd p hp
      intro h0
      refine hpd ?_
      have hD : DifferentiableAt ℝ (fun y => sqNorm (y - south)) (southInversion p) :=
        (contDiff_sqNorm.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) _
      have hcomp : DifferentiableAt ℝ (fun y => g' (southInversion y)) (southInversion p) :=
        (((southInversion_southInversion p).symm ▸ hgs p hpW :
            ContDiffAt ℝ ∞ g' (southInversion (southInversion p))).comp _
          (contDiffAt_southInversion hxs)).differentiableAt (by simp)
      rw [(hoff _ hxs).fderiv_eq, fderiv_fun_mul hcomp hD, southInversion_southInversion,
        (hgW p hpW).1 hp, zero_smul, zero_add, smul_eq_zero] at h0
      have h1 := h0.resolve_left (sqNorm_sub_south_pos hxs).ne'
      have h2 : HasFDerivAt (fun y => g' (southInversion y)) (0 : ℂ × ℝ →L[ℝ] ℝ)
          (southInversion p) := h1 ▸ hcomp.hasFDerivAt
      have h3 := h2.comp p ((contDiffAt_southInversion hps).differentiableAt (by simp)).hasFDerivAt
      rw [show (fun y => g' (southInversion y)) ∘ southInversion = g' from
        funext fun y => congrArg g' (southInversion_southInversion y),
        ContinuousLinearMap.zero_comp] at h3
      exact h3.fderiv

/-- With the pole the surface inverts to a continuous injective image of the round sphere, so to
a roundable surface. -/
theorem isRoundable (hlow : ∀ p ∈ P, -(1 / 2) ≤ p.2) :
    IsRoundable (insert south (southInversion '' P)) := by
  classical
  have hne : ∀ p ∈ P, p ≠ south := fun p hp e => by
    have := hlow p hp
    rw [e] at this
    norm_num [south] at this
  obtain ⟨u⟩ := h.nonempty_definingFunction fun hs => hne _ hs rfl
  set f : ℂ × ℝ → ℂ × ℝ := fun x =>
    if x = south then south else southInversion (c (southInversion x).1)
  have hc : ∀ z, c z ∈ P := fun z => h.range_eq.subset ⟨z, rfl⟩
  have hf : ContinuousOn f roundSphere := fun x hx => by
    rcases eq_or_ne x south with rfl | hxs
    · rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, show f south = south from if_pos rfl]
      have h1 : Tendsto (fun y => (southInversion y).1) (𝓝[roundSphere \ {south}] south)
          (cocompact ℂ) := by
        refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
        have h2 : Tendsto (fun y => ‖southInversion y‖) (𝓝[roundSphere \ {south}] south) atTop :=
          tendsto_norm_cocompact_atTop.comp (tendsto_southInversion_south.mono_left
            (nhdsWithin_mono _ fun y hy => hy.2))
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [dist_zero_right, Prod.norm_def, (southInversion_snd_eq_zero_iff hy.2).2 hy.1,
          norm_zero, max_eq_left (norm_nonneg _)]
      refine (tendsto_southInversion_cocompact.comp (h.proper.comp h1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_neg hy.2).symm
    · refine ContinuousAt.continuousWithinAt ?_
      have hz : ContinuousAt (fun y => (southInversion y).1) x :=
        (contDiffAt_southInversion hxs).continuousAt.fst
      have hcz : ContinuousAt (fun y => c (southInversion y).1) x :=
        (h.continuous.tendsto _).comp hz
      have hfz : ContinuousAt (fun y => southInversion (c (southInversion y).1)) x :=
        (contDiffAt_southInversion (hne _ (hc (southInversion x).1))).continuousAt.tendsto.comp hcz
      refine hfz.congr ?_
      filter_upwards [eventually_ne_nhds hxs] with y hy
      exact (if_neg hy).symm
  have hoff : ∀ x, x ≠ south → f x = southInversion (c (southInversion x).1) := fun x hx =>
    if_neg hx
  have hplane : ∀ x ∈ roundSphere, x ≠ south →
      southInversion x = ((southInversion x).1, 0) := fun x hx hxs =>
    Prod.ext rfl ((southInversion_snd_eq_zero_iff hxs).2 hx)
  have hi : InjOn f roundSphere := fun x hx y hy he => by
    rcases eq_or_ne x south with rfl | hxs <;> rcases eq_or_ne y south with rfl | hys
    · rfl
    · rw [show f south = south from if_pos rfl, hoff y hys] at he
      exact absurd he.symm (southInversion_ne_south (hne _ (hc _)))
    · rw [show f south = south from if_pos rfl, hoff x hxs] at he
      exact absurd he (southInversion_ne_south (hne _ (hc _)))
    · rw [hoff x hxs, hoff y hys] at he
      refine injective_southInversion ?_
      rw [hplane x hx hxs, hplane y hy hys, h.injective (injective_southInversion he)]
  have himg : f '' roundSphere = insert south (southInversion '' P) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_ne x south with rfl | hxs
      · exact Or.inl (if_pos rfl)
      · exact Or.inr ⟨_, hc _, (hoff x hxs).symm⟩
    · rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨south, south_mem_roundSphere, if_pos rfl⟩
      · obtain ⟨z, rfl⟩ := h.range_eq.superset hp
        obtain ⟨hzs, hzS⟩ := southInversion_mem_roundSphere (p := (z, 0)) rfl
        refine ⟨_, hzS, ?_⟩
        rw [hoff _ (southInversion_ne_south hzs), southInversion_southInversion]
  rw [← himg] at u ⊢
  exact isRoundable_of_separatedByCircles u (isCompact_roundSphere.image_of_continuousOn hf)
    (isConnected_roundSphere.image f hf) (separatedByCircles_image hf hi)

/-- **Flattening a plane given by an equation.** -/
theorem exists_diffeomorph :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (univ ×ˢ {0}) = P ∧
      ∃ K, IsCompact K ∧ ∀ p ∉ K, G p = p := by
  -- shrink so that the surface lies above height `-1/2`
  set s := 2 * |R| + 1 with hs
  have hs0 : 0 < s := by positivity
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.smulOfUnit (Units.mk0 s hs0.ne')).toContinuousLinearEquiv
  have hL : ∀ p : ℂ × ℝ, L p = s • p := fun p => rfl
  set P' := L ⁻¹' P
  have hn : ∀ p : ℂ × ℝ, ‖(L p).1‖ = s * ‖p.1‖ := fun p => by
    rw [hL, Prod.smul_fst, norm_smul, Real.norm_of_nonneg hs0.le]
  have h' : IsFlatPlane P' (L ⁻¹' V) (fun p => s⁻¹ * g (L p)) (fun z => L.symm (c (s • z)))
      (R / s) := by
    refine ⟨h.isOpen.preimage L.continuous, preimage_mono h.subset,
      contDiffOn_const.mul (h.contDiffOn.comp L.contDiff.contDiffOn fun p hp => hp), fun p hp => ?_,
      fun p hp h0 => ?_, fun p hp => ?_, fun p hp hpR => ?_,
      L.symm.continuous.comp (h.continuous.comp (continuous_const_smul s)),
      fun z z' e => smul_right_injective ℂ hs0.ne' (h.injective (L.symm.injective e)), ?_, ?_⟩
    · rw [mem_preimage, h.mem_iff _ hp, mul_eq_zero, or_iff_right (inv_ne_zero hs0.ne')]
    · refine h.regular (L p) hp ?_
      have hd : DifferentiableAt ℝ g (L p) :=
        (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.subset hp))).differentiableAt (by simp)
      rw [fderiv_const_mul (show DifferentiableAt ℝ (fun p => g (L p)) p from
        DifferentiableAt.comp p hd L.differentiableAt), smul_eq_zero,
        or_iff_right (inv_ne_zero hs0.ne'), show (fun p => g (L p)) = g ∘ L from rfl,
        L.comp_right_fderiv] at h0
      exact ContinuousLinearMap.ext fun v => by simpa using DFunLike.congr_fun h0 (L.symm v)
    · rw [div_le_iff₀ hs0, mul_comm, ← hn] at hp
      refine ⟨(h.outside _ hp).1, ?_⟩
      rw [(h.outside _ hp).2, hL, Prod.smul_snd, smul_eq_mul, inv_mul_cancel_left₀ hs0.ne']
    · rw [lt_div_iff₀ hs0, mul_comm, ← hn] at hpR
      have h1 := h.bounded _ hp hpR
      rw [hL, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hs0] at h1
      rw [le_div_iff₀ hs0, mul_comm]
      exact h1
    · rw [show (fun z => L.symm (c (s • z))) = L.symm ∘ c ∘ (s • ·) from rfl, range_comp,
        (show Surjective fun z : ℂ => s • z from
          fun z => ⟨s⁻¹ • z, smul_inv_smul₀ hs0.ne' z⟩).range_comp c, h.range_eq,
        L.image_symm_eq_preimage]
    · exact (L.symm.toHomeomorph.toCocompactMap.cocompact_tendsto').comp (h.proper.comp
        (Homeomorph.smulOfNeZero s hs0.ne').toCocompactMap.cocompact_tendsto')
  have hlow : ∀ p ∈ P', -(1 / 2) ≤ p.2 := fun p hp => by
    rcases le_or_gt (R / s) ‖p.1‖ with h1 | h1
    · have := (h'.mem_iff p (h'.outside p h1).1).1 hp
      rw [(h'.outside p h1).2] at this
      rw [this]; norm_num
    · have h2 := (abs_le.1 (h'.bounded p hp h1)).1
      have h3 : R / s ≤ 1 / 2 := by rw [div_le_iff₀ hs0]; linarith [le_abs_self R]
      linarith
  obtain ⟨G, hG, K, hK, hGK⟩ := exists_diffeomorph_image_plane_of_isRoundable
    (h'.isRoundable hlow) h'.isClosed (R := |R / s| + 1)
    (fun p hp => h'.mem_iff_snd ((lt_add_one _).trans_le hp)) hlow
  refine ⟨(L.symm.toDiffeomorph.trans G).trans L.toDiffeomorph, ?_, L '' K,
    hK.image L.continuous, fun p hp => ?_⟩
  · show (fun p => L (G (L.symm p))) '' _ = _
    rw [← image_image (g := fun p => L (G p)) (f := L.symm),
      show L.symm '' (univ ×ˢ {(0 : ℝ)}) = univ ×ˢ {(0 : ℝ)} from ?_,
      ← image_image (g := L) (f := G), hG]
    · exact L.surjective.image_preimage P
    · rw [L.image_symm_eq_preimage]
      ext p
      simp [hL, hs0.ne']
  · show L (G (L.symm p)) = p
    rw [hGK _ fun h => hp ⟨_, h, L.apply_symm_apply p⟩, L.apply_symm_apply]

end IsFlatPlane

end GrigsbyNi

end FloerLinks
