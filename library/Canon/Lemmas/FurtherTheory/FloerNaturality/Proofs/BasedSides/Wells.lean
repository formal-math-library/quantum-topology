/-
Births along a line of a chart, and the orbits in their wells.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Anchors

/-!
# Wells

A birth can be inserted along the first axis of a chart in which the function is the first
coordinate. With the signs of a pair of indices zero and one the new minimum lies in a well: every
pseudo-gradient leads from it to the point `3 / 2` of the axis, on the way to which the function
increases.

## Main results

* `FurtherTheory.FloerNaturality.exists_isBirth_chart`: births along the axis of a chart;
* `FurtherTheory.FloerNaturality.tendsto_well`: the orbits in a well.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon Canon.BirthModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {f g : M → ℝ} {e ψ : OpenPartialHomeomorph M E3} {a c s : ℝ}

/-- **Births along the axis of a chart** in which the function is the first coordinate. -/
theorem exists_isBirth_chart (hf : IsMorseFunction (𝓡 3) f)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h0 : 0 ∈ e.target)
    (hfe : ∀ z ∈ e.source, f z = e z 0 + c) (hs : s ^ 2 = 1) :
    ∀ᶠ r in 𝓝[>] 0, ∃ g ψ, Canon.IsBirth f g s s r c ψ ∧ IsMorseFunction (𝓡 3) g ∧
      ψ.source = e.source ∧ ∀ z ∈ e.source, e z = r • flatCoord s s (ψ z) := by
  set S := flatCoord s s
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (0 : E3) 128, r • S y ∈ e.target :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun r y => r • S y ∈ e.target) fun y _ => by
      have hcont : Continuous fun w : ℝ × E3 => w.1 • S w.2 := by fun_prop
      refine (hcont.tendsto (0, y)).eventually (?_ : e.target ∈ 𝓝 ((0 : ℝ) • S y))
      rw [zero_smul]
      exact e.open_target.mem_nhds h0
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with r hr hr0
  replace hr0 : 0 < r := hr0
  let T : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne')).trans S.symm
  have hTs : ∀ y, T.symm y = r • S y := fun y => by
    simp [T, Homeomorph.smulOfNeZero, Units.smul_def]
  set ψ := e.transHomeomorph T
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
    refine transHomeomorph_mem_maximalAtlas_of_contDiff he T ?_ ?_
    · exact (contDiff_flatCoord_symm s s).comp (contDiff_id.const_smul r⁻¹)
    · rw [show ⇑T.symm = fun y => r • S y from funext hTs]
      exact (contDiff_flatCoord s s).const_smul r
  have hball : closedBall 0 128 ⊆ ψ.target := fun y hy => by
    show T.symm y ∈ e.target
    rw [hTs]
    exact hr y hy
  have hS : ∀ z, e z = r • S (ψ z) := fun z => by
    rw [show ψ z = S.symm (r⁻¹ • e z) from rfl, S.apply_symm_apply, smul_inv_smul₀ hr0.ne']
  have hflat : ∀ z ∈ ψ.source, f z = r * flat s s (ψ z) + c := fun z hz => by
    rw [hfe z hz, hS z]
    rfl
  classical
  set g : M → ℝ := fun z => if z ∈ ψ.source then r * height s s 0 (ψ z) + c else f z
  have hb : Canon.IsBirth f g s s r c ψ :=
    ⟨hs, hs, hr0, hψ, hball, hflat, fun z hz => if_pos hz, fun z hz => if_neg hz⟩
  have hout : ∀ z ∉ ψ.source, g =ᶠ[𝓝 z] f := fun z hz => hb.eventuallyEq fun ⟨y, hy, hyz⟩ =>
    hz (hyz ▸ ψ.map_target (hball (closedBall_subset_closedBall (by norm_num) hy)))
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun z => by
    by_cases hz : z ∈ ψ.source
    · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => r * height s s 0 (ψ x) + c) z :=
        ((contMDiff_const.mul (contDiff_height s s 0).contMDiff).add
          contMDiff_const).contMDiffAt.comp z (contMDiffAt_of_mem_maximalAtlas hψ hz)
      exact h1.congr_of_eventuallyEq
        (eventuallyEq_of_mem (ψ.open_source.mem_nhds hz) fun x hx => if_pos hx)
    · exact hf.1.contMDiffAt.congr_of_eventuallyEq (hout z hz)
  exact ⟨g, ψ, hb, isMorseFunction_of_height hs hs hr0.ne' hψ hg hf hb.eq_height hout, rfl,
    fun z _ => hS z⟩

/-- The value of the model near the axis. -/
theorem height_eq_of_le {p : E3} (hp : ‖p‖ ≤ 32) :
    height s s 0 p = p 0 ^ 3 / 3 - p 0 + s * (p 1 ^ 2 + p 2 ^ 2) := by
  rw [height, coeff, cutoff_eq_one (by nlinarith [norm_nonneg p])]
  ring

/-- **Orbits in a well.** Every pseudo-gradient leads to the point `3 / 2` of the axis from the new
minimum, within the chart. -/
theorem tendsto_well [CompactSpace M] (hb : Canon.IsBirth f g 1 1 a c ψ)
    (hg : IsMorseFunction (𝓡 3) g) {X : M → E3} (hX : IsPseudoGradient g X) {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) :
    Tendsto (fun t => φ t (ψ.symm (axisPoint (3 / 2)))) atBot (𝓝 (ψ.symm (axisPoint 1))) ∧
      ∀ t ≤ 0, φ t (ψ.symm (axisPoint (3 / 2))) ∈ ψ.source := by
  set D : Set E3 := {p | |p 0 - 1| ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1}
  set D' : Set E3 := {p | |p 0 - 1| < 1 ∧ p 1 ^ 2 + p 2 ^ 2 < 1}
  have hDn : D ⊆ closedBall 0 32 := fun p ⟨h1, h2⟩ => by
    rw [abs_le] at h1
    have : ‖p‖ ^ 2 ≤ 32 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    exact mem_closedBall_zero_iff.2 (le_of_sq_le_sq this (by norm_num))
  have hDt : D ⊆ ψ.target := hDn.trans ((closedBall_subset_closedBall (by norm_num)).trans
    hb.closedBall_subset)
  have hDD : D' ⊆ D := fun p hp => ⟨hp.1.le, hp.2.le⟩
  have h1 : Continuous fun p : E3 => |p 0 - 1| := by fun_prop
  have h2 : Continuous fun p : E3 => p 1 ^ 2 + p 2 ^ 2 := by fun_prop
  have hDc : IsCompact D := (isCompact_closedBall (0 : E3) 32).of_isClosed_subset
    ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)) hDn
  have hD'o : IsOpen D' := (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hC : IsClosed (ψ.symm '' D) :=
    (hDc.image_of_continuousOn (ψ.continuousOn_symm.mono hDt)).isClosed
  have hC' : IsOpen (ψ.symm '' D') := ψ.isOpen_image_symm_of_subset_target hD'o (hDD.trans hDt)
  have hax : ∀ u : ℝ, |u - 1| < 1 → axisPoint u ∈ D' := fun u hu => by
    simpa [D', axisPoint] using hu
  have hx : axisPoint (3 / 2) ∈ D' := hax _ (by norm_num [abs_lt])
  set x := ψ.symm (axisPoint (3 / 2))
  have hval : ∀ p ∈ D, g (ψ.symm p) = a * (p 0 ^ 3 / 3 - p 0 + (p 1 ^ 2 + p 2 ^ 2)) + c :=
    fun p hp => by
      rw [hb.eq_height _ (ψ.map_target (hDt hp)), ψ.right_inv (hDt hp),
        height_eq_of_le (mem_closedBall_zero_iff.1 (hDn hp)), one_mul]
  have hlow : ∀ t ≤ 0, g (φ t x) ≤ g x := fun t ht => by
    simpa [hφ.map_zero] using hX.monotone_height hφ hg.1 x ht
  have hsub : (fun t => φ t x) '' Iic 0 ⊆ ψ.symm '' D' := by
    refine IsPreconnected.subset_left_of_subset_union hC' hC.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (image_mono hDD hy)) ?_
      ⟨x, ⟨0, self_mem_Iic, hφ.map_zero x⟩, mem_image_of_mem _ hx⟩
      (isPreconnected_Iic.image _ (hφ.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn)
    rintro _ ⟨t, ht, rfl⟩
    by_contra hn
    rw [mem_union, not_or, notMem_compl_iff] at hn
    obtain ⟨p, hp, hpt⟩ := hn.2
    have h1 := hlow t ht
    rw [show φ t x = ψ.symm p from hpt.symm, hval p hp, hval _ (hDD hx)] at h1
    have hp' : ¬(|p 0 - 1| < 1 ∧ p 1 ^ 2 + p 2 ^ 2 < 1) := fun h => hn.1 ⟨p, h, hpt⟩
    have h2 : 0 ≤ p 0 ^ 3 / 3 - p 0 + (p 1 ^ 2 + p 2 ^ 2) := by
      have h0 := abs_le.1 hp.1
      rcases not_and_or.1 hp' with h | h
      · rcases (abs_eq zero_le_one).1 (le_antisymm hp.1 (not_lt.1 h)) with h | h
        · rw [show p 0 = 2 by linarith]
          nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
        · rw [show p 0 = 0 by linarith]
          nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      · nlinarith [mul_nonneg (sq_nonneg (p 0 - 1)) (show 0 ≤ p 0 + 2 by linarith)]
    have h3 : axisPoint (3 / 2) 0 ^ 3 / 3 - axisPoint (3 / 2) 0 +
        (axisPoint (3 / 2) 1 ^ 2 + axisPoint (3 / 2) 2 ^ 2) = -(3 / 8) := by
      show (3 / 2 : ℝ) ^ 3 / 3 - 3 / 2 + (0 ^ 2 + 0 ^ 2) = -(3 / 8)
      norm_num
    rw [h3] at h1
    linarith [hb.scale_pos, mul_nonneg hb.scale_pos.le h2]
  have hmem : ∀ t ≤ 0, φ t x ∈ ψ.symm '' D' := fun t ht => hsub ⟨t, ht, rfl⟩
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨p, hp0, hp⟩ := (hX.isLyapunovFlow hg hφ).reverse.exists_tendsto x
    have hpC : p ∈ ψ.symm '' D := hC.mem_of_tendsto hp
      ((eventually_ge_atTop 0).mono fun t ht => image_mono hDD (hmem (-t) (by linarith)))
    obtain ⟨q, hq, rfl⟩ := hpC
    have hlim : Tendsto (fun t => φ t x) atBot (𝓝 (ψ.symm q)) := by
      simpa [comp_def] using hp.comp tendsto_neg_atBot_atTop
    rcases (hb.isCriticalPoint_iff hg.1 (ψ.map_target (hDt hq))).1 (hX.eq_zero_iff.1 hp0) with h | h
    · rw [ψ.right_inv (hDt hq)] at h
      rwa [← h]
    · rw [ψ.right_inv (hDt hq)] at h
      have h3 := hq.1
      norm_num [h, axisPoint] at h3
  · obtain ⟨p, hp, hpt⟩ := hmem t ht
    exact hpt ▸ ψ.map_target (hDt (hDD hp))

omit [T2Space M] in
/-- Upside down a birth has the opposite signs. -/
theorem isBirth_neg {s' : ℝ} (hb : Canon.IsBirth f g (-s) (-s') a c ψ) :
    Canon.IsBirth (fun x => -f x) (fun x => -g x) s s' a (-c)
      (ψ.transHomeomorph (Homeomorph.neg E3)) where
  sq := by simpa using hb.sq
  sq' := by simpa using hb.sq'
  scale_pos := hb.scale_pos
  mem_atlas := transHomeomorph_mem_maximalAtlas_of_contDiff hb.mem_atlas _ contDiff_neg contDiff_neg
  closedBall_subset y hy := hb.closedBall_subset (by simpa using hy : -y ∈ closedBall 0 128)
  eq_flat x hx := by
    rw [hb.eq_flat x hx]
    simp [flat]
    ring
  eq_height x hx := by
    rw [hb.eq_height x hx]
    simp [height, coeff, cutoff]
    ring
  eq_outside x hx := congrArg Neg.neg (hb.eq_outside x hx)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Along the axis the function with the birth increases outside the two new points. -/
theorem differential_pos_of_axis (hb : Canon.IsBirth f g s s a c ψ)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hes : ψ.source = e.source)
    (heψ : ∀ z ∈ e.source, e z = a • flatCoord s s (ψ z)) {x : M} (hx : x ∈ e.source) {u : ℝ}
    (hxu : ψ x = axisPoint u) (hu : 1 < u ^ 2) {v : E3}
    (hv : differential (𝓡 3) (𝓡 3) e x v = EuclideanSpace.single 0 1) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x v := by
  set b := differential (𝓡 3) (𝓡 3) ψ x v
  have hxψ : x ∈ ψ.source := hes ▸ hx
  have key : ∀ (l : Fin 3) {F : E3 → ℝ}, DifferentiableAt ℝ F (ψ x) →
      (∀ p, a * flatCoord s s p l = F p) →
      fderiv ℝ F (ψ x) b = (EuclideanSpace.single 0 1 : E3) l := fun l F hF h => by
    have h1 := MorseDynamics.differential_apply_of_eq_comp he (f := fun z => e z l)
      (g := (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) hx (ContinuousLinearMap.differentiableAt _)
      (fun _ _ => rfl) v
    have h2 := MorseDynamics.differential_apply_of_eq_comp hb.mem_atlas (f := fun z => e z l)
      (g := F) hxψ hF (fun z hz => by rw [← h, heψ z (hes ▸ hz)]; rfl) v
    rw [← h2, h1, ContinuousLinearMap.fderiv, hv]
    rfl
  have hP := fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := ψ x)
  have hb1 : a * b 1 = 0 := by
    have h := key 1 ((hP 1).const_mul a).differentiableAt fun _ => rfl
    rw [((hP 1).const_mul a).fderiv] at h
    simpa using h
  have hb2 : a * b 2 = 0 := by
    have h := key 2 ((hP 2).const_mul a).differentiableAt fun _ => rfl
    rw [((hP 2).const_mul a).fderiv] at h
    simpa using h
  have hb0 : a * ((u ^ 2 + 1) * b 0) = 1 := by
    have hF : HasFDerivAt (fun p : E3 => a * flat s s p) _ (ψ x) :=
      (((((hP 0).pow 3).mul_const (3 : ℝ)⁻¹).add (hP 0)).add ((((hP 1).pow 2).const_mul s).add
        (((hP 2).pow 2).const_mul s))).const_mul a
    have h := key 0 hF.differentiableAt fun _ => rfl
    rw [hF.fderiv] at h
    have h' : a * (3⁻¹ * (3 * u ^ 2 * b 0)) + a * b 0 = 1 := by simpa [hxu, axisPoint] using h
    linear_combination h'
  have ha := hb.scale_pos
  have hb0' : 0 < b 0 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ u ^ 2 + 1) h)
    linarith
  have hbf : b = (b 0 / (u ^ 2 - 1)) • field s s (ψ x) := by
    have hu' : u ^ 2 - 1 ≠ 0 := (sub_pos.2 hu).ne'
    ext l
    fin_cases l
    · simp [field, hxu, axisPoint, hu']
    · simpa [field, hxu, axisPoint, ha.ne'] using hb1
    · simpa [field, hxu, axisPoint, ha.ne'] using hb2
  have hh : DifferentiableAt ℝ (height s s 0) (ψ x) :=
    (contDiff_height s s 0).differentiable (by simp) _
  have hne : ∀ w : ℝ, w ^ 2 = 1 → ψ x ≠ axisPoint w := fun w hw h => by
    have : u = w := by simpa [axisPoint] using congrArg (fun p : E3 => p 0) (hxu.symm.trans h)
    rw [this, hw] at hu
    exact lt_irrefl _ hu
  rw [MorseDynamics.differential_apply_of_eq_comp hb.mem_atlas hxψ
    ((hh.const_mul a).add_const c) hb.eq_height v, show differential (𝓡 3) (𝓡 3) ψ x v = b from rfl,
    fderiv_add_const, fderiv_const_mul hh, smul_apply, hbf, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_pos ha (mul_pos (div_pos hb0' (sub_pos.2 hu)) (fderiv_height_field_pos hb.sq hb.sq
    (left_mem_Icc.2 zero_le_one) (hne 1 (one_pow 2)) (hne (-1) (by norm_num))))

/-- A birth of equal signs `s` where `s * f` is negative enough is inserted in an ordered function,
and keeps its sides. -/
theorem IsOrdered.of_isBirth {X : M → E3} (h : IsOrdered f X) (hb : Canon.IsBirth f g s s a c ψ)
    (hg : IsMorseFunction (𝓡 3) g) (hsf : ∀ x ∈ ψ.source, s * f x < -(92 * a)) {Y : M → E3}
    (hY : IsPseudoGradient g Y) : IsOrdered g Y ∧ ∀ x, g x < 0 ↔ f x < 0 := by
  have ha := hb.scale_pos
  have hsg : ∀ x ∈ ψ.source, s * g x < 0 := fun x hx => by
    have h1 : |s * (height s s 0 (ψ x) - flat s s (ψ x))| ≤ 92 := by
      have hs : |s| = 1 := by rcases sq_eq_one_iff.1 hb.sq with h | h <;> simp [h]
      rw [abs_mul, hs, one_mul]
      rcases le_or_gt 2048 (‖ψ x‖ ^ 2) with h2 | h2
      · norm_num [height_zero_eq_flat s s h2]
      · have h3 : |ψ x 0| ≤ 46 :=
          (PiLp.norm_apply_le (ψ x) 0).trans (by nlinarith [norm_nonneg (ψ x)])
        have h4 := cutoff_mem_Icc (ψ x)
        rw [height, flat, coeff, show ψ x 0 ^ 3 / 3 + (1 - 2 * 0 - 2 * (1 - 0) * cutoff (ψ x)) *
          ψ x 0 + (s * ψ x 1 ^ 2 + s * ψ x 2 ^ 2) - (ψ x 0 ^ 3 / 3 + ψ x 0 + (s * ψ x 1 ^ 2 +
          s * ψ x 2 ^ 2)) = -(2 * cutoff (ψ x) * ψ x 0) by ring, abs_neg, abs_mul, abs_mul,
          abs_two, abs_of_nonneg h4.1]
        nlinarith [abs_nonneg (ψ x 0), h4.1, h4.2]
    have h2 := hsf x hx
    rw [hb.eq_flat x hx] at h2
    rw [hb.eq_height x hx]
    nlinarith [(abs_le.1 h1).2]
  have hnew : ∀ u : ℝ, u ^ 2 = 1 → s * g (ψ.symm (axisPoint u)) < 0 ∧
      (g (ψ.symm (axisPoint u)) < 0 ↔ IsLowCritical g (ψ.symm (axisPoint u))) := fun u hu => by
    have h1 := hsg _ (ψ.map_target (hb.axisPoint_mem_target hu))
    refine ⟨h1, ?_⟩
    rw [hb.isLowCritical_iff hg.1 hu]
    rcases sq_eq_one_iff.1 hb.sq with hs | hs <;> rcases sq_eq_one_iff.1 hu with hu | hu <;>
      rw [hs] at h1 ⊢ <;> norm_num [hu] at h1 ⊢ <;> linarith
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) g p → g p ≠ 0 ∧ (g p < 0 ↔ IsLowCritical g p) :=
    fun p hp => by
      rcases hb.eq_or_of_isCriticalPoint hg.1 hp with rfl | rfl | ⟨-, hev, hpf⟩
      · exact ⟨right_ne_zero_of_mul (hnew 1 (by norm_num)).1.ne, (hnew 1 (by norm_num)).2⟩
      · exact ⟨right_ne_zero_of_mul (hnew (-1) (by norm_num)).1.ne, (hnew (-1) (by norm_num)).2⟩
      · rw [hev.eq_of_nhds, h.splitting.neg_iff p hpf, IsLowCritical, IsLowCritical,
          chartHessian_congr hev]
        exact ⟨h.splitting.cut.ne_zero_of_field_eq_zero (h.splitting.pseudoGradient.eq_zero p hpf),
          by simp [hp, hpf]⟩
  refine ⟨⟨hg, hY, ⟨hg.1, fun x hx => hY.pos x fun hc => (hcrit x hc).1 hx⟩,
    fun p hp => (hcrit p hp).2⟩, fun x => ?_⟩
  by_cases hx : x ∈ ψ.source
  · have h1 := hsg x hx
    have h2 := hsf x hx
    rcases sq_eq_one_iff.1 hb.sq with hs | hs <;> rw [hs] at h1 h2 <;> constructor <;> intro <;>
      linarith
  · rw [hb.eq_outside x hx]

/-- **Births on a line of a chart** in which the function is the first coordinate near a point of
the line. -/
theorem exists_isBirth_line (hf : IsMorseFunction (𝓡 3) f)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {ρ : ℝ} (hρ : 0 < ρ) (hc : axisPoint c ∈ e.target)
    (hfe : ∀ z ∈ e.source, e z ∈ ball (axisPoint c) ρ → f z = e z 0) (hs : s ^ 2 = 1) :
    ∀ᶠ r in 𝓝[>] 0, ∃ g ψ, Canon.IsBirth f g s s r c ψ ∧ IsMorseFunction (𝓡 3) g ∧
      ψ.source = e.source ∩ e ⁻¹' ball (axisPoint c) ρ ∧
      (∀ x ∈ ψ.source, ∀ u, ψ x = axisPoint u ↔ e x = axisPoint (c + r * (u ^ 3 / 3 + u))) ∧
      ∀ x ∈ ψ.source, ∀ u, ψ x = axisPoint u → 1 < u ^ 2 → ∀ v,
        differential (𝓡 3) (𝓡 3) e x v = EuclideanSpace.single 0 1 →
          0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x v := by
  have hU : IsOpen (e.source ∩ e ⁻¹' ball (axisPoint c) ρ) := e.isOpen_inter_preimage isOpen_ball
  set e' := (e.restr (e.source ∩ e ⁻¹' ball (axisPoint c) ρ)).transHomeomorph
    (Homeomorph.addRight (-axisPoint c))
  have hs' : e'.source = e.source ∩ e ⁻¹' ball (axisPoint c) ρ :=
    (e.restr_source' _ hU).trans (inter_eq_right.2 inter_subset_left)
  have he' : ∀ z, e' z = e z - axisPoint c := fun z => (sub_eq_add_neg _ _).symm
  have hat : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff (restr_mem_maximalAtlas _ he hU) _
      (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
  have h0 : 0 ∈ e'.target := by
    have h1 : e.symm (axisPoint c) ∈ e'.source :=
      hs' ▸ ⟨e.map_target hc, by simpa [e.right_inv hc] using hρ⟩
    simpa [he', e.right_inv hc] using e'.map_source h1
  filter_upwards [exists_isBirth_chart hf hat h0 (c := c) (fun z hz => by
    rw [hs'] at hz
    rw [hfe z hz.1 hz.2, he']
    simp [axisPoint]) hs, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr hr0
  replace hr0 : 0 < r := hr0
  obtain ⟨g, ψ, hb, hg, hψ, heψ⟩ := hr
  have hS : ∀ u : ℝ, r • flatCoord s s (axisPoint u) + axisPoint c =
      axisPoint (c + r * (u ^ 3 / 3 + u)) := fun u => by
    ext l
    fin_cases l <;> simp [axisPoint, flat]
    ring
  refine ⟨g, ψ, hb, hg, hψ.trans hs', fun x hx u => ?_, fun x hx u hxu hu v hv => ?_⟩
  · rw [← hS, ← sub_eq_iff_eq_add, ← he', heψ x (hψ ▸ hx)]
    exact ⟨fun h => by rw [h], fun h =>
      (flatCoord s s).injective (smul_right_injective _ hr0.ne' h)⟩
  · refine differential_pos_of_axis hb hat hψ heψ (hψ ▸ hx) hxu hu (Eq.trans ?_ hv)
    have h1 := ((MorseDynamics.mdifferentiable_chart he).mdifferentiableAt
      (hs' ▸ hψ ▸ hx : x ∈ e.source ∩ _).1).hasMFDerivAt
    exact DFunLike.congr_fun ((h1.add (hasMFDerivAt_const (-axisPoint c) x)).congr_mfderiv
      (add_zero _)).mfderiv v

end FurtherTheory.FloerNaturality

end
