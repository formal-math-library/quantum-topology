/-
The band inside the one-handle that joins two components of a link.
-/
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Connected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Step
import Canon.Published3.Knot.BandSurgery
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The band in a handle

Two components of a link that are joined through a one-handle run through the handle along two
opposite edges of a band.

## Main results

* `FurtherNotions.KnotFloer.JoinsComponents.Through.exists_isOrientedBand`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology Real

namespace FurtherNotions.KnotFloer

/-- A half circle from a direction of the first axis to the other. -/
private noncomputable def arc (s : ℝ) : S2 :=
  ⟨!₂[Real.cos (π * s), Real.sin (π * s), 0], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

private theorem contDiff_coe_arc : ContDiff ℝ ∞ fun s => (arc s : V3) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul contDiff_id).cos
  · exact (contDiff_const.mul contDiff_id).sin
  · exact contDiff_const

private theorem contMDiff_arc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ arc :=
  have : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  contDiff_coe_arc.contMDiff.codRestrict_sphere (n := 2) fun s => (arc s).2

private theorem mfderiv_arc_ne_zero (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) arc s ≠ 0 := by
  have : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
    (contMDiff_arc.mdifferentiableAt (by simp)) fun h => ?_
  have h0 : HasDerivAt (fun s => (arc s : V3) 0) (-(Real.sin (π * s) * π)) s := by
    simpa [arc] using ((hasDerivAt_id s).const_mul π).cos
  have h1 : HasDerivAt (fun s => (arc s : V3) 1) (Real.cos (π * s) * π) s := by
    simpa [arc] using ((hasDerivAt_id s).const_mul π).sin
  have hd := (contDiff_coe_arc.differentiable (by simp) s).hasDerivAt
  rw [h] at hd
  have hc := fun i => ((EuclideanSpace.proj i).hasFDerivAt (x := (arc s : V3))).comp_hasDerivAt s hd
  have e0 := h0.unique (hc 0)
  have e1 := h1.unique (hc 1)
  have := Real.sin_sq_add_cos_sq (π * s)
  simp [Real.pi_ne_zero] at e0 e1
  simp [e0, e1] at this

/-- The coordinates of a band in a neck. -/
private noncomputable def strip (p : ℝ × ℝ) : ℝ × S2 := (Real.sin (p.2 - 1 / 2) / 2, arc p.1)

private theorem contDiff_time : ContDiff ℝ ∞ fun t : ℝ => Real.sin (t - 1 / 2) / 2 :=
  (contDiff_id.sub contDiff_const).sin.div_const 2

private theorem contMDiff_strip :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ strip :=
  (contDiff_time.comp contDiff_snd).contMDiff.prodMk
    (contMDiff_arc.comp contDiff_fst.contMDiff)

private theorem strip_mem (p : ℝ × ℝ) : (strip p).1 ∈ Ioo (-1 : ℝ) 1 := by
  have h := Real.sin_le_one (p.2 - 1 / 2)
  have h' := Real.neg_one_le_sin (p.2 - 1 / 2)
  constructor <;> simp only [strip] <;> linarith

private theorem sub_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t - 1 / 2 ∈ Icc (-(π / 2)) (π / 2) := by
  constructor <;> linarith [Real.two_le_pi]

private theorem injOn_strip : InjOn strip (Icc 0 1) := by
  rintro ⟨s, t⟩ ⟨h0, h1⟩ ⟨s', t'⟩ ⟨h0', h1'⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have hs : s = s' := by
    refine mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos ?_ ?_
      (congrArg (fun v : S2 => (v : V3) 0) e₂))
    · exact ⟨mul_nonneg Real.pi_nonneg h0.1, mul_le_of_le_one_right Real.pi_nonneg h1.1⟩
    · exact ⟨mul_nonneg Real.pi_nonneg h0'.1, mul_le_of_le_one_right Real.pi_nonneg h1'.1⟩
  have ht : t - 1 / 2 = t' - 1 / 2 :=
    Real.injOn_sin (sub_mem h0.2 h1.2) (sub_mem h0'.2 h1'.2) ((div_left_inj' two_ne_zero).1 e₁)
  exact Prod.ext hs (by linarith)

private theorem hasDerivAt_time (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t - 1 / 2) / 2) (Real.cos (t - 1 / 2) / 2) t := by
  have h := ((hasDerivAt_id t).sub_const (1 / 2)).sin.div_const 2
  rwa [mul_one] at h

private theorem cos_time_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < Real.cos (t - 1 / 2) / 2 :=
  half_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)

private theorem eq_zero_of_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ →L[ℝ] E} (hA : A ≠ 0) {a : ℝ} (h : A a = 0) : a = 0 := by
  refine by_contra fun ha => hA (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 ?_).resolve_left ha))
  rw [← map_smul, smul_eq_mul, mul_one, h]

private theorem injective_mfderiv_strip {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) strip p) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => Real.sin (p.2 - 1 / 2) / 2) p
      ((ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (p.2 - 1 / 2) / 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ) :=
    ((hasDerivAt_time p.2).hasFDerivAt.comp p hasFDerivAt_snd).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ => arc p.1) p
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) arc p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ)) :=
    (contMDiff_arc.mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt.comp p
      hasFDerivAt_fst.hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) strip p = _ from (h2.prodMk h3).mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 hv
  exact Prod.ext (eq_zero_of_apply (mfderiv_arc_ne_zero p.1) hv₂)
    ((mul_eq_zero.1 (show v.2 * (Real.cos (p.2 - 1 / 2) / 2) = 0 from hv₁)).resolve_right
      (cos_time_pos hp.1.2 hp.2.2).ne')

/-- The direction of the first axis in the balls of a neck. -/
private noncomputable def axisPole (k : Bool) : S2 := arc (bif k then 0 else 1)

private theorem coe_axisPole (k : Bool) (t : ℝ) : t • (axisPole k : V3) = axis k t := by
  ext m
  cases k <;> fin_cases m <;> simp [axisPole, arc, axis]

private theorem mfderiv_axis_ne_zero (k : Bool) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (axis k) s ≠ 0 := by
  have h : HasDerivAt (axis k) (axisPole k : V3) s := by
    simpa [coe_axisPole] using (hasDerivAt_id s).smul_const (axisPole k : V3)
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  intro h0
  refine ne_zero_of_mem_unit_sphere (axisPole k) ?_
  have h1 : (1 : ℝ) • (axisPole k : V3) = 0 := congrArg (fun f : ℝ →L[ℝ] V3 => f 1) h0
  rwa [one_smul] at h1

/-- A line in a neck, in its direction or against it. -/
private noncomputable def line (k : Bool) (t : ℝ) : ℝ × S2 := (bif k then t else -t, axisPole k)

private theorem contMDiff_line (k : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (line k) := by
  refine ContMDiff.prodMk (ContDiff.contMDiff ?_) contMDiff_const
  cases k
  exacts [contDiff_neg, contDiff_id]

private theorem mfderiv_line_ne_zero (k : Bool) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) (line k) s ≠ 0 := by
  intro h
  have h1 := ((contMDiff_line k).mdifferentiableAt (x := s) (by simp)).hasMFDerivAt
  rw [h] at h1
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst ∘ line k) s = (0 : ℝ →L[ℝ] ℝ) :=
    ((hasMFDerivAt_fst (line k s)).comp s h1).mfderiv.trans (ContinuousLinearMap.comp_zero _)
  rw [mfderiv_eq_fderiv] at h2
  have h3 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h2
  cases k
  · have h4 : HasDerivAt (Prod.fst ∘ line false) (-1) s := hasDerivAt_neg s
    simp [h4.hasFDerivAt.fderiv] at h3
  · have h4 : HasDerivAt (Prod.fst ∘ line true) 1 s := hasDerivAt_id s
    simp [h4.hasFDerivAt.fderiv] at h3

private theorem line_mem (k : Bool) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (line k t).1 ∈ Ioo (-1 : ℝ) 1 := by
  cases k
  exacts [⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩, ht]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M] [TopologicalSpace N]
  [ChartedSpace V3 N] {l l' : ℕ} {ι : Type*} {i : N → M} {G : ι → ℝ × S2 → N}
  {b : ι → Bool → V3 → M} {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}

/-- The old link runs through a ball along the first axis. -/
private theorem IsLinkNecks.runsAlong_axis (h : IsLinkNecks i G b L L') (j : ι) (k : Bool) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : L.RunsAlong (fun s => b j k (axis k s)) s := by
  have hb : ∀ t ∈ Ioo (-1 : ℝ) 1, axis k t ∈ ball (0 : V3) 1 := fun t ht => by
    rw [← coe_axisPole, mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one]
    exact abs_lt.2 ht
  refine Knot.Link.RunsAlong.of_isPreconnected isOpen_Ioo isPreconnected_Ioo (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_) (by norm_num) hs (h.runsAlong_ball j k)
  · exact ((h.isLocalDiffeomorphAt_ball j k _ (hb t ht)).contMDiffAt.comp t
      (contMDiff_axis k).contMDiffAt).contMDiffWithinAt
  · exact Knot.Link.mfderiv_comp_ne_zero (h.isLocalDiffeomorphAt_ball j k _ (hb t ht))
      ((contMDiff_axis k).mdifferentiableAt (by simp)) (mfderiv_axis_ne_zero k t)
  · refine (h.ball_mem_link j k _ (hb t ht)).2 ?_
    simp [axis]

private theorem IsNecks.contMDiffAt_line (h : IsNecks i G b) (j : ι) (k : Bool) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (G j ∘ line k) t :=
  (h.isLocalDiffeomorphAt_neck j _ (line_mem k ht)).contMDiffAt.comp t
    (contMDiff_line k).contMDiffAt

private theorem IsLinkNecks.line_mem_carrier (h : IsLinkNecks i G b L L') (j : ι) (k : Bool) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : (G j ∘ line k) t ∈ L'.carrier := by
  refine (h.neck_mem_carrier_iff (line_mem k ht) _).2 ?_
  cases k <;> simp [axisPole, arc]

/-- **The new link runs through a neck twice**, along the first axis and against it. -/
private theorem IsLinkNecks.runsAlong_line (h : IsLinkNecks i G b L L') (j : ι) (k : Bool) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : L'.RunsAlong (G j ∘ line k) s := by
  have hL : ∀ t ∈ Ioo (-1 : ℝ) 1, (G j ∘ line k) t ∈ L'.carrier := fun t => h.line_mem_carrier j k
  refine Knot.Link.RunsAlong.of_isPreconnected isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (h.contMDiffAt_line j k ht).contMDiffWithinAt) (fun t ht => ?_) hL (s := 1 / 2)
    (by norm_num) hs ?_
  · exact Knot.Link.mfderiv_comp_ne_zero (h.isLocalDiffeomorphAt_neck j _ (line_mem k ht))
      ((contMDiff_line k).mdifferentiableAt (by simp)) (mfderiv_line_ne_zero k t)
  · have hm : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    refine Knot.Link.RunsAlong.of_comp ((h.runsAlong_axis j k hm).congr ?_)
      (h.contMDiffAt_line j k hm)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hm) hL) fun c u hu => h.runsAlong c u ?_
    · filter_upwards [Ioo_mem_nhds (half_pos one_pos) (half_lt_self one_pos)] with t ht
      have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have h0 : (line k t).1 ≠ 0 := by
        cases k
        exacts [neg_ne_zero.2 ht.1.ne', ht.1.ne']
      refine (h.apply_neck j _ (line_mem k ht') h0 (axisPole k)).trans ?_
      rw [← coe_axisPole]
      cases k <;> simp [line, ht.1.not_gt, ht.1, abs_of_pos]
    · rw [hu, comp_apply, h.notMem_middles (line_mem k hm)]
      cases k <;> norm_num [line]

/-- A connected part of a link belongs to one component. -/
private theorem exists_subset_range [T2Space N] {A : Set N} (hA : IsPreconnected A)
    (hAL : A ⊆ L'.carrier) {x : N} (hx : x ∈ A) : ∃ c, A ⊆ range (L' c) := by
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hAL hx)
  refine ⟨c, fun y hy => ?_⟩
  obtain ⟨c', hc'⟩ := mem_iUnion.1 (hAL hy)
  obtain rfl : c = c' := eq_of_isPreconnected (f := id) hA
    (fun c => (L'.isCompact_range c).isClosed) hAL (fun c c' x _ h h' => L'.eq_of_mem_range h h')
    ⟨x, hx, hc⟩ ⟨y, hy, hc'⟩
  exact hc'

/-- **Two components become one**: if one neck joins two components of a link, the new link runs
through the neck twice in one component. -/
private theorem IsLinkNecks.exists_line_mem_range {G : Unit → ℝ × S2 → N} {b : Unit → Bool → V3 → M}
    (h : IsLinkNecks i G b L L')
    (hne : ∀ a, b () true 0 ∈ range (L a) → b () false 0 ∉ range (L a)) :
    ∃ c, ∀ k, ∀ s ∈ Ioo (-1 : ℝ) 1, G () (line k s) ∈ range (L' c) := by
  have := L'.t2Space
  obtain ⟨a, s₀, hs₀⟩ := mem_iUnion.1 ((h.ball_mem_link () true 0 (mem_ball_self one_pos)).2
    ⟨rfl, rfl⟩)
  obtain ⟨f, hf, hfi⟩ := h.exists_inverse ⟨G () (0, arc 0)⟩
  let A : Set M := L a '' Ioo s₀ (s₀ + 2 * π)
  have hAc : A ⊆ (centres b)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨⟨⟨⟩, k⟩, e⟩
    cases k
    · exact hne a ⟨s₀, hs₀⟩ ⟨u, e.symm⟩
    · obtain ⟨-, m, hm⟩ := L.injective (e.symm.trans hs₀.symm)
      have hπ := Real.two_pi_pos
      have h0 : 0 < m * (2 * π) := hm ▸ sub_pos.2 hu.1
      have h1 : m * (2 * π) < 1 * (2 * π) := by linarith [hu.2]
      have h0' : 0 < m := by exact_mod_cast pos_of_mul_pos_left h0 hπ.le
      have h1' : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hπ.le
      omega
  have hA : IsPreconnected (f '' A) := (isPreconnected_Ioo.image _
    (L.contMDiff a).continuous.continuousOn).image _ fun x hx =>
      (hf x (hAc hx)).1.contMDiffAt.continuousAt.continuousWithinAt
  have hE : ∀ k, IsPreconnected ((G () ∘ line k) '' Ioo (-1 : ℝ) 1) := fun k =>
    isPreconnected_Ioo.image _ fun t ht =>
      (h.contMDiffAt_line () k ht).continuousAt.continuousWithinAt
  have key : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → G () (line (decide (0 < t)) t) ∈ f '' A := by
    intro t ht h0
    have hb : axis true t ∈ ball (0 : V3) 1 := by
      rw [← coe_axisPole, mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one]
      exact abs_lt.2 ht
    have hm : (line (decide (0 < t)) t).1 ≠ 0 := by
      cases decide (0 < t)
      exacts [neg_ne_zero.2 h0, h0]
    have hi : i (G () (line (decide (0 < t)) t)) = b () true (axis true t) := by
      refine (h.apply_neck () _ (line_mem _ ht) hm _).trans ?_
      rcases h0.lt_or_gt with h0 | h0
      · have e : -t • (axisPole false : V3) = axis true t := by
          rw [neg_smul, coe_axisPole]
          ext m
          fin_cases m <;> simp [axis]
        simp [line, h0.not_gt, h0, abs_of_neg, ← e]
      · simp [line, h0, abs_of_pos, coe_axisPole]
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 ((h.ball_mem_link () true _ hb).2 (by simp [axis]))
    obtain rfl : a = c := L.eq_of_mem_range ⟨s₀, hs₀⟩ (h.centre_mem_range hb ⟨u, hu⟩)
    obtain ⟨v, hv, huv⟩ := (L.periodic a).exists_mem_Ico Real.two_pi_pos u s₀
    refine ⟨b () true (axis true t), ⟨v, ⟨hv.1.lt_of_ne fun e => ?_, hv.2⟩, huv.symm.trans hu⟩, ?_⟩
    · subst e
      have e' := (h.eq_of_ball_eq () () true true _ hb 0 (mem_ball_self one_pos)
        ((hu.symm.trans huv).trans hs₀)).2.2
      rw [← coe_axisPole] at e'
      exact (smul_ne_zero h0 (ne_zero_of_mem_unit_sphere _)) e'
    · rw [← hi]
      exact ((hfi _ fun h' => hm ((h.notMem_middles (line_mem _ ht)).1 h')).2)
  have hAL : f '' A ⊆ L'.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    refine (h.mem_carrier_iff (hf x (hAc hx)).2.1).2 ?_
    rw [(hf x (hAc hx)).2.2]
    exact mem_iUnion.2 ⟨a, image_subset_range _ _ hx⟩
  obtain ⟨c, hc⟩ := exists_subset_range hA hAL (key (1 / 2) (by norm_num) (by norm_num))
  refine ⟨c, fun k s hs => ?_⟩
  have hEL : (G () ∘ line k) '' Ioo (-1 : ℝ) 1 ⊆ L'.carrier := by
    rintro _ ⟨t, ht, rfl⟩
    exact h.line_mem_carrier () k ht
  obtain ⟨c', hc'⟩ := exists_subset_range (hE k) hEL (mem_image_of_mem _ hs)
  obtain ⟨t, ht, h0, rfl⟩ : ∃ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 ∧ decide (0 < t) = k := by
    cases k
    exacts [⟨-(1 / 2), by norm_num⟩, ⟨1 / 2, by norm_num⟩]
  obtain rfl : c = c' := L'.eq_of_mem_range (hc (key t ht h0)) (hc' (mem_image_of_mem _ ht))
  exact hc' (mem_image_of_mem _ hs)

private theorem eq_inv_smul_of_comp {A : ℝ →L[ℝ] V3} {B : ℝ × ℝ →L[ℝ] V3} {r : ℝ} {v : ℝ × ℝ}
    (hr : r ≠ 0) (h : A.comp (ContinuousLinearMap.toSpanSingleton ℝ r) =
      B.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) : A 1 = r⁻¹ • B v := by
  have h1 := congrArg (fun f : ℝ →L[ℝ] V3 => f 1) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    at h1
  rw [← h1, ← map_smul, smul_eq_mul, inv_mul_cancel₀ hr]

/-- The velocity of a link at a point of a curve that runs along it. -/
private theorem exists_velocity {L' : Knot.Link (𝓡 3) N l'} {β : ℝ × ℝ → N} {p v : ℝ × ℝ} {τ u : ℝ}
    {c : Fin l'} (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) β p) {γ : ℝ → ℝ × ℝ}
    (hγ : HasDerivAt γ v τ) (hp : γ τ = p) (h : L'.RunsAlong (β ∘ γ) τ) (hu : L' c u = β p) :
    ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' c) u (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) β p v := by
  subst hp
  obtain ⟨a, φ, hφ, hφL⟩ := h
  obtain ⟨rfl, m, hm⟩ := L'.injective (hu.trans hφL.self_of_nhds)
  have hψ : HasDerivAt (fun x => φ x + m * (2 * π)) (deriv φ τ) τ :=
    (differentiableAt_of_deriv_ne_zero hφ.ne').hasDerivAt.add_const _
  have hu' : φ τ + m * (2 * π) = u := by linarith
  have hev : β ∘ γ =ᶠ[𝓝 τ] L' c ∘ fun x => φ x + m * (2 * π) := by
    filter_upwards [hφL] with x hx
    rw [hx, comp_apply, (L'.periodic c).int_mul m]
  have h₁ := (hβ.hasMFDerivAt.comp τ hγ.hasFDerivAt.hasMFDerivAt).mfderiv
  have hL := (L'.contMDiff c).mdifferentiableAt (x := φ τ + m * (2 * π)) (by simp)
  have h₂ := (hL.hasMFDerivAt.comp τ hψ.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [hev.mfderiv_eq, h₂] at h₁
  subst hu'
  exact ⟨_, inv_pos.2 hφ, eq_inv_smul_of_comp hφ.ne' h₁⟩

/-- **The joined link runs through the handle along two opposite edges of a band**, in opposite
directions and in one component: the two components have become one.  The belt sphere of the handle
cuts the band in the middle. -/
theorem JoinsComponents.Through.exists_isOrientedBand [T2Space M] [IsManifold (𝓡 3) ∞ M] [T2Space N]
    [IsManifold (𝓡 3) ∞ N] {l : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) N} {L : Knot.Link (𝓡 3) M (l + 1)} {L' : Knot.Link (𝓡 3) N l}
    {S : Manifold.FramedSphere.Embedding o 0 3} {B : Set N}
    (h : JoinsComponents.Through S i B L o' L') :
    ∃ β : ℝ × ℝ → N, Published3.IsOrientedBand β L' ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, β p ∈ B ↔ p.2 = 1 / 2) ∧
        ∃ c, ∀ t, β (0, t) ∈ range (L' c) ∧ β (1, t) ∈ range (L' c) := by
  obtain ⟨G', b', -, hne', hcore'⟩ := h.exists_isOrientedNecks
  obtain ⟨hS, hB, hil, hii, hio, him, hcar, hdir⟩ := h
  have hU : ⋃ _ : Unit, B = B := iUnion_const B
  obtain ⟨G, b, h, hm, hb⟩ := exists_isLinkNecks_of_isBeltSphere (ι := Unit)
    (S := fun _ => S) (B := fun _ => B) (fun _ => ⟨hS, hB⟩)
    (fun j j' h => (h (Subsingleton.elim j j')).elim) (fun x hx => hil ⟨x, hU ▸ hx⟩)
    (by rwa [hU]) (by rw [hU, him, iUnion_const]) (by rwa [hU]) (by rwa [hU])
  have hcore : S.core = range fun k => b () k 0 := by
    rw [← centres_unit, ← compl_inj_iff, ← h.image, hm, hU, him]
  have hne : ∀ a, b () true 0 ∈ range (L a) → b () false 0 ∉ range (L a) := fun a ha ha' => by
    have hc : S.core ⊆ range (L a) := by
      rw [hcore]
      rintro _ ⟨_ | _, rfl⟩
      exacts [ha', ha]
    exact hne' a (hc (hcore' ▸ mem_range_self true)) (hc (hcore' ▸ mem_range_self false))
  have hG := fun p => h.isLocalDiffeomorphAt_neck () _ (strip_mem p)
  have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (G () ∘ strip) := fun p =>
    (hG p).contMDiffAt.comp p contMDiff_strip.contMDiffAt
  have hmem : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, (G () ∘ strip) p ∈ L'.carrier ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro p hp
    refine (h.neck_mem_carrier_iff (strip_mem p) _).trans ⟨fun ⟨h1, _⟩ => ?_, ?_⟩
    · by_contra! h0
      exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hp.1.1.lt_of_ne h0.1.symm))
        (mul_lt_of_lt_one_right Real.pi_pos (hp.2.1.lt_of_ne h0.2))).ne' h1
    · rintro (h1 | h1) <;> simp [arc, h1]
  refine ⟨G () ∘ strip, ⟨hβ, fun p hp q hq e => injOn_strip hp hq
    (h.eq_of_neck_eq () () _ _ (strip_mem p) (strip_mem q) e).2, fun p hp => ?_, hmem,
    fun p hp c u hu => ?_⟩, fun p hp => ?_, ?_⟩
  · rw [mfderiv_comp p ((hG p).mdifferentiableAt (by simp))
      (contMDiff_strip.mdifferentiableAt (by simp))]
    exact ((hG p).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_mfderiv_strip hp)
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G () ∘ strip) p := hβ.mdifferentiableAt (by simp)
    obtain ⟨s, t⟩ := p
    have ht := cos_time_pos hp.1.2 hp.2.2
    obtain rfl | rfl : s = 0 ∨ s = 1 := (hmem _ hp).1 (hu ▸ mem_iUnion.2 ⟨c, u, rfl⟩)
    · have hγ : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) (0, 1) t :=
        (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)
      have hr : L'.RunsAlong ((G () ∘ strip) ∘ fun τ => (0, τ)) t :=
        Knot.Link.RunsAlong.comp_of_deriv_pos (γ := G () ∘ line true)
          (σ := fun τ => Real.sin (τ - 1 / 2) / 2) (h.runsAlong_line () true (strip_mem (0, t)))
          (by rwa [(hasDerivAt_time t).deriv])
      obtain ⟨r, hr, e⟩ := exists_velocity hd hγ rfl hr hu
      exact ⟨r, fun _ => hr, fun h => (zero_ne_one h).elim, e⟩
    · have hγ : HasDerivAt (fun τ : ℝ => ((1 : ℝ), -τ)) (0, -1) (-t) :=
        (hasDerivAt_const _ 1).prodMk (hasDerivAt_neg _)
      have hσ : HasDerivAt (fun τ : ℝ => -(Real.sin (-τ - 1 / 2) / 2)) (Real.cos (t - 1 / 2) / 2)
          (-t) := by
        have h1 := (hasDerivAt_time (- -t)).comp (-t) (hasDerivAt_neg (-t))
        rw [neg_neg, mul_neg_one] at h1
        exact h1.neg.congr_deriv (neg_neg _)
      have hr : L'.RunsAlong ((G () ∘ strip) ∘ fun τ => (1, -τ)) (-t) := by
        have h1 := Knot.Link.RunsAlong.comp_of_deriv_pos (γ := G () ∘ line false)
          (σ := fun τ => -(Real.sin (-τ - 1 / 2) / 2)) (s := -t)
          (h.runsAlong_line () false (by
            rw [neg_neg]
            exact line_mem false (strip_mem (1, t)))) (by rwa [hσ.deriv])
        refine h1.congr (Eventually.of_forall fun τ => ?_)
        simp [strip, line, axisPole]
      obtain ⟨r, hr, e⟩ := exists_velocity hd hγ (by rw [neg_neg]) hr hu
      refine ⟨-r, fun h => (one_ne_zero h).elim, fun _ => neg_neg_iff_pos.2 hr, e.trans ?_⟩
      rw [show ((0, -1) : ℝ × ℝ) = -(0, 1) by simp]
      exact ((congrArg (r • ·) (map_neg _ _)).trans (smul_neg r _)).trans (neg_smul r _).symm
  · rw [← hU, ← hm]
    refine (h.notMem_middles (strip_mem p)).trans ⟨fun h1 => ?_, fun h1 => by simp [strip, h1]⟩
    have h2 := Real.injOn_sin (sub_mem hp.1.2 hp.2.2)
      ⟨neg_nonpos.2 Real.pi_div_two_pos.le, Real.pi_div_two_pos.le⟩
      (((div_eq_zero_iff.1 h1).resolve_right two_ne_zero).trans Real.sin_zero.symm)
    linarith
  · obtain ⟨c, hc⟩ := h.exists_line_mem_range hne
    refine ⟨c, fun t => ⟨?_, ?_⟩⟩
    · exact hc true _ (strip_mem (0, t))
    · have h1 := hc false (-(strip (1, t)).1) (line_mem false (strip_mem (1, t)))
      rwa [line, cond_false, neg_neg] at h1

end FurtherNotions.KnotFloer
