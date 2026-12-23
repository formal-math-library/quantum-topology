/-
Collapses of a collar in a chart as moving maps that readings can be followed by.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading
import Canon.Lemmas.Lasagna.GlTwo.Insert.CollarFlow
import Canon.Lemmas.Lasagna.GlTwo.Reading.Push

/-!
# Pushing readings across a collar

The flow into a collapse, read in a chart of the ball, moves the points of a collar towards a
sphere.  If it keeps the region of a diagram and the surface crosses that sphere, a reading that is
as submersive over the collar as the sphere of the ball allows can be followed by it.

## Main definitions and results

* `FlowData.chartPush`: the moving map.
* `FlowData.IsCollarChart`: the conditions on the chart.
* `FlowData.IsCollarChart.isPushable`: readings can be followed by it.
* `ConeSetup.exists_coneMap_mem`: far out and far down a cone map is near the image of the pole.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

namespace FlowData

variable (d : FlowData) (e : OpenPartialHomeomorph E4 E4)

open Classical in
/-- The flow in the chart, on the collar; elsewhere nothing moves. -/
def chartPush (x : ℝ × E4) : E4 :=
  if x.2 ∈ e.target ∧ ‖e.symm x.2‖ < 1 + 2 * d.width then e (d.map (x.1, e.symm x.2)) else x.2

/-- The chart suits the flow and the diagram. -/
structure IsCollarChart (D : Lasagna.Diagram L T) : Prop where
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ e e.source
  /-- So is its inverse. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ e.symm e.target
  /-- It is defined on the collar. -/
  mem_source : closedBall 0 (1 + 2 * d.width) ⊆ e.source
  /-- Only points of the unit sphere go to the outer sphere. -/
  sphere : ∀ y, ‖y‖ ≤ 1 + d.width → ‖e y‖ = 1 → ‖y‖ = 1
  /-- The flow keeps the region. -/
  region : ∀ s y, d.inner ≤ ‖y‖ → ‖y‖ ≤ 1 + d.width → e y ∈ diagramRegion D →
    e (d.map (s, y)) ∈ diagramRegion D
  /-- The surface crosses the image of the unit sphere. -/
  cross : ∀ u, ‖u‖ = 1 → e u ∈ D.surface.carrier → ∀ U g,
    IsSurfaceEquation D.surface (diagramRegion D) U g → e u ∈ U → ∀ z, ∃ w,
      fderiv ℝ g (e u) w = z ∧ ⟪u, fderiv ℝ e.symm (e u) w⟫ = 0 ∧ (‖e u‖ = 1 → ⟪e u, w⟫ = 0)

theorem norm_map_lt {s : ℝ} {y : E4} (hy : ‖y‖ < 1 + 2 * d.width) :
    ‖d.map (s, y)‖ < 1 + 2 * d.width := by
  rw [d.norm_map]
  exact (d.profile_le_max s _).trans_lt (max_lt (by linarith [d.width_pos]) hy)

/-- Off the image of the part that moves it moves nothing. -/
theorem chartPush_of_notMem {s : ℝ} {x : E4}
    (hx : x ∉ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)) : d.chartPush e (s, x) = x := by
  rw [chartPush]
  split_ifs with hc
  · have hfix : d.map (s, e.symm x) = e.symm x := by
      rcases lt_or_ge ‖e.symm x‖ d.inner with h1 | h1
      · exact d.map_of_le h1.le
      · refine d.map_of_far (not_lt.1 fun h2 => hx ⟨e.symm x, ⟨mem_closedBall_zero_iff.2 h2.le,
          fun h3 => absurd (mem_ball_zero_iff.1 h3) (not_lt.2 h1)⟩, e.right_inv hc.1⟩)
    exact (congrArg e hfix).trans (e.right_inv hc.1)
  · rfl

namespace IsCollarChart

variable {d e} {D : Lasagna.Diagram L T} (h : d.IsCollarChart e D)
include h

/-- On the collar it is the flow in the chart. -/
theorem chartPush_apply (s : ℝ) {y : E4} (hy : ‖y‖ < 1 + 2 * d.width) :
    d.chartPush e (s, e y) = e (d.map (s, y)) := by
  have hs : y ∈ e.source := h.mem_source (mem_closedBall_zero_iff.2 hy.le)
  rw [chartPush, if_pos]
  · simp only [e.left_inv hs]
  · exact ⟨e.map_source hs, by simp only [e.left_inv hs]; exact hy⟩

theorem isClosed_moved : IsClosed (e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)) :=
  ((((isCompact_closedBall (0 : E4) _).diff isOpen_ball).image_of_continuousOn
    (e.continuousOn.mono (sdiff_subset.trans ((closedBall_subset_closedBall
      (by linarith [d.width_pos])).trans h.mem_source))))).isClosed

theorem eventuallyEq_of_notMem {s : ℝ} {x : E4}
    (hx : x ∉ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)) :
    (fun y => d.chartPush e (s, y)) =ᶠ[𝓝 x] id :=
  eventually_of_mem (h.isClosed_moved.isOpen_compl.mem_nhds hx) fun _ hy => chartPush_of_notMem d e hy

theorem contDiff_chartPush : ContDiff ℝ ∞ (d.chartPush e) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x.2 ∈ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)
  · obtain ⟨y, ⟨hy, -⟩, hxy⟩ := hx
    have hy' : ‖y‖ < 1 + 2 * d.width := by
      linarith [mem_closedBall_zero_iff.1 hy, d.width_pos]
    have hs : y ∈ e.source := h.mem_source (mem_closedBall_zero_iff.2 hy'.le)
    have ht : x.2 ∈ e.target := hxy ▸ e.map_source hs
    have hsy : e.symm x.2 = y := by rw [← hxy, e.left_inv hs]
    have hi : ContDiffAt ℝ ∞ (fun z : ℝ × E4 => e.symm z.2) x :=
      (h.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds ht)).comp x contDiffAt_snd
    have hg : ContDiffAt ℝ ∞ e (d.map (x.1, e.symm x.2)) :=
      h.contDiffOn.contDiffAt (e.open_source.mem_nhds (h.mem_source
        (mem_closedBall_zero_iff.2 (d.norm_map_lt (s := x.1) (hsy.symm ▸ hy')).le)))
    refine (hg.comp x (f := fun z : ℝ × E4 => d.map (z.1, e.symm z.2))
      (d.contDiff_map.contDiffAt.comp x (contDiffAt_fst.prodMk hi))).congr_of_eventuallyEq ?_
    filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds ht,
      hi.continuousAt.norm.eventually_lt_const (hsy.symm ▸ hy')] with z hz hz'
    exact if_pos ⟨hz, hz'⟩
  · exact contDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
      ((h.isClosed_moved.isOpen_compl.preimage continuous_snd).mem_nhds hx) fun z hz =>
        chartPush_of_notMem d e (s := z.1) hz)

theorem chartPush_of_norm_eq_one (s : ℝ) {x : E4} (hx : ‖x‖ = 1) : d.chartPush e (s, x) = x := by
  by_cases hm : x ∈ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)
  · obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hm
    have hy1 := h.sphere y (mem_closedBall_zero_iff.1 hy) hx
    rw [h.chartPush_apply s (by linarith [d.width_pos]), d.map_of_norm_eq_one hy1]
  · exact chartPush_of_notMem d e hm

theorem chartPush_mem {s : ℝ} {x : E4} (hx : x ∈ diagramRegion D) :
    d.chartPush e (s, x) ∈ diagramRegion D := by
  by_cases hm : x ∈ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)
  · obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hm
    have hy1 := mem_closedBall_zero_iff.1 hy
    rw [h.chartPush_apply s (by linarith [d.width_pos])]
    exact h.region s y (not_lt.1 fun h' => hy' (mem_ball_zero_iff.2 h')) hy1 hx
  · rwa [chartPush_of_notMem d e hm]

/-- **A reading can be followed by the flow.** -/
theorem isPushable (Ψ : Reading ℝ D) (hdom : ∀ q, (∀ i, q.2 ≠ Ψ.centre i q.1) → q ∈ Ψ.dom)
    (hball : ∀ p i z, dist z (Ψ.centre i p) < Ψ.eta p → (p, z) ∈ Ψ.dom →
      Ψ.toFun (p, z) ∉ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner))
    (htop : ∀ p z, 0 ≤ z.2 → (p, z) ∈ Ψ.dom → ‖Ψ.toFun (p, z)‖ = 1)
    (hpole : ∀ p, Ψ.output p Pole.pole ∉ T.carrier)
    (hfar : ∀ p₀, ∀ W ∈ 𝓝 (Ψ.output p₀ Pole.pole : E4), ∃ U ∈ 𝓝 p₀, ∃ R, ∀ p ∈ U, ∀ z,
      R ≤ ‖z.1‖ ∨ z.2 ≤ -R → Ψ.toFun (p, z) ∈ W)
    (hsub : ∀ q ∈ Ψ.dom, Ψ.toFun q ∈ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner) →
      ∀ w : E4, (‖Ψ.toFun q‖ = 1 → ⟪Ψ.toFun q, w⟫ = 0) →
        ∃ v : R3 × ℝ, fderiv ℝ Ψ.toFun q (0, v) = w) :
    Ψ.IsPushable (d.chartPush e) where
  mem_dom := hdom
  contDiffAt _ _ := h.contDiff_chartPush.contDiffAt
  mem_region q hq := h.chartPush_mem (Ψ.mem_region' q hq)
  fix_ball p i z hd hq := chartPush_of_notMem d e (hball p i z hd hq)
  fix_top p z hz hq := h.chartPush_of_norm_eq_one p (htop p z hz hq)
  miss_far p₀ := by
    set y₀ : E4 := (Ψ.output p₀ Pole.pole : E4)
    have hs : IsOpen (d.chartPush e ⁻¹' D.surface.carrierᶜ) :=
      (Surface.isCompact_points D.surface).isClosed.isOpen_compl.preimage
        h.contDiff_chartPush.continuous
    have hmem : (p₀, y₀) ∈ d.chartPush e ⁻¹' D.surface.carrierᶜ := by
      show d.chartPush e (p₀, y₀) ∉ D.surface.carrier
      rw [h.chartPush_of_norm_eq_one p₀ (mem_sphere_zero_iff_norm.1 (Ψ.output p₀ Pole.pole).2)]
      exact fun hc => hpole p₀ ((coe_mem_carrier_iff D _).1 hc)
    obtain ⟨U₁, hU₁, W, hW, hsub'⟩ := mem_nhds_prod_iff.1 (hs.mem_nhds hmem)
    obtain ⟨U₂, hU₂, R, hR⟩ := hfar p₀ W hW
    exact ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, R, fun p hp z _ hz =>
      hsub' (a := (p, Ψ.toFun (p, z))) ⟨hp.1, hR p hp.2 z hz⟩⟩
  transversal q hq hS := by
    by_cases hm : Ψ.toFun q ∈ e '' (closedBall 0 (1 + d.width) \ ball 0 d.inner)
    · refine Or.inr fun U g hg hU z => ?_
      have hm' := hm
      obtain ⟨y, ⟨hy, hyi⟩, hxy⟩ := hm'
      have hy1 : ‖y‖ < 1 + 2 * d.width := by
        linarith [mem_closedBall_zero_iff.1 hy, d.width_pos]
      have hy0 : y ≠ 0 := fun h0 => hyi (h0 ▸ mem_ball_self d.inner_pos)
      have hys : y ∈ e.source := h.mem_source (mem_closedBall_zero_iff.2 hy1.le)
      set m := d.map (q.1, y)
      have hms : m ∈ e.source :=
        h.mem_source (mem_closedBall_zero_iff.2 (d.norm_map_lt (s := q.1) hy1).le)
      have hQ : d.chartPush e (q.1, Ψ.toFun q) = e m := by rw [← hxy, h.chartPush_apply q.1 hy1]
      rw [hQ] at hS hU ⊢
      -- a preimage of the equation's target that is tangent where it has to be
      obtain ⟨w, hwz, hwm, hwo⟩ : ∃ w, fderiv ℝ g (e m) w = z ∧
          (‖m‖ = 1 → ⟪m, fderiv ℝ e.symm (e m) w⟫ = 0) ∧
          (‖m‖ = 1 → ‖e m‖ = 1 → ⟪e m, w⟫ = 0) := by
        by_cases h1 : ‖m‖ = 1
        · obtain ⟨w, a, b, c⟩ := h.cross m h1 hS U g hg hU z
          exact ⟨w, a, fun _ => b, fun _ => c⟩
        · obtain ⟨w, hw⟩ := hg.surjective _ hU hS z
          exact ⟨w, hw, fun h' => absurd h' h1, fun h' => absurd h' h1⟩
      set η := fderiv ℝ e.symm (e m) w
      have hmy : ‖m‖ = 1 → ⟪y, η⟫ = 0 := fun h1 => by
        have h2 := hwm h1
        rw [show m = (d.profile q.1 ‖y‖ * ‖y‖⁻¹) • y from rfl, real_inner_smul_left, mul_eq_zero]
          at h2
        exact h2.resolve_left (mul_pos (d.profile_pos (norm_pos_iff.2 hy0))
          (inv_pos.2 (norm_pos_iff.2 hy0))).ne'
      obtain ⟨b, hb, hb'⟩ := d.exists_fderiv_map (s := q.1) (y := y) (u := η) hmy
      have he : ∀ {a : E4}, a ∈ e.source → HasFDerivAt e (fderiv ℝ e a) a := fun ha =>
        ((h.contDiffOn.contDiffAt (e.open_source.mem_nhds ha)).differentiableAt
          (by simp)).hasFDerivAt
      have hei : ∀ {a : E4}, a ∈ e.target → HasFDerivAt e.symm (fderiv ℝ e.symm a) a := fun ha =>
        ((h.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds ha)).differentiableAt
          (by simp)).hasFDerivAt
      have hei_e : fderiv ℝ e (m : E4) η = w := by
        have h1 := ((show HasFDerivAt e (fderiv ℝ e m) (e.symm (e m)) by
          rw [e.left_inv hms]; exact he hms).comp (e m) (hei (e.map_source hms))).unique
          ((hasFDerivAt_id (e m)).congr_of_eventuallyEq (eventually_of_mem
            (e.open_target.mem_nhds (e.map_source hms)) fun _ hx => e.right_inv hx))
        exact congrArg (fun A : E4 →L[ℝ] E4 => A w) h1
      obtain ⟨v, hv⟩ := hsub q hq hm (fderiv ℝ e y b) fun h1 => by
        have hy2 := h.sphere y (mem_closedBall_zero_iff.1 hy) (hxy ▸ h1)
        have hmy' : m = y := d.map_of_norm_eq_one hy2
        rw [hb' (hmy (hmy' ▸ hy2)) hy2]
        conv_lhs => rw [← hxy, ← hmy', hei_e]
        exact hwo (hmy' ▸ hy2) (hmy'.symm ▸ hxy ▸ h1)
      refine ⟨v, ?_⟩
      show fderiv ℝ g (e m) (fderiv ℝ (d.chartPush e) (q.1, Ψ.toFun q)
        (0, fderiv ℝ Ψ.toFun q (0, v))) = z
      rw [hv, ← hxy]
      have h2 : HasFDerivAt (fun x : E4 => d.map (q.1, x))
          (fderiv ℝ (fun x : E4 => d.map (q.1, x)) y) y :=
        (((d.contDiff_map.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
          y).hasFDerivAt
      have h3 := ((h.contDiff_chartPush.differentiable (by simp)) (q.1, e y)).hasFDerivAt.comp y
        ((hasFDerivAt_const q.1 y).prodMk (he hys))
      have h4 := h3.unique (((he hms).comp y h2).congr_of_eventuallyEq
        ((continuous_norm.continuousAt.eventually_lt_const hy1).mono fun a ha =>
          h.chartPush_apply q.1 ha))
      have h5 := congrArg (fun A : E4 →L[ℝ] E4 => A b) h4
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply] at h5
      rw [h5, hb, hei_e, hwz]
    · exact Or.inl (h.eventuallyEq_of_notMem hm)

end IsCollarChart

end FlowData

/-- Far out and far down a cone map is near the image of the pole. -/
theorem ConeSetup.exists_coneMap_mem {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D : Lasagna.Diagram L T} {F : BallFrame P D} {Tw : ι → Twist P} (X : ConeSetup F Tw) (p₀ : P)
    {W : Set E4} (hW : W ∈ 𝓝 (F.view.output p₀ Pole.pole : E4)) :
    ∃ U ∈ 𝓝 p₀, ∃ R, ∀ p ∈ U, ∀ z : R3 × ℝ, R ≤ ‖z.1‖ ∨ z.2 ≤ -R → X.coneMap (p, z) ∈ W := by
  set y₀ : E4 := (F.view.output p₀ Pole.pole : E4)
  have hmem : (p₀, y₀) ∈ (innerCollar F X.width)ᶜ := fun h => by
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 h
    exact (X.isWidth'.norm_lt hi).ne (mem_sphere_zero_iff_norm.1 (F.view.output p₀ Pole.pole).2)
  obtain ⟨U₁, hU₁, W₁, hW₁, hsub⟩ :=
    mem_nhds_prod_iff.1 (X.isWidth'.isClosed_innerCollar.isOpen_compl.mem_nhds hmem)
  obtain ⟨U₂, hU₂, R, hR⟩ := F.view.far' p₀ (W₁ ∩ W) (inter_mem hW₁ hW)
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, R, fun p hp z hz => ?_⟩
  rw [X.coneMap_of_notMem (q := (p, z))
    (hsub (a := (p, F.view.toFun (p, z))) ⟨hp.1, (hR p hp.2 z hz).1⟩)]
  exact (hR p hp.2 z hz).2

end Lasagna.GlTwo

end
