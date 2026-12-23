/-
Wall systems with one side are carried into each other.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Carried
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Normalise.TimeCut
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush

/-!
# Wall systems over one side

Two wall systems of one field with the same second wall and the same side, whose crossing times
near the surface are related as those of straight walls of rate one, are joined by the linear path
in crossing times, which carries the pieces.  In particular straight walls of rate one near the
surface are carried to built walls.

## Main definitions and results

* `HandleCalculus.Trisect.WallTriple.IsTimed φ W`: the relation near the surface.
* `HandleCalculus.Trisect.IsWallSystem.isCarried_of_side`: wall systems over one side.
* `HandleCalculus.Trisect.IsWallSystem.exists_isCarried_builtWalls`: built walls.
-/

noncomputable section

open Set Filter Function Canon IsFlowCut
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Near the surface the crossing time of the second wall is its value and twice that of the first
is the sum of those of the other two. -/
def WallTriple.IsTimed {M : Type*} [TopologicalSpace M] (φ : ℝ → M → M) (W : WallTriple M) : Prop :=
  ∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, crossTime φ W.right y = W.right y ∧
    2 * crossTime φ W.left y = crossTime φ W.top y + crossTime φ W.right y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- If a function is not negative where another is positive, so are their differentials at a
common zero. -/
theorem differential_nonneg_of_eventually {F G : M → ℝ} (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    (hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G) {x : M} (hFx : F x = 0) (hGx : G x = 0)
    (he : ∀ᶠ y in 𝓝 x, 0 < F y → 0 ≤ G y) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F x w) : 0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) G x w := by
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      HasDerivAt (fun s : ℝ => u (e.symm (e x + s • w))) (differential (𝓡 4) 𝓘(ℝ, ℝ) u x w) 0 := by
    intro u hu
    have h1 : HasFDerivAt (u ∘ e.symm) (fderiv ℝ (u ∘ e.symm) (e x)) (e x) :=
      (((contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
          (e.open_target.mem_nhds (e.map_source hxe))).differentiableAt (by simp)).hasFDerivAt
    have h2 : differential (𝓡 4) 𝓘(ℝ, ℝ) u x w = fderiv ℝ (u ∘ e.symm) (e x) w := by
      rw [differential, ((hu x).mdifferentiableAt (by simp)).mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    rw [h2]
    exact h1.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (e x))
      (by simp)
  have hline : Tendsto (fun s : ℝ => e.symm (e x + s • w)) (𝓝[>] 0) (𝓝 x) := by
    refine ((e.tendsto_symm hxe).comp ?_).mono_left nhdsWithin_le_nhds
    exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp))
  by_contra hcon
  have h0 : e.symm (e x + (0 : ℝ) • w) = x := by simp [e.left_inv hxe]
  have hFs := ((hasDerivAt_iff_tendsto_slope.1 (hd hF)).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun s (hs : 0 < s) => hs.ne')).eventually
      (eventually_gt_nhds hw)
  have hGs := ((hasDerivAt_iff_tendsto_slope.1 (hd hG)).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun s (hs : 0 < s) => hs.ne')).eventually
      (eventually_lt_nhds (not_le.1 hcon))
  obtain ⟨s, hFs, hGs, hes, hs⟩ :=
    (hFs.and (hGs.and ((hline.eventually he).and self_mem_nhdsWithin))).exists
  simp only [slope_def_field, h0, hFx, hGx, sub_zero] at hFs hGs
  have hs0 : (0 : ℝ) < s := hs
  exact (hes ((div_pos_iff_of_pos_right hs0).1 hFs)).not_gt ((div_neg_iff.1 hGs).resolve_left
    fun h => h.2.asymm hs0).1

/-- Where a cut has a constant positive rate its value is the multiple of the crossing time. -/
theorem eventually_crossTime_eq (hφ : IsFlowOf φ X) {u : M → ℝ} (hu : IsFlowCut X u) {k : ℝ}
    (hk : 0 < k) {x : M} (hux : u x = 0)
    (he : ∀ᶠ y in 𝓝 x, differential (𝓡 4) 𝓘(ℝ, ℝ) u y (X y) = k) :
    ∀ᶠ y in 𝓝 x, y ∈ crossed φ u ∧ k * crossTime φ u y = u y := by
  obtain ⟨V, hV, R, hR, hVR⟩ := eventually_prod_iff.1 <| (by
    have := (hφ.continuous.tendsto ((0 : ℝ), x))
    rw [hφ.map_zero, nhds_prod_eq] at this
    exact this.eventually he)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hV
  filter_upwards [hR, (hu.contMDiff.continuous.tendsto' x 0 hux).eventually
    (eventually_abs_sub_lt (0 : ℝ) (show (0 : ℝ) < k * δ by positivity))] with y hy hys
  rw [sub_zero] at hys
  set t₀ := -(u y / k) with ht₀
  have ht : |t₀| < δ := by
    rw [ht₀, abs_neg, abs_div, abs_of_pos hk, div_lt_iff₀ hk]; linarith
  have hd : ∀ s ∈ Icc (-|t₀|) |t₀|, HasDerivWithinAt (fun s => u (φ s y) - k * s) 0
      (Icc (-|t₀|) |t₀|) s := fun s hs => by
    refine ((((hφ.hasDerivAt_comp (hu.contMDiff.mdifferentiable (by simp)) y s)).sub
      ((hasDerivAt_id s).const_mul k)).congr_deriv ?_).hasDerivWithinAt
    rw [hVR (hball (by rw [dist_zero_right]; exact (abs_le.2 hs).trans_lt ht)) hy,
      mul_one, sub_self]
  have hconst : ∀ s ∈ Icc (-|t₀|) |t₀|, u (φ s y) - k * s = u (φ (-|t₀|) y) - k * -|t₀| :=
    constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousWithinAt) fun s hs =>
      (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have e1 := hconst t₀ ⟨neg_abs_le _, le_abs_self _⟩
  have e2 := hconst 0 ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩
  rw [hφ.map_zero] at e2
  have hkt : k * t₀ = -u y := by rw [ht₀]; field_simp
  have h0 : u (φ (-(u y / k)) y) = 0 := by rw [← ht₀]; linarith
  refine ⟨⟨_, h0⟩, ?_⟩
  rw [hu.crossTime_eq hφ h0]
  field_simp

/-- A function of rate one at a point of a cut which vanishes with the cut nearby has the
differential of the cut divided by its rate. -/
theorem differential_eq_div {a u : M → ℝ} (ha : IsFlowCut X a) {x : M} (hax : a x = 0)
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (hux : differential (𝓡 4) 𝓘(ℝ, ℝ) u x (X x) = 1)
    (he : ∀ᶠ z in 𝓝 x, a z = 0 → u z = 0) (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) u x v =
      differential (𝓡 4) 𝓘(ℝ, ℝ) a x v / differential (𝓡 4) 𝓘(ℝ, ℝ) a x (X x) := by
  have hp := ha.pos x hax
  have := differential_add_eq_zero_of_eq_neg ha.contMDiff (b := fun _ => (0 : ℝ)) contMDiff_const hu
    (he.mono fun z hz hz0 => by simp [hz hz0]) hax hp.ne'
    (v := v - (differential (𝓡 4) 𝓘(ℝ, ℝ) a x v / differential (𝓡 4) 𝓘(ℝ, ℝ) a x (X x)) • X x)
    (by simp only [map_sub, map_smul, smul_eq_mul]; field_simp; ring)
  have e0 : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x = 0 := mfderiv_const
  rw [e0, zero_apply, add_zero] at this
  simp only [map_sub, map_smul, smul_eq_mul, hux, mul_one] at this
  linarith

variable {W W' : WallTriple M}

namespace IsWallSystem

variable (h : IsWallSystem X φ W) (h' : IsWallSystem X φ W')
include h

/-- The first two walls of a wall system cross the same orbits. -/
theorem crossed_left_eq : crossed φ W.left = crossed φ W.right :=
  (crossed_eq_of_neg_iff h.toIsConvergentFlow h.cut_right h.cut_left fun p hp => by
    obtain ⟨i, hi⟩ := h.isLinearZero p hp
    rw [h.left_neg_iff p i hi, h.right_neg_iff p i hi]).1

/-- The sign of the difference of the first two crossing times is that of the first wall at the
crossing of the second. -/
theorem crossTime_sub_sign {x : M} (hx : x ∈ crossed φ W.right) :
    let z := φ (-crossTime φ W.right x) x
    (0 ≤ crossTime φ W.left x - crossTime φ W.right x ↔ 0 ≤ W.left z) ∧
      (crossTime φ W.left x - crossTime φ W.right x < 0 ↔ W.left z < 0) := by
  intro z
  obtain ⟨hz, e⟩ := h.cut_left.crossTime_flow h.isFlow (h.crossed_left_eq ▸ hx)
    (-crossTime φ W.right x)
  rw [sub_eq_add_neg, ← e]
  exact ⟨crossTime_nonneg_iff h.cut_left h.isFlow hz, crossTime_neg_iff h.cut_left h.isFlow hz⟩

/-- On the first wall the third crossing time has the sign opposite to that of the second. -/
theorem crossTime_top_sign {x : M} (hx : x ∈ crossed φ W.left) :
    (crossTime φ W.right x - crossTime φ W.left x < 0 →
      (x ∈ crossed φ W.top → 0 < crossTime φ W.top x - crossTime φ W.left x) ∧
      (x ∉ crossed φ W.top → ¬W.top x < 0)) ∧
    (0 < crossTime φ W.right x - crossTime φ W.left x →
      (x ∈ crossed φ W.top → crossTime φ W.top x - crossTime φ W.left x < 0) ∧
      (x ∉ crossed φ W.top → W.top x < 0)) := by
  set s := -crossTime φ W.left x
  have hz : W.left (φ s x) = 0 := apply_crossTime hx
  obtain ⟨hr, er⟩ := h.cut_right.crossTime_flow h.isFlow (h.crossed_left_eq ▸ hx) s
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · rw [sub_eq_add_neg, ← er, crossTime_neg_iff h.cut_right h.isFlow hr] at hlt
    have hc := h.top_pos_of_neg _ hz hlt
    refine ⟨fun hx' => ?_, fun hx' hn => hc.not_gt ((sign_of_notMem_crossed h.cut_top h.isFlow
      hx' s).2.2 hn)⟩
    obtain ⟨ht, et⟩ := h.cut_top.crossTime_flow h.isFlow hx' s
    rw [sub_eq_add_neg, ← et]
    refine lt_of_le_of_ne ((crossTime_nonneg_iff h.cut_top h.isFlow ht).2 hc.le) fun e => hc.ne' ?_
    simpa [← e, h.isFlow.map_zero] using apply_crossTime ht
  · rw [sub_eq_add_neg, ← er] at hlt
    have hb : 0 < W.right (φ s x) := by
      refine lt_of_le_of_ne ((crossTime_nonneg_iff h.cut_right h.isFlow hr).1 hlt.le) fun e => ?_
      rw [h.cut_right.crossTime_eq h.isFlow (t := 0)
        (by rw [neg_zero, h.isFlow.map_zero]; exact e.symm)] at hlt
      exact lt_irrefl _ hlt
    have hc := h.top_neg_of_pos _ hz hb
    refine ⟨fun hx' => ?_, fun hx' => (sign_of_notMem_crossed h.cut_top h.isFlow hx' s).2.1 hc⟩
    obtain ⟨ht, et⟩ := h.cut_top.crossTime_flow h.isFlow hx' s
    rw [sub_eq_add_neg, ← et]
    exact (crossTime_neg_iff h.cut_top h.isFlow ht).2 hc

include h'

/-- Wall systems with the same second wall and the same side cross the first walls in the same
order relative to the second. -/
theorem crossTime_order (hb : W'.right = W.right)
    (hside : ∀ y, W.right y = 0 → (W.left y < 0 ↔ W'.left y < 0) ∧
      (0 ≤ W.left y ↔ 0 ≤ W'.left y) ∧ (W.left y = 0 ↔ W'.left y = 0))
    {y : M} (hy : y ∈ crossed φ W.left) :
    (crossTime φ W.right y - crossTime φ W.left y < 0 ↔
      crossTime φ W.right y - crossTime φ W'.left y < 0) ∧
    (0 < crossTime φ W.right y - crossTime φ W.left y ↔
      0 < crossTime φ W.right y - crossTime φ W'.left y) := by
  have hφ := h.isFlow
  have hD1 : crossed φ W'.left = crossed φ W.left := by
    rw [h'.crossed_left_eq, h.crossed_left_eq, hb]
  have hy' : y ∈ crossed φ W.right := h.crossed_left_eq ▸ hy
  have hw : W.right (φ (-crossTime φ W.right y) y) = 0 := apply_crossTime hy'
  obtain ⟨e1, e2⟩ := h.crossTime_sub_sign hy'
  have hy'' : y ∈ crossed φ W'.right := by rw [hb]; exact hy'
  obtain ⟨f1, f2⟩ := h'.crossTime_sub_sign hy''
  simp only [hb] at f1 f2
  obtain ⟨g1, g2, g3⟩ := hside _ hw
  have k1 := e2.trans (g1.trans f2.symm)
  have k2 := e1.trans (g2.trans f1.symm)
  constructor
  · constructor
    · intro hl
      refine lt_of_le_of_ne (by linarith [k2.1 (by linarith)]) fun e => ?_
      have h1 : W'.left (φ (-crossTime φ W.right y) y) = 0 := by
        obtain ⟨hz, ez⟩ := h'.cut_left.crossTime_flow hφ (hD1.symm ▸ hy : y ∈ crossed φ W'.left)
          (-crossTime φ W.right y)
        have h0 : crossTime φ W'.left (φ (-crossTime φ W.right y) y) = 0 := by linarith
        simpa [h0, hφ.map_zero] using apply_crossTime hz
      have h2 := h.cut_left.crossTime_eq hφ (x := y) (t := crossTime φ W.right y) (g3.2 h1)
      linarith
    · intro hl
      refine lt_of_le_of_ne (by linarith [k2.2 (by linarith)]) fun e => ?_
      have h1 : W.left (φ (-crossTime φ W.right y) y) = 0 := by
        obtain ⟨hz, ez⟩ := h.cut_left.crossTime_flow hφ hy (-crossTime φ W.right y)
        have h0 : crossTime φ W.left (φ (-crossTime φ W.right y) y) = 0 := by linarith
        simpa [h0, hφ.map_zero] using apply_crossTime hz
      have h2 := h'.cut_left.crossTime_eq hφ (x := y) (t := crossTime φ W.right y) (g3.1 h1)
      linarith
  · constructor <;> intro hl
    · linarith [k1.1 (by linarith)]
    · linarith [k1.2 (by linarith)]

/-- Along the interpolation the first wall stays transverse to the second on the surface. -/
theorem linearIndependent_timeCut [CompactSpace M] (hb : W'.right = W.right)
    (hside : ∀ y, W.right y = 0 → (W.left y < 0 ↔ W'.left y < 0) ∧
      (0 ≤ W.left y ↔ 0 ≤ W'.left y) ∧ (W.left y = 0 ↔ W'.left y = 0))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x : M} (hax : W.left x = 0) (hx' : W.right x = 0)
    (htimes : ∀ᶠ z in 𝓝 x, crossTime φ W.right z = W.right z) :
    LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) (timeCut φ W.left
        (fun z => crossTime φ W'.left z - crossTime φ W.left z) u) x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x] := by
  have hφ := h.isFlow
  have hD1 : crossed φ W'.left = crossed φ W.left := by
    rw [h'.crossed_left_eq, h.crossed_left_eq, hb]
  have hA := isTimeShift_crossTime_sub h.cut_left h'.cut_left hφ hD1
  set Sa : M → ℝ := fun z => crossTime φ W'.left z - crossTime φ W.left z with hSa
  have hc : x ∈ crossed φ W.left := ⟨0, by rwa [hφ.map_zero]⟩
  have hcr1 : ∀ᶠ z in 𝓝 x, z ∈ crossed φ W.left := (h.cut_left.contMDiffAt_crossTime hφ hc).1
  have hS : crossTime φ W.left x = 0 :=
    h.cut_left.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero])
  have hτb : crossTime φ W.right x = 0 :=
    h.cut_right.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero])
  have hax' : W'.left x = 0 := (hside x hx').2.2.1 hax
  set U0 := timeCut φ W.left Sa 0
  set U1 := timeCut φ W.left Sa 1
  set Uu := timeCut φ W.left Sa u
  set A := differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x
  set A' := differential (𝓡 4) 𝓘(ℝ, ℝ) W'.left x
  set B := differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x
  have hUs : ∀ s, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (timeCut φ W.left Sa s) := fun s =>
    (hA.isFlowCut_timeCut h.cut_left hφ s).contMDiff
  have hval : ∀ s, ∀ᶠ z in 𝓝 x, timeCut φ W.left Sa s z =
      (1 - s) * crossTime φ W.left z + s * crossTime φ W'.left z := fun s => by
    have hc' : ContinuousAt (fun z => crossTime φ W.left z + s * Sa z) x :=
      ((h.cut_left.contMDiffAt_crossTime hφ hc).2.continuousAt).add
        (continuousAt_const.mul (hA.contMDiffAt x hc).continuousAt)
    have hv : crossTime φ W.left x + s * Sa x = 0 := by
      simp only [hSa, hS, h'.cut_left.crossTime_eq hφ (t := 0) (x := x)
        (by rwa [neg_zero, hφ.map_zero]), sub_self, mul_zero, add_zero]
    filter_upwards [hcr1, (hc'.abs.tendsto.congr' EventuallyEq.rfl).eventually
      (eventually_le_nhds (show |crossTime φ W.left x + s * Sa x| < 3 / 4 by
        rw [hv]; norm_num))] with z hz1 hz2
    rw [timeCut_of_mem hz1, clampTime_eq_self hz2]
    simp only [hSa]
    ring
  have hzero : ∀ s, timeCut φ W.left Sa s x = 0 := fun s => by
    rw [(hval s).self_of_nhds, hS, h'.cut_left.crossTime_eq hφ (t := 0) (x := x)
      (by rwa [neg_zero, hφ.map_zero])]
    ring
  have hrate : ∀ s, differential (𝓡 4) 𝓘(ℝ, ℝ) (timeCut φ W.left Sa s) x (X x) = 1 := fun s => by
    refine hφ.differential_eq_of_hasDerivAt (hUs s) ?_
    refine hasDerivAt_clampTime_zero.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    obtain ⟨hct, e⟩ := h.cut_left.crossTime_flow hφ hc t
    show timeCut φ W.left Sa s (φ t x) = clampTime t
    have hinv : Sa (φ t x) = Sa x := hA.invariant x hc t
    rw [timeCut_of_mem hct, e, hinv, hS]
    simp only [hSa, hS, h'.cut_left.crossTime_eq hφ (t := 0) (x := x)
      (by rwa [neg_zero, hφ.map_zero]), sub_self, mul_zero, add_zero, zero_add]
  have hrateB : B (X x) = 1 := by
    refine hφ.differential_eq_of_hasDerivAt h.cut_right.contMDiff ?_
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), crossTime φ W.right (φ t x) = W.right (φ t x) :=
      ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
        (hφ.map_zero x)).eventually (htimes)
    refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t htb
    rw [← htb, (h.cut_right.crossTime_flow hφ (h.crossed_left_eq ▸ hc) t).2, hτb, zero_add, id]
  have hU0 := differential_eq_div h.cut_left hax (hUs 0) (hrate 0) (by
    filter_upwards [hcr1] with z hz1 hz0
    rw [timeCut_of_mem hz1, h.cut_left.crossTime_eq hφ (t := 0)
      (by rwa [neg_zero, hφ.map_zero]), zero_mul, add_zero, clampTime_eq_zero_iff])
  have hU1 := differential_eq_div h'.cut_left hax' (hUs 1) (hrate 1) (by
    filter_upwards [hcr1] with z hz1 hz0
    rw [timeCut_of_mem hz1, clampTime_eq_zero_iff]
    simp only [hSa, h'.cut_left.crossTime_eq hφ (t := 0) (x := z)
      (by rwa [neg_zero, hφ.map_zero])]
    ring)
  have hlin : ∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x v =
      (1 - u) * differential (𝓡 4) 𝓘(ℝ, ℝ) U0 x v +
        u * differential (𝓡 4) 𝓘(ℝ, ℝ) U1 x v := fun v => by
    have e : Uu =ᶠ[𝓝 x] fun z => (1 - u) * U0 z + u * U1 z := by
      filter_upwards [hval u, hval 0, hval 1] with z e1 e2 e3
      simp only [Uu, U0, U1, e1, e2, e3]
      ring
    have hh : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun z => (1 - u) * U0 z + u * U1 z) x
        ((1 - u) • differential (𝓡 4) 𝓘(ℝ, ℝ) U0 x +
          u • differential (𝓡 4) 𝓘(ℝ, ℝ) U1 x) :=
      (((hUs 0 x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (1 - u)).add
        (((hUs 1 x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul u)
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) Uu x v = _
    rw [e.mfderiv_eq, hh.mfderiv]
    rfl
  have hsub : ∀ s v, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => timeCut φ W.left Sa s z - W.right z) x v
      = differential (𝓡 4) 𝓘(ℝ, ℝ) (timeCut φ W.left Sa s) x v - B v := fun s v => by
    have hh : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun z => timeCut φ W.left Sa s z - W.right z) x
        (differential (𝓡 4) 𝓘(ℝ, ℝ) (timeCut φ W.left Sa s) x - B) :=
      ((hUs s x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        ((h.cut_right.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) _ x v = _
    rw [hh.mfderiv]
    rfl
  -- the two differences do not vanish, and are positive together
  have hne : ∀ {a : M → ℝ} {s : ℝ}, IsFlowCut X a → a x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) a x, B] → (∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ)
        (timeCut φ W.left Sa s) x v = differential (𝓡 4) 𝓘(ℝ, ℝ) a x v /
          differential (𝓡 4) 𝓘(ℝ, ℝ) a x (X x)) →
      ∃ w, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (timeCut φ W.left Sa s) x w - B w := by
    intro a s ha hax hind he
    set r := differential (𝓡 4) 𝓘(ℝ, ℝ) a x (X x)
    have hr : r ≠ 0 := (ha.pos x hax).ne'
    by_contra! hle
    refine hr (by
      have := LinearIndependent.pair_iff.1 hind 1 (-r) (ContinuousLinearMap.ext fun v => by
        have h1 := hle v
        have h2 := hle (-v)
        simp only [map_neg, he, neg_div] at h1 h2
        show (1 : ℝ) * differential (𝓡 4) 𝓘(ℝ, ℝ) a x v + -r * B v = 0
        have h3 : differential (𝓡 4) 𝓘(ℝ, ℝ) a x v / r = B v := by linarith
        field_simp at h3
        linarith)
      exact absurd this.1 one_ne_zero)
  obtain ⟨w, hw⟩ : ∃ w, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x w - B w := by
    rcases hu.2.eq_or_lt with e | e
    · subst e
      obtain ⟨w, hw⟩ := hne h'.cut_left hax'
        (by simpa [hb] using h'.indep_left_right x hax' (by rw [hb]; exact hx')) hU1
      exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hne h.cut_left hax (h.indep_left_right x hax hx') hU0
    refine ⟨w, ?_⟩
    have hpos : 0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) U1 x w - B w := by
      rw [← hsub]
      refine differential_nonneg_of_eventually ((hUs 0).sub h.cut_right.contMDiff)
        ((hUs 1).sub h.cut_right.contMDiff) (by simp [hzero, hx']) (by simp [hzero, hx']) ?_
        (w := w) (by rw [hsub]; exact hw)
      filter_upwards [hval 0, hval 1, hcr1, htimes] with z e0 e1 hz1 eb hpos
      rw [e0] at hpos
      rw [e1]
      by_contra hcon
      have := (h.crossTime_order h' hb hside hz1).2.2 (by linarith)
      linarith
    rw [hlin]
    nlinarith [hu.1]
  show LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x, B]
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have hXx : differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x (X x) = 1 := hrate u
  have e1 : s + t = 0 := by
    have e : s * differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x (X x) + t * B (X x) = 0 :=
      DFunLike.congr_fun hst (X x)
    rw [hXx, hrateB] at e
    linarith
  have e2 : s * differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x w + t * B w = 0 := DFunLike.congr_fun hst w
  have hs : s = 0 := by
    by_contra hs
    have : s * (differential (𝓡 4) 𝓘(ℝ, ℝ) Uu x w - B w) = 0 := by
      linear_combination e2 - B w * e1
    exact hs ((mul_eq_zero.1 this).resolve_right hw.ne')
  exact ⟨hs, by linarith⟩

variable [T2Space M] [CompactSpace M] (hb : W'.right = W.right)
include hb

/-- **Wall systems over one side**: with the same second wall and the same signs of the first on
it, and timed near the surface, the pieces of one are carried to those of the other. -/
theorem isCarried_of_side (o : Manifold.Orientation (𝓡 4) M)
    (hside : ∀ y, W.right y = 0 → (W.left y < 0 ↔ W'.left y < 0) ∧
      (0 ≤ W.left y ↔ 0 ≤ W'.left y) ∧ (W.left y = 0 ↔ W'.left y = 0))
    (ht : W.IsTimed φ) (ht' : W'.IsTimed φ) : IsCarried o W.piece W'.piece := by
  have hφ := h.isFlow
  have hX := h.contMDiff_field
  have hflow := h.toIsConvergentFlow
  have hz1 : ∀ p, X p = 0 → (W.left p < 0 ↔ W'.left p < 0) := fun p hp => by
    obtain ⟨i, hi⟩ := h.isLinearZero p hp
    rw [h.left_neg_iff p i hi, h'.left_neg_iff p i hi]
  have hz3 : ∀ p, X p = 0 → (W.top p < 0 ↔ W'.top p < 0) := fun p hp => by
    obtain ⟨i, hi⟩ := h.isLinearZero p hp
    rw [h.top_neg_iff p i hi, h'.top_neg_iff p i hi]
  obtain ⟨hD1, hoff1⟩ := crossed_eq_of_neg_iff hflow h.cut_left h'.cut_left hz1
  obtain ⟨hD3, hoff3⟩ := crossed_eq_of_neg_iff hflow h.cut_top h'.cut_top hz3
  set Sa : M → ℝ := fun x => crossTime φ W'.left x - crossTime φ W.left x with hSa
  set Sc : M → ℝ := fun x => crossTime φ W'.top x - crossTime φ W.top x with hSc
  have hA := isTimeShift_crossTime_sub h.cut_left h'.cut_left hφ hD1
  have hC := isTimeShift_crossTime_sub h.cut_top h'.cut_top hφ hD3
  set V : ℝ → WallTriple M := fun u =>
    ⟨timeCut φ W.left Sa u, W.right, timeCut φ W.top Sc u⟩ with hV
  have hV' : WallTriple.IsSmoothFamily V := ⟨hA.contMDiff_timeCut h.cut_left hφ,
    h.cut_right.contMDiff.comp contMDiff_snd, hC.contMDiff_timeCut h.cut_top hφ⟩
  have hreg : ∀ u ∈ Icc (0 : ℝ) 1, (V u).IsRegular := by
    intro u hu
    have hcut1 := hA.isFlowCut_timeCut h.cut_left hφ u
    -- a point of the first level of the path and the two ends there
    have hpt : ∀ y, timeCut φ W.left Sa u y = 0 → y ∈ crossed φ W.left ∧
        (1 - u) * crossTime φ W.left y + u * crossTime φ W'.left y = 0 := fun y hy => by
      have hc : y ∈ crossed φ W.left := by
        by_contra hc
        by_cases hn : W.left y < 0
        · rw [(timeCut_of_notMem hc).1 hn] at hy; norm_num at hy
        · rw [(timeCut_of_notMem hc).2 hn] at hy; exact one_ne_zero hy
      rw [timeCut_of_mem hc, clampTime_eq_zero_iff] at hy
      exact ⟨hc, by simp only [hSa] at hy; linarith⟩
    -- both ends have the same order of the first two crossing times
    have hord : ∀ y ∈ crossed φ W.left,
        (crossTime φ W.right y - crossTime φ W.left y < 0 ↔
          crossTime φ W.right y - crossTime φ W'.left y < 0) ∧
        (0 < crossTime φ W.right y - crossTime φ W.left y ↔
          0 < crossTime φ W.right y - crossTime φ W'.left y) := fun y hy =>
      h.crossTime_order h' hb hside hy
    have hconv : ∀ {p q : ℝ}, p < 0 → q < 0 → (1 - u) * p + u * q < 0 := fun hp hq =>
      convex_Iio (0 : ℝ) hp hq (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    have hconv' : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < (1 - u) * p + u * q := fun hp hq =>
      convex_Ioi (0 : ℝ) hp hq (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    -- the two ends at a point of the path of the first level off the surface
    have hboth : ∀ y, timeCut φ W.left Sa u y = 0 →
        (W.right y < 0 → crossTime φ W.right y - crossTime φ W.left y < 0) ∧
        (0 < W.right y → 0 < crossTime φ W.right y - crossTime φ W.left y) := fun y hy => by
      obtain ⟨hc, h0⟩ := hpt y hy
      have hc' : y ∈ crossed φ W.right := h.crossed_left_eq ▸ hc
      obtain ⟨o1, o2⟩ := hord y hc
      constructor
      · intro hl
        have hτ := (crossTime_neg_iff h.cut_right hφ hc').2 hl
        by_contra hn
        rcases (not_lt.1 hn).eq_or_lt with e | e
        · have : ¬crossTime φ W.right y - crossTime φ W'.left y < 0 := fun hh => hn (o1.2 hh)
          nlinarith [hu.1]
        · have := hconv' e (o2.1 e)
          nlinarith
      · intro hl
        have hτ : 0 < crossTime φ W.right y :=
          lt_of_le_of_ne ((crossTime_nonneg_iff h.cut_right hφ hc').2 hl.le) fun e => hl.ne' (by
            simpa [← e, hφ.map_zero] using apply_crossTime hc')
        by_contra hn
        rcases (not_lt.1 hn).eq_or_lt with e | e
        · have : ¬0 < crossTime φ W.right y - crossTime φ W'.left y := fun hh => hn (o2.2 hh)
          nlinarith [hu.1]
        · have := hconv e (o1.1 e)
          nlinarith
    refine IsWallSystem.isRegular (X := X) (φ := φ) { h with
      cut_left := hcut1
      cut_top := hC.isFlowCut_timeCut h.cut_top hφ u
      left_neg_iff := fun q i hq => (IsTimeShift.timeCut_neg_iff_of_field_eq_zero h.cut_left hφ hX u
        hq.field_eq_zero).trans (h.left_neg_iff q i hq)
      top_neg_iff := fun q i hq => (IsTimeShift.timeCut_neg_iff_of_field_eq_zero h.cut_top hφ hX u
        hq.field_eq_zero).trans (h.top_neg_iff q i hq)
      top_pos_of_neg := fun y hy hl => ?_
      top_neg_of_pos := fun y hy hl => ?_
      top_eq_near := fun x hx hx' => ?_
      indep_left_right := fun x hx hx' => ?_ }
    · obtain ⟨hc, h0⟩ := hpt y hy
      have hord1 := (hboth y hy).1 hl
      obtain ⟨hin, hout⟩ := (h.crossTime_top_sign hc).1 hord1
      show 0 < timeCut φ W.top Sc u y
      by_cases hc3 : y ∈ crossed φ W.top
      · rw [timeCut_of_mem hc3]
        have hin' : 0 < crossTime φ W'.top y - crossTime φ W'.left y :=
          ((h'.crossTime_top_sign (hD1.symm ▸ hc : y ∈ crossed φ W'.left)).1
            (by rw [hb]; exact (hord y hc).1.1 hord1)).1 (hD3.symm ▸ hc3 : y ∈ crossed φ W'.top)
        have := hconv' (hin hc3) hin'
        refine clampTime_pos ?_
        simp only [hSc]
        linarith
      · rw [(timeCut_of_notMem hc3).2 (hout hc3)]
        exact one_pos
    · obtain ⟨hc, h0⟩ := hpt y hy
      have hord1 := (hboth y hy).2 hl
      obtain ⟨hin, hout⟩ := (h.crossTime_top_sign hc).2 hord1
      show timeCut φ W.top Sc u y < 0
      by_cases hc3 : y ∈ crossed φ W.top
      · rw [timeCut_of_mem hc3]
        have hin' : crossTime φ W'.top y - crossTime φ W'.left y < 0 :=
          ((h'.crossTime_top_sign (hD1.symm ▸ hc : y ∈ crossed φ W'.left)).2
            (by rw [hb]; exact (hord y hc).2.1 hord1)).1 (hD3.symm ▸ hc3 : y ∈ crossed φ W'.top)
        have := hconv (hin hc3) hin'
        rw [← not_le, clampTime_nonneg_iff, not_le]
        simp only [hSc]
        linarith
      · rw [(timeCut_of_notMem hc3).1 (hout hc3)]
        norm_num
    all_goals
      change timeCut φ W.left Sa u x = 0 at hx
      change W.right x = 0 at hx'
      obtain ⟨hc, h0⟩ := hpt x hx
      have hτb : crossTime φ W.right x = 0 :=
        h.cut_right.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero])
      obtain ⟨o1, o2⟩ := hord x hc
      -- the point is on the surface of both ends
      have hS : crossTime φ W.left x = 0 := by
        rcases lt_trichotomy (crossTime φ W.left x) 0 with hl | hl | hl
        · have := hconv' (show 0 < crossTime φ W.right x - crossTime φ W.left x by linarith)
            (o2.1 (by linarith))
          nlinarith
        · exact hl
        · have := hconv (show crossTime φ W.right x - crossTime φ W.left x < 0 by linarith)
            (o1.1 (by linarith))
          nlinarith
      have hax : W.left x = 0 := by simpa [hS, hφ.map_zero] using apply_crossTime hc
      have hax' : W'.left x = 0 := (hside x hx').2.2.1 hax
      have hcx : W.top x = 0 := (h.isRegular.top_eq_zero_iff hax).2 hx'
      have hcx' : W'.top x = 0 := (h'.isRegular.top_eq_zero_iff hax').2 (by rw [hb]; exact hx')
      have hcr3 : ∀ᶠ z in 𝓝 x, z ∈ crossed φ W.top :=
        (h.cut_top.contMDiffAt_crossTime hφ ⟨0, by rwa [hφ.map_zero]⟩).1
      have hcr1 : ∀ᶠ z in 𝓝 x, z ∈ crossed φ W.left := (h.cut_left.contMDiffAt_crossTime hφ hc).1
      have htimes := (ht x ⟨hax, hx'⟩).and (ht' x ⟨hax', by rw [hb]; exact hx'⟩)
      rw [hb] at htimes
    · have hsmall : ∀ᶠ z in 𝓝 x, |W.right z| ≤ 3 / 4 :=
        ((h.cut_right.contMDiff.continuous.abs.tendsto' x 0 (by simp [hx'])).eventually
          (eventually_le_nhds (by norm_num)))
      filter_upwards [hcr1, hcr3, htimes, hsmall] with z hz1 hz3 ⟨⟨e1, e2⟩, _, e2'⟩ hzs
        (hz : timeCut φ W.left Sa u z = 0)
      obtain ⟨-, hz0⟩ := hpt z hz
      show timeCut φ W.top Sc u z = -W.right z
      rw [timeCut_of_mem hz3, show crossTime φ W.top z + u * Sc z = -W.right z by
        simp only [hSc]
        linear_combination 2 * hz0 - e1 - (1 - u) * e2 - u * e2', clampTime_neg,
        clampTime_eq_self hzs]
    · exact h.linearIndependent_timeCut h' hb hside hu hax hx' (htimes.mono fun z hz => hz.1.1)
  have h0L := timeCut_sign_iff (a := W.left) (S := Sa) (s := 0) h.cut_left hφ rfl
    (fun y _ => by simp)
    fun y _ => Iff.rfl
  have h0T := timeCut_sign_iff (a := W.top) (S := Sc) (s := 0) h.cut_top hφ rfl (fun y _ => by simp)
    fun y _ => Iff.rfl
  have h1L := timeCut_sign_iff (a := W.left) (S := Sa) (s := 1) h'.cut_left hφ hD1
    (fun y _ => by simp [hSa]) hoff1
  have h1T := timeCut_sign_iff (a := W.top) (S := Sc) (s := 1) h'.cut_top hφ hD3
    (fun y _ => by simp [hSc]) hoff3
  have e0 : (V 0).piece = W.piece := by
    funext c
    fin_cases c <;> ext y <;> simp [hV, WallTriple.piece, (h0L y).1, (h0L y).2,
      (h0T y).1, (h0T y).2]
  have e1 : (V 1).piece = W'.piece := by
    funext c
    fin_cases c <;> ext y <;>
      simp [hV, WallTriple.piece, hb, (h1L y).1, (h1L y).2, (h1T y).1, (h1T y).2]
  rw [← e0, ← e1]
  exact hV'.isCarried hreg o

end IsWallSystem

end HandleCalculus.Trisect

end
