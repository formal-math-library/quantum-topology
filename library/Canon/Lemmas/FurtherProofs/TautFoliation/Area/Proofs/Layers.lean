/-
Functions that live on the boxes of a flow and are given by the coordinates of the model.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Convergence

/-!
# Functions on the boxes

A function of the coordinates of the model that vanishes off the box is put into all boxes of a
flow.  The one needed for the weight grows along the flow below the middle disc, near the axis, and
falls near the disc.

## Main definitions

* `FurtherProofs.TautFoliation.IsModelWeight`: functions on the model of this kind;
* `FurtherProofs.TautFoliation.RimField.FlowBoxes.onBoxes`: the function on the manifold.

## Main results

* `FurtherProofs.TautFoliation.exists_isModelWeight`: there is such a function on the model;
* `FurtherProofs.TautFoliation.RimField.FlowBoxes.contMDiff_onBoxes`: the function on the manifold
  is smooth;
* `FurtherProofs.TautFoliation.RimField.FlowBoxes.differential_onBoxes`: its derivative along the
  flow.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A function on the model that grows below the middle disc and falls across it. -/
theorem exists_layers {c₁ c₂ k : ℝ} (hc : c₁ < c₂) (hk : 0 < k) :
    ∃ F : ℂ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ p, F p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, F p ≠ 0 → normSq p.1 < c₂ ∧ p.2 ∈ Ioo (-19 / 10) k) ∧
      (∀ p, normSq p.1 ≤ c₁ → p.2 ∈ Icc (-8 / 5) (-k) → F p = 1) ∧
      ∀ w, MonotoneOn (fun t => F (w, t)) (Iic (-k)) := by
  set a : ℝ → ℝ := fun u => Real.smoothTransition ((c₂ - u) / (c₂ - c₁))
  set b : ℝ → ℝ := fun t => Real.smoothTransition ((t + 19 / 10) / (3 / 10))
  set b' : ℝ → ℝ := fun t => Real.smoothTransition ((k - t) / (2 * k))
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb' : ContDiff ℝ ∞ b' := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h01 : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hb1 : ∀ t ≤ -k, b' t = 1 := fun t ht => Real.smoothTransition.one_of_one_le <| by
    rw [one_le_div (by linarith)]
    linarith
  refine ⟨fun p => a (normSq p.1) * (b p.2 * b' p.2), ?_, fun p => ?_, fun p hp => ?_,
    fun p hp h => ?_, fun w t ht t' ht' htt => ?_⟩
  · exact (ha.comp (contDiff_fst.comp contDiff_toPlane)).mul
      ((hb.comp contDiff_snd).mul (hb'.comp contDiff_snd))
  · exact ⟨mul_nonneg (h01 _).1 (mul_nonneg (h01 _).1 (h01 _).1), mul_le_one₀ (h01 _).2
      (mul_nonneg (h01 _).1 (h01 _).1) (mul_le_one₀ (h01 _).2 (h01 _).1 (h01 _).2)⟩
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h2
    refine ⟨?_, ?_, ?_⟩
    · by_contra! h4
      exact h1 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    · by_contra! h4
      exact h2 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))
    · by_contra! h4
      exact h3 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  · have h1 : a (normSq p.1) = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [one_le_div (by linarith)]
      linarith
    have h2 : b p.2 = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [one_le_div (by norm_num)]
      linarith [h.1]
    simp only [h1, h2, hb1 _ h.2, mul_one]
  · simp only [hb1 _ ht, hb1 _ ht', mul_one]
    refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) (h01 _).1
    gcongr

/-- The function `F` on the model vanishes off the lower half of the unit cylinder and a thin part
of the double cone over the middle disc.  Near the axis it grows along the flow to one and is one
from height `-3 / 2` up to this thin part. -/
structure IsModelWeight (r s k : ℝ) (F : ℂ × ℝ → ℝ) : Prop where
  pos : 0 < k
  contDiff : ContDiff ℝ ∞ F
  mem_Icc : ∀ p, F p ∈ Icc (0 : ℝ) 1
  eventually_or : ∀ p, (∀ᶠ q in 𝓝 p, F q = 0) ∨ ‖p.1‖ + k < 1 ∧ p.2 ∈ Ioc (-2) k
  norm_add_lt : ∀ z, normSq z ≤ r ^ 2 * (1 - s) → ‖z‖ + k < 1
  eventually_eq_one : ∀ p, normSq p.1 ≤ r ^ 2 * (1 - s) → p.2 ∈ Ico (-3 / 2) (-k) →
    ∀ᶠ q in 𝓝 p, F q = 1
  monotoneOn : ∀ w, MonotoneOn (fun t => F (w, t)) (Iic (-k))

/-- There is such a function. -/
theorem exists_isModelWeight {r s : ℝ} (hr : 1 < r) (hr2 : r ^ 2 ≤ 1 + s / 2) (hs0 : 0 < s)
    (hs : s ≤ 1 / 2) : ∃ k F, IsModelWeight r s k F := by
  set c : ℝ := r ^ 2 * (1 - s / 2) with hcdef
  set k : ℝ := (1 - c) / 4 with hkdef
  have hr1 : 1 < r ^ 2 := one_lt_pow₀ hr two_ne_zero
  have h1 : r ^ 2 * (1 - 3 * s / 4) < c := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h2 : r ^ 2 * (1 - s) < r ^ 2 * (1 - 3 * s / 4) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hc0 : 0 < c := mul_pos (by linarith) (by linarith)
  have hc1 : c < 1 := by nlinarith
  have hk : 0 < k := by linarith
  have hnorm : ∀ z : ℂ, normSq z ≤ c → ‖z‖ + k < 1 := fun z hz => by
    rw [normSq_eq_norm_sq] at hz
    by_contra! h3
    nlinarith [norm_nonneg z]
  obtain ⟨F, hF, h01, hz, ho, hm⟩ := exists_layers h1 hk
  have hn : Continuous fun p : ℂ × ℝ => normSq p.1 := continuous_normSq.comp continuous_fst
  refine ⟨k, F, hk, hF, h01, fun p => ?_, fun z h => hnorm z (by linarith), fun p hp h => ?_, hm⟩
  · by_cases h : normSq p.1 ≤ c ∧ p.2 ∈ Icc (-19 / 10) k
    · exact .inr ⟨hnorm _ h.1, by linarith [h.2.1], h.2.2⟩
    · refine .inl ?_
      filter_upwards [((isClosed_le hn continuous_const).inter
        (isClosed_Icc.preimage continuous_snd)).isOpen_compl.mem_nhds h] with q hq
      by_contra h3
      exact hq ⟨(hz q h3).1.le, Ioo_subset_Icc_self (hz q h3).2⟩
  · have h3 : -8 / 5 < p.2 := by linarith [h.1]
    filter_upwards [hn.continuousAt.eventually (gt_mem_nhds (hp.trans_lt h2)),
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds h3 h.2)] with q hq hq2 using
      ho q hq.le ⟨hq2.1.le, hq2.2.le⟩

namespace RimField.FlowBoxes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (B : FlowBoxes M N)

/-- A function on the model put into all boxes. -/
def onBoxes (F : ℂ × ℝ → ℝ) (x : M) : ℝ :=
  ∑ i, (B.chart i).source.indicator (fun x => F (B.coord i x)) x

variable {B} {F : ℂ × ℝ → ℝ}

theorem onBoxes_eq {i : Fin N} {x : M} (hx : x ∈ (B.chart i).source) :
    B.onBoxes F x = F (B.coord i x) := by
  rw [onBoxes, Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
    (fun h => disjoint_left.1 (B.disjoint hj) h hx) _) fun h => absurd (Finset.mem_univ i) h,
    indicator_of_mem hx]

theorem isClosed_boxes [T2Space M] : IsClosed B.boxes :=
  isClosed_iUnion_of_finite fun i => ((isCompact_chartBox _ _ _).image_of_continuousOn
    ((B.chart i).continuousOn_symm.mono (B.subset_target i))).isClosed

theorem onBoxes_eq_zero (hF : ∀ p, F p ≠ 0 → p ∈ box B.thickness) {x : M} (hx : x ∉ B.boxes) :
    B.onBoxes F x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : x ∈ (B.chart i).source
  · rw [indicator_of_mem h]
    by_contra h1
    exact hx (mem_iUnion.2 ⟨i, _, ⟨_, hF _ h1, rfl⟩, B.point_coord i h⟩)
  · exact indicator_of_notMem h _

theorem contMDiffOn_coord (i : Fin N) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (B.coord i) (B.chart i).source :=
  (toModel B.radius B.halfHeight).contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (B.chart_mem i))

theorem contMDiff_onBoxes [T2Space M] (hF : ContDiff ℝ ∞ F)
    (h : ∀ p, F p ≠ 0 → p ∈ box B.thickness) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (B.onBoxes F) := fun x => by
  by_cases hx : x ∈ B.boxes
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    have hs := (B.chart i).map_target (B.subset_target i hy)
    refine ((hF.contMDiff.comp_contMDiffOn (contMDiffOn_coord i)).contMDiffAt
      ((B.chart i).open_source.mem_nhds hs)).congr_of_eventuallyEq ?_
    filter_upwards [(B.chart i).open_source.mem_nhds hs] with z hz using onBoxes_eq hz
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_boxes.isOpen_compl.mem_nhds hx] with z hz using onBoxes_eq_zero h hz

/-- Near a point of a chart the function on the manifold is constant where that on the model is. -/
theorem eventually_onBoxes {a : ℝ} {i : Fin N} {x : M} (hx : x ∈ (B.chart i).source)
    (h : ∀ᶠ p in 𝓝 (B.coord i x), F p = a) : ∀ᶠ y in 𝓝 x, B.onBoxes F y = a := by
  have hn := (B.chart i).open_source.mem_nhds hx
  filter_upwards [hn, ((contMDiffOn_coord i).continuousOn.continuousAt hn).eventually h] with y hy h
  rw [onBoxes_eq hy, h]

/-- The derivative along the flow is that of the function on the model along the axis. -/
theorem differential_onBoxes (hF : ContDiff ℝ ∞ F) {i : Fin N} {x : M}
    (hx : x ∈ (B.chart i).source) : Manifold.differential (𝓡 3) (B.onBoxes F) x ![B.field x] =
      fderiv ℝ F (B.coord i x) (0, 2 / B.halfHeight) := by
  have hn := (B.chart i).open_source.mem_nhds hx
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (B.chart i) x :=
    ((contMDiffOn_of_mem_maximalAtlas (B.chart_mem i)).contMDiffAt hn).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (B.onBoxes F) x (((fderiv ℝ F (B.coord i x)).comp
      (toModel B.radius B.halfHeight)).comp (mfderiv (𝓡 3) (𝓡 3) (B.chart i) x)) := by
    refine HasMFDerivAt.congr_of_eventuallyEq (HasMFDerivAt.comp x (HasFDerivAt.hasMFDerivAt
      (((hF.differentiable (by simp)) (B.coord i x)).hasFDerivAt.comp (B.chart i x)
        (toModel B.radius B.halfHeight).hasFDerivAt)) h1.hasMFDerivAt) ?_
    filter_upwards [hn] with y hy using onBoxes_eq hy
  refine (Manifold.differential_apply h2.mdifferentiableAt _).trans ?_
  rw [h2.mfderiv]
  refine congrArg (fderiv ℝ F (B.coord i x)) ?_
  refine (congrArg (toModel B.radius B.halfHeight) (B.vertical i x hx)).trans ?_
  rw [← B.ofModel_vertical, toModel_ofModel B.radius_pos.ne' B.halfHeight_pos.ne']

end RimField.FlowBoxes

end FurtherProofs.TautFoliation

end
