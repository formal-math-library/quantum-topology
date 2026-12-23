/-
Rising curves and chains of rises for a continuous one-form on a three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Manifold.ChartFrame
import Mathlib.Topology.UnitInterval

/-!
# Rises

A rise is a straight segment in a chart of a three-manifold on which a one-form `α` is positive.
Chains of rises replace the curves that are positively transverse to the planes `α = 0`.

## Main definitions

* `FurtherProofs.TautFoliation.IsRise`

## Main results

* `FurtherProofs.TautFoliation.transGen_isRise`: a curve with `α > 0` on its velocity is a
  chain of rises.
* `FurtherProofs.TautFoliation.continuousInCharts_of_continuousAt`: forms that are continuous in
  the chart at each point.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

/-- The point `y` lies above `x`: both lie in one chart, with the segment between them, and the
one-form `α` is positive on this segment. -/
def IsRise (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x y : M) : Prop :=
  ∃ c : M, x ∈ (extChartAt (𝓡 3) c).source ∧ y ∈ (extChartAt (𝓡 3) c).source ∧
    ∀ z ∈ segment ℝ (extChartAt (𝓡 3) c x) (extChartAt (𝓡 3) c y),
      z ∈ (extChartAt (𝓡 3) c).target ∧
        0 < Manifold.formInChartB (𝓡 3) c α z fun _ =>
          extChartAt (𝓡 3) c y - extChartAt (𝓡 3) c x

/-- A form is continuous in charts when its reading in the chart at each point is continuous
there. -/
theorem continuousInCharts_of_continuousAt {k : ℕ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x, ContinuousAt (Manifold.formInChartB (𝓡 3) x α) (extChartAt (𝓡 3) x x)) :
    Manifold.ContinuousInCharts (𝓡 3) α := by
  intro c v x hx
  have hs : (extChartAt (𝓡 3) c).source ∩ (extChartAt (𝓡 3) x).source ∈ 𝓝 x :=
    inter_mem ((isOpen_extChartAt_source c).mem_nhds hx) (extChartAt_source_mem_nhds x)
  have h1 : ContinuousAt (fun y => Manifold.formInChartB (𝓡 3) x α (extChartAt (𝓡 3) x y)
      fun i => tangentCoordChange (𝓡 3) c x y (v i)) x :=
    ((h x).comp (continuousAt_extChartAt x)).eval (continuousAt_pi.2 fun i =>
      ((continuousOn_tangentCoordChange (I := 𝓡 3) c x).continuousAt hs).clm_apply
        continuousAt_const)
  refine (h1.congr (eventually_of_mem hs fun y hy => ?_)).continuousWithinAt
  refine (Manifold.formInChart_apply x α _ _).trans ?_
  rw [(extChartAt (𝓡 3) x).left_inv hy.2]
  exact congrArg (α y) (funext fun i => tangentCoordChange_comp ⟨hy, mem_extChartAt_source y⟩)

/-- A continuous one-form, read in a chart, is a continuous family of covectors. -/
theorem continuousOn_covector {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) (c : M) :
    ContinuousOn (fun z => (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm
      (Manifold.formInChartB (𝓡 3) c α z)) (extChartAt (𝓡 3) c).target :=
  continuousOn_clm_apply.2 fun v => (hα c fun _ => v).comp (continuousOn_extChartAt_symm c)
    (extChartAt (𝓡 3) c).mapsTo_symm

/-- Near a time at which `α` is positive on the velocity, a curve rises. -/
theorem exists_ball_isRise {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 γ t)
    (h : 0 < α (γ t) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) :
    ∃ δ > 0, ∀ s ∈ Metric.ball t δ, ∀ s' ∈ Metric.ball t δ, s < s' → IsRise α (γ s) (γ s') := by
  set e := extChartAt (𝓡 3) (γ t)
  set A : Space3 → Space3 →L[ℝ] ℝ := fun z =>
    (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm
      (Manifold.formInChartB (𝓡 3) (γ t) α z)
  set v : Space3 := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)
  have ht : e.target ∈ 𝓝 (e (γ t)) :=
    (isOpen_extChartAt_target (γ t)).mem_nhds (mem_extChartAt_target (γ t))
  have hA : ContinuousAt (fun p : Space3 × Space3 => A p.1 p.2) (e (γ t), v) :=
    (ContinuousAt.comp (f := Prod.fst) (x := (e (γ t), v))
      ((continuousOn_covector hα (γ t)).continuousAt ht) continuousAt_fst).clm_apply
      continuousAt_snd
  have hA0 : 0 < A (e (γ t)) v :=
    h.trans_eq (Manifold.formInChart_self (I := 𝓡 3) (γ t) α fun _ => v).symm
  have hu : HasStrictDerivAt (fun s => e (γ s)) v t := by
    have h1 : ContDiffAt ℝ 1 (fun s => e (γ s)) t :=
      contMDiffAt_iff_contDiffAt.1 (contMDiffAt_iff_target.1 hγ).2
    have h2 : HasFDerivWithinAt (fun s => e (γ s))
        (show ℝ →L[ℝ] Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t) (range 𝓘(ℝ, ℝ)) t :=
      (hγ.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2
    exact h1.hasStrictDerivAt' h2.hasDerivAt (by simp)
  have hP : ∀ᶠ p : Space3 × Space3 in 𝓝 (e (γ t), v), p.1 ∈ e.target ∧ 0 < A p.1 p.2 :=
    inter_mem (continuousAt_fst.preimage_mem_nhds ht) (hA.eventually (lt_mem_nhds hA0))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP
  have h1 := hu.isLittleO.def (half_pos hη)
  have h2 : ∀ᶠ s in 𝓝 t, γ s ∈ e.source ∧ e (γ s) ∈ Metric.ball (e (γ t)) η :=
    inter_mem (hγ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) (γ t)))
      (((continuousAt_extChartAt (γ t)).comp hγ.continuousAt).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hη))
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and ((h2.prod_inl_nhds t).and (h2.prod_inr_nhds t)))
  refine ⟨δ, hδ, fun s hs s' hs' hlt => ?_⟩
  obtain ⟨h3, ⟨h4, h5⟩, h6, h7⟩ := hδs (s', s) (by
    rw [← ball_prod_same]
    exact ⟨hs', hs⟩)
  refine ⟨γ t, h6, h4, fun z hz => ?_⟩
  have hzb : z ∈ Metric.ball (e (γ t)) η := (convex_ball _ _).segment_subset h7 h5 hz
  have hpos : 0 < s' - s := sub_pos.2 hlt
  set w : Space3 := (s' - s)⁻¹ • (e (γ s') - e (γ s)) with hw
  have hwv : w ∈ Metric.ball v η := by
    rw [mem_ball_iff_norm]
    have h8 : w - v = (s' - s)⁻¹ • (e (γ s') - e (γ s) - (s' - s) • v) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [h8, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_lt_iff₀ hpos]
    refine h3.trans_lt ?_
    rw [Real.norm_of_nonneg hpos.le, mul_comm]
    exact mul_lt_mul_of_pos_left (half_lt_self hη) hpos
  obtain ⟨h8, h9⟩ := hball (z, w) (by
    rw [← ball_prod_same]
    exact ⟨hzb, hwv⟩)
  refine ⟨h8, ?_⟩
  have h10 : e (γ s') - e (γ s) = (s' - s) • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  show 0 < A z (e (γ s') - e (γ s))
  rw [h10, map_smul]
  exact mul_pos hpos h9

/-- **A curve on which `α` is positive is a chain of rises.** -/
theorem transGen_isRise {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 γ t)
    (h : ∀ t ∈ Icc a b, 0 < α (γ t) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) :
    Relation.TransGen (IsRise α) (γ a) (γ b) := by
  choose δ hδ hr using fun t : Icc a b => exists_ball_isRise hα (hγ t t.2) (h t t.2)
  obtain ⟨t, h0, hm, ⟨m, hb⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun s : Icc a b => Subtype.val ⁻¹' Metric.ball (s : ℝ) (δ s))
    (fun s => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun s _ => mem_iUnion.2 ⟨s, Metric.mem_ball_self (hδ s)⟩
  have key : ∀ n, (t n : ℝ) = a ∨ Relation.TransGen (IsRise α) (γ a) (γ (t n)) := fun n => by
    induction n with
    | zero => exact Or.inl h0
    | succ n ih =>
      rcases (hm n.le_succ).eq_or_lt with he | hlt
      · rwa [← he]
      · obtain ⟨i, hi⟩ := hc n
        have h1 : IsRise α (γ (t n)) (γ (t (n + 1))) := hr i _ (hi ⟨le_rfl, hm n.le_succ⟩) _
          (hi ⟨hm n.le_succ, le_rfl⟩) hlt
        rcases ih with he | ih
        · rw [he] at h1
          exact Or.inr (.single h1)
        · exact Or.inr (ih.tail h1)
  have h1 := key m
  rw [hb m le_rfl] at h1
  exact h1.resolve_left hab.ne'

end FurtherProofs.TautFoliation
