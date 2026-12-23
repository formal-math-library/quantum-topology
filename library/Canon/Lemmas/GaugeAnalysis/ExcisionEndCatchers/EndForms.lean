/-
Connections and forms on cylindrical ends.
-/
import Mathlib.Tactic
import Canon.Lemmas.TopologicalTheories.Excision.EndsFormUnique
import Canon.Lemmas.TopologicalTheories.Excision.LineModel
import Canon.Lemmas.TopologicalTheories.Excision.MeetingCharts
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra

/-!
# The time part at an end and the behaviour at the compact part

A connection whose spatial part is the limit tends to it only if its time part dies away too;
paths that do not die before the compact part give no form supported in the ends; and the
evaluations of 1-forms see every component.

## Main results

* `GaugeAnalysis.Excision.not_isAsymptotic_timeConnection`: a constant time part is no limit.
* `GaugeAnalysis.Excision.endsForm_steadyPath`: a path up to the compact part gives `0`.
* `GaugeAnalysis.Excision.forall_oneFormEvals_eq_zero_iff`: the evaluations separate.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.FlatCylinder FarTopology.Excision

namespace GaugeAnalysis.Excision

open Classical in
/-- The form `J dt`. -/
def steadyTimeForm : FrameOneForm LineModel.lineAtlas :=
  fun i z μ => if z ∈ LineModel.lineAtlas.domain i ∧ μ = 0 then generator else 0

/-- It is a connection of the trivial bundle. -/
theorem isConnection_steadyTimeForm : LineModel.lineBundle.IsConnection steadyTimeForm := by
  refine ⟨fun i μ => ?_, fun i z hz => funext fun μ => if_neg fun h => hz h.1,
    fun i z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · by_cases hμ : μ = 0
    · exact contDiffOn_const.congr (f := fun _ : Coord 4 => generator) fun z hz => if_pos ⟨hz, hμ⟩
    · exact contDiffOn_const.congr fun z _ => if_neg fun h => hμ h.2
  · unfold steadyTimeForm
    split
    · exact star_generator
    · rw [star_zero_end, neg_zero]
  · obtain ⟨e', e⟩ := LineModel.lift_eq hl hr
    have hi : r ∈ LineModel.lineAtlas.domain i := hl.2.1 hr
    have hj : r ∈ LineModel.lineAtlas.domain j := e ▸ hl.2.2.1 hr
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [e, e', steadyTimeForm, hi, hj, LineModel.lineBundle, pderiv, Matrix.one_apply,
        zero_smul_end]
    · simp [e, e', steadyTimeForm, hi, hj, LineModel.lineBundle, pderiv, Matrix.one_apply,
        zero_smul_end, hμ, hμ.symm]

/-- The connection `J dt`. -/
def timeConnection : MarkedConnection LineModel.lineAtlas univ ∅ where
  bundle := LineModel.lineBundle
  form := steadyTimeForm
  isConnection := isConnection_steadyTimeForm
  spin := LineModel.lineLift
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- **A time part that stays is no asymptotic limit**, though the spatial part is that of the
limit at every time. -/
theorem not_isAsymptotic_timeConnection :
    (∀ t < (-1 : ℝ), LineModel.earlyEnd.slice timeConnection.form t = (spaceMarked 0).form) ∧
      ¬ LineModel.earlyEnd.IsAsymptotic timeConnection (spaceMarked 0) (Iic (-2)) := by
  refine ⟨fun t _ => ?_, ?_⟩
  · funext i x μ
    simp [CylindricalEnd.slice, timeConnection, steadyTimeForm, spaceMarked, zero_smul_end,
      Fin.succ_ne_zero]
  rintro ⟨-, -, -, δ, hδ, h⟩
  obtain ⟨c, hc⟩ := h () {0} isCompact_singleton (subset_univ _) 0
  have key : ∀ t ≥ (2 : ℝ), ‖generator‖ ≤ c * Real.exp (-δ * t) := fun t ht => by
    have h1 := (hc (-t) (show -t ≤ -2 by linarith) 0 rfl).1
    rw [norm_iteratedFDeriv_zero, abs_neg, abs_of_pos (show 0 < t by linarith)] at h1
    have e : steadyTimeForm (1 : Fin 3) (timeCons (-t) 0) 0 - 0 = generator := by
      simp [steadyTimeForm, LineModel.lineAtlas, timeCons, show 1 < t by linarith]
    exact (le_of_eq (congrArg norm e).symm).trans h1
  have hlim : Tendsto (fun t : ℝ => c * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c)
  exact absurd (ge_of_tendsto hlim (eventually_atTop.2 ⟨2, key⟩))
    (norm_pos_iff.2 LineModel.generator_ne_zero).not_ge

/-- **A path that does not vanish near the compact part has no extension by zero**: the value
of `endsForm` is `0`. -/
theorem endsForm_steadyPath :
    endsForm LineModel.earlyEnd LineModel.lateEnd LineModel.lineBundle steadyPath 0 = 0 := by
  rw [endsForm, dif_neg]
  rintro ⟨-, v, ⟨⟨hs, -, -, hv⟩, -, -, hoff, hl, -⟩, -⟩
  have at_zero : v.1 (0 : Fin 3) (timeCons (-1) 0) = 0 := by
    refine (hoff (0 : Fin 3) _ trivial ?_ ?_).1
    all_goals
      rintro ⟨q, hq, h⟩
      have hq0 := congrArg (fun p : Coord 4 => p 0) h
      simp [LineModel.lineCollar, LineModel.lineAtlas, timeCons] at hq0
      have hq1 := hq.1
      simp only [mem_Iio, mem_Ioi, hq0] at hq1
      linarith
  have before : ∀ t < (-1 : ℝ), v.1 (0 : Fin 3) (timeCons t 0) = generator := fun t ht => by
    have h1 : timeCons t (0 : Coord 3) ∈ LineModel.lineAtlas.domain (1 : Fin 3) :=
      show t < -1 from ht
    obtain ⟨U, ψ, hU, hzU, hsub, hψ, hm, hd, hc⟩ := LineModel.lineAtlas.exists_lift (0 : Fin 3)
      (1 : Fin 3) (timeCons t 0) trivial _ h1 rfl
    have e := hv _ _ U ψ ⟨hU, hsub, hm, hd, hc⟩ _ hzU (isFree_empty _)
    have e' : v.1 (1 : Fin 3) (timeCons t 0) = generator := (hl () t ht 0 trivial).1
    rw [hψ] at e
    simpa [LineModel.lineBundle, e'] using e.symm
  have hline : Continuous fun t : ℝ => timeCons t (0 : Coord 3) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      cases k using Fin.cases <;> simp <;> fun_prop)
  have hcont : Tendsto (fun t : ℝ => v.1 (0 : Fin 3) (timeCons t 0)) (𝓝[<] (-1)) (𝓝 0) := by
    have := ((continuousOn_univ.1 (hs (0 : Fin 3)).continuousOn).comp hline).tendsto (-1 : ℝ)
    rw [Function.comp_apply, at_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hgen : Tendsto (fun t : ℝ => v.1 (0 : Fin 3) (timeCons t 0)) (𝓝[<] (-1))
      (𝓝 generator) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (before t ht).symm)
  exact LineModel.generator_ne_zero (tendsto_nhds_unique hgen hcont)

/-- **The evaluations see every component of a 1-form at every point of a chart.** -/
theorem forall_oneFormEvals_eq_zero_iff {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} (A : BifoldAtlas 4 (𝓡 4) W S₄)
    (u : FrameOneForm A) :
    (∀ q ∈ oneFormEvals A, q u = 0) ↔ ∀ i, ∀ z ∈ A.domain i, ∀ μ, u i z μ = 0 := by
  refine ⟨fun h i z hz μ => ?_, ?_⟩
  · refine GaugeAnalysis.innerEnd_self_eq_zero ?_
    have e := h (fun v => ∑ ν, innerEnd (v i z ν) ((Pi.single μ (u i z μ) : Fin 4 → End3) ν))
      ⟨i, z, _, hz, rfl⟩
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Pi.single_eq_of_ne hν, innerEnd])
      (fun hμ => absurd (Finset.mem_univ μ) hμ), Pi.single_eq_same] at e
    exact e
  · rintro h q ⟨i, z, b, hz, rfl⟩
    simp [h i z hz, innerEnd]

end GaugeAnalysis.Excision

end
