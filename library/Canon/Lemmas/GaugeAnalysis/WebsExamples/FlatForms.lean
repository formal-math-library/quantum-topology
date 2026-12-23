/-
Forms on the flat cylinder with values along the generator.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder

/-!
# Forms on the flat cylinder

On the line times space, at the trivial connection, the forms `f(t) J dt` and `f(t) J dx` and an
anti-self-dual 2-form `f(t) J (dt dx - dy dz)`, for the tests of the linearised equation of a
cobordism.

## Main results

* `GaugeAnalysis.WebsExamples.covCurl_timeForm`, `GaugeAnalysis.WebsExamples.covAdjoint_timeForm`: the
  derivatives of `f(t) J dt`.
* `GaugeAnalysis.WebsExamples.isConnection_timeForm`, `GaugeAnalysis.WebsExamples.curvature_timeForm`:
  `f(t) J dt` is a flat connection.
* `GaugeAnalysis.WebsExamples.isTwoForm_antiSelfDualForm`: the 2-form is a form.
* `GaugeAnalysis.WebsExamples.not_isExpSmall_of_eq`: a path that stays at `J` does not decay.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open InstantonWeb.FlatCylinder

open Classical in
/-- The form `f(t) J dt` on the cylinder. -/
def timeForm (f : ℝ → ℝ) : FrameOneForm lineCharts :=
  fun j z μ => if z 0 ∈ window j ∧ μ = 0 then f (z 0) • generator else 0

/-- It is a 1-form of the trivial bundle. -/
theorem isOneForm_timeForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    lineTrivial.IsOneForm (timeForm f) := by
  refine ⟨fun j μ => ?_, fun j z hz => funext fun μ => if_neg fun h => hz ⟨h.1, trivial⟩,
    fun j z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · by_cases hμ : μ = 0
    · refine (ContDiffOn.congr (f := fun z : Coord 4 => f (z 0) • generator) ?_
        fun z hz => if_pos ⟨hz.1, hμ⟩)
      exact ((hf.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
        (E := fun _ : Fin 4 => ℝ))).smul contDiff_const).contDiffOn
    · exact contDiffOn_const.congr fun z _ => if_neg fun h => hμ h.2
  · unfold timeForm
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · obtain ⟨e, e'⟩ := lineCharts_lift hl hr
    have hi : r 0 ∈ window i := (hl.2.1 hr).1
    have hj : r 0 ∈ window j := e ▸ (hl.2.2.1 hr).1
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [e, e', timeForm, hi, hj, lineTrivial, Matrix.one_apply, zero_smul_end]
    · simp [e, e', timeForm, hi, hj, lineTrivial, Matrix.one_apply, zero_smul_end, hμ, hμ.symm]

/-- The form `f(t) J dx` is a 1-form of the trivial bundle. -/
theorem isOneForm_pathForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    lineTrivial.IsOneForm (pathForm f 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := isConnection_pathForm hf 0
  refine ⟨h1, h2, h3, fun i j U ψ hl r hr hfree μ => ?_⟩
  have h := h4 i j U ψ hl r hr hfree μ
  simpa [pderiv, lineTrivial] using h

/-- The form of the zero function is zero. -/
theorem pathForm_zero (j : Option Bool) (z : Coord 4) (μ : Fin 4) :
    pathForm (fun _ => 0) 0 j z μ = 0 := by
  simp [pathForm, zero_smul_end]

/-- The partial derivatives of `f(t) J dt`. -/
theorem pderiv_timeForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {j : Option Bool} {z : Coord 4}
    (hz : z 0 ∈ window j) (κ μ : Fin 4) :
    pderiv κ (fun y => timeForm f j y μ) z =
      (if κ = 0 ∧ μ = 0 then deriv f (z 0) else 0) • generator := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · have ev : (fun y => timeForm f j y 0) =ᶠ[𝓝 z] fun y => f (y 0) • generator := by
      filter_upwards [((isOpen_window j).preimage (PiLp.continuous_apply 2 _ 0)).mem_nhds hz] with
        y hy using if_pos ⟨hy, rfl⟩
    have h := (((hf.differentiable (by simp)) (z 0)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).smul_const generator
    rw [pderiv, ev.fderiv_eq]
    erw [h.fderiv]
    rcases eq_or_ne κ 0 with rfl | hκ
    · simp
    · simp [hκ, hκ.symm, zero_smul_end]
  · have e : (fun y => timeForm f j y μ) = fun _ => (0 : End3) :=
      funext fun y => if_neg fun h => hμ h.2
    simp [e, pderiv, hμ, zero_smul_end]

/-- At the trivial connection `f(t) J dt` is closed. -/
theorem covCurl_timeForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {j : Option Bool} {z : Coord 4}
    (hz : z 0 ∈ window j) (μ ν : Fin 4) :
    covCurl (pathForm (fun _ => 0) 0) (timeForm f) j z μ ν = 0 := by
  simp only [covCurl, pathForm_zero, pderiv_timeForm hf hz]
  simp [and_comm]

/-- The adjoint of the derivative of `f(t) J dt` is `-f'(t) J`. -/
theorem covAdjoint_timeForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {j : Option Bool} {z : Coord 4}
    (hz : z 0 ∈ window j) :
    covAdjoint lineFlat (pathForm (fun _ => 0) 0) (timeForm f) j z =
      (-deriv f (z 0)) • generator := by
  have hr : ∀ μ, raised lineFlat (timeForm f) j μ = fun y => timeForm f j y μ := fun μ =>
    funext fun y => by
      simp [raised, flatLineMetric, Matrix.one_apply, ite_smul, zero_smul_end]
  simp only [covAdjoint, hr, pderiv_timeForm hf hz, pathForm_zero]
  simp [flatLineMetric, zero_smul_end]
  module

/-- The form `f(t) J dt` is a connection on the trivial bundle. -/
theorem isConnection_timeForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    lineTrivial.IsConnection (timeForm f) := by
  obtain ⟨h1, h2, h3, h4⟩ := isOneForm_timeForm hf
  refine ⟨h1, h2, h3, fun i j U ψ hl r hr hfree μ => ?_⟩
  have h := h4 i j U ψ hl r hr hfree μ
  simpa [pderiv, lineTrivial] using h

/-- The marked connection `f(t) J dt`. -/
def timeMarked {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : MarkedConnection lineCharts univ ∅ where
  bundle := lineTrivial
  form := timeForm f
  isConnection := isConnection_timeForm hf
  spin := lineLift
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- It is flat. -/
theorem curvature_timeForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {j : Option Bool} {z : Coord 4}
    (hz : z 0 ∈ window j) (μ ν : Fin 4) : curvature (timeForm f) j z μ ν = 0 := by
  simp only [curvature, pderiv_timeForm hf hz]
  rcases eq_or_ne μ 0 with rfl | hμ <;> rcases eq_or_ne ν 0 with rfl | hν <;>
    simp [timeForm, zero_smul_end, *]

/-- The signs of `dt dx - dy dz`. -/
def antiSelfDualSigns : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]

open Classical in
/-- The 2-form `f(t) J (dt dx - dy dz)` on the cylinder. -/
def antiSelfDualForm (f : ℝ → ℝ) : FrameTwoForm lineCharts :=
  fun j z μ ν => if z 0 ∈ window j then (f (z 0) * antiSelfDualSigns μ ν) • generator else 0

/-- The signs are skew. -/
theorem antiSelfDualSigns_swap (μ ν : Fin 4) :
    antiSelfDualSigns ν μ = -antiSelfDualSigns μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [antiSelfDualSigns]

/-- It is a 2-form of the trivial bundle. -/
theorem isTwoForm_antiSelfDualForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    lineTrivial.IsTwoForm (antiSelfDualForm f) := by
  refine ⟨fun j μ ν => ?_, fun j z hz => ?_, fun j z μ ν => ?_, fun j z μ ν => ?_,
    fun i j U ψ hl r hr _ μ ν => ?_⟩
  · refine (ContDiffOn.congr
      (f := fun z : Coord 4 => (f (z 0) * antiSelfDualSigns μ ν) • generator) ?_
      fun z hz => if_pos hz.1)
    exact (((hf.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
      (E := fun _ : Fin 4 => ℝ))).mul contDiff_const).smul contDiff_const).contDiffOn
  · exact funext fun μ => funext fun ν => if_neg fun h => hz ⟨h, trivial⟩
  · unfold antiSelfDualForm
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · unfold antiSelfDualForm
    split
    · rw [antiSelfDualSigns_swap μ ν]
      module
    · rw [neg_zero]
  · obtain ⟨e, e'⟩ := lineCharts_lift hl hr
    have hi : r 0 ∈ window i := (hl.2.1 hr).1
    have hj : r 0 ∈ window j := e ▸ (hl.2.2.1 hr).1
    simp [e, e', antiSelfDualForm, hi, hj, lineTrivial, Matrix.one_apply, zero_smul_end, ite_smul]

/-- A path whose first component in space is `J` from the time `1` on does not decay. -/
theorem not_isExpSmall_of_eq {u : ℝ → FramePair (smoothAtlas 3)}
    (h : ∀ t, 1 < t → (u t).2 () 0 0 = generator) : ¬ IsExpSmall (Ici 2) u := by
  rintro ⟨δ, hδ, hb⟩
  obtain ⟨K, hK⟩ := hb () {0} isCompact_singleton (subset_univ _) 0
  have hg : 0 < ‖generator‖ := norm_pos_iff.2 fun e => by
    have := congrArg (fun v : End3 => v (EuclideanSpace.single 1 1) 2) e
    simp [generator, ofMatrix_apply] at this
  have hb' : ∀ t, 2 ≤ t → ‖generator‖ ≤ K * Real.exp (-δ * t) := fun t ht => by
    have h1 := (hK t ht 0 rfl).2 0
    rw [norm_iteratedFDeriv_zero] at h1
    simpa [h t (by linarith), abs_of_nonneg (show (0 : ℝ) ≤ t by linarith)] using h1
  have hlim : Tendsto (fun t => K * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -δ < 0 by linarith))).const_mul K
  exact not_le.2 hg (ge_of_tendsto hlim ((eventually_ge_atTop 2).mono hb'))

end GaugeAnalysis.WebsExamples

end
