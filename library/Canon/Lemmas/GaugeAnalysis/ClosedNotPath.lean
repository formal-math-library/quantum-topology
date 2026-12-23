/-
Families of connections of the torus which are no paths.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.Manifold.TorusCoefficients
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Families that are no paths

A family with a corner in time is continuous and is no path, and neither is a family that is
smooth in the time at every point and in the point at every time, but not continuous in both
together: a path is smooth in time and point together.

* `GaugeAnalysis.ClosedNotPath.not_isPath_corner`: the corner.
* `GaugeAnalysis.ClosedNotPath.not_isPath_separate`: the separately smooth family.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.ClosedNotPath

/-- The constant form `(i, 0, 0)` times a function of the point. -/
def scalarForm (f : Manifold.FlatTorus 3 → ℝ) : Form (Manifold.FlatTorus 3) :=
  fun a x => if a = 0 then f x • SingularInstanton.imUnit 0 else 0

/-- The corner `|t - 1/2| + t - 1/2`, from `0` at the time `0` to `1` at the time `1`. -/
def corner (t : ℝ) : Form (Manifold.FlatTorus 3) :=
  scalarForm fun _ => |t - 1 / 2| + (t - 1 / 2)

/-- **A corner in time is no path.** -/
theorem not_isPath_corner : ¬ IsPath (0 : Form (Manifold.FlatTorus 3)) (scalarForm 1) corner := by
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ => (corner t 0 0).imI) (1 / 2) := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => corner t 0 0 :=
      ((h.2.2.2 0).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    exact ((((LinearMap.toContinuousLinearMap
      ({ toFun := fun q : ℍ[ℝ] => q.imI, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : ℍ[ℝ] →ₗ[ℝ] ℝ)).contDiff).comp h1).differentiable
      (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun t : ℝ => |t - 1 / 2|) (1 / 2) := by
    refine (hd.sub (differentiableAt_id.sub_const (1 / 2 : ℝ))).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp [corner, scalarForm, show (SingularInstanton.imUnit 0).imI = 1 from rfl]
  have h3 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have := DifferentiableAt.comp (0 : ℝ) (g := fun t : ℝ => |t - 1 / 2|)
      (f := fun t => t + 1 / 2) (by simpa using h2) (differentiableAt_id.add_const (1 / 2 : ℝ))
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero h3

/-- The sine of the first coordinate. -/
def wave (x : Manifold.FlatTorus 3) : ℝ :=
  (Manifold.FlatTorus.torusPhase ![1, 0, 0] x).im

/-- The family `t s / (t² + s²)` for the sine `s` of the first coordinate. -/
def separate (t : ℝ) : Form (Manifold.FlatTorus 3) :=
  scalarForm fun x => t * wave x / (t ^ 2 + wave x ^ 2)

/-- Each of its values is a connection. -/
theorem isConnection_separate (t : ℝ) : IsConnection (separate t) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => t * wave x / (t ^ 2 + wave x ^ 2) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using contMDiff_const
    · have hc : ContDiff ℝ ∞ fun s : ℝ => t * s / (t ^ 2 + s ^ 2) :=
        (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
          fun s => by positivity
      exact hc.comp_contMDiff (Manifold.FlatTorus.contMDiff_im_torusPhase _)
  refine fun a => ⟨?_, fun x => ?_⟩
  · by_cases ha : a = 0
    · subst ha
      exact hs.smul (contMDiff_const (c := SingularInstanton.imUnit 0))
    · rw [show separate t a = fun _ => 0 from funext fun x => if_neg ha]
      exact contMDiff_const
  · by_cases ha : a = 0 <;>
      simp [separate, scalarForm, ha, show (SingularInstanton.imUnit 0).re = 0 from rfl]

/-- At each point it is smooth in the time. -/
theorem contDiff_separate (a : Fin 3) (x : Manifold.FlatTorus 3) :
    ContDiff ℝ ∞ fun t => separate t a x := by
  by_cases ha : a = 0
  · simp only [separate, scalarForm, ha, if_true]
    rcases eq_or_ne (wave x) 0 with h | h
    · simpa [h] using contDiff_const
    · have hc : ContDiff ℝ ∞ fun t : ℝ => t * wave x / (t ^ 2 + wave x ^ 2) :=
        (contDiff_id.mul contDiff_const).div ((contDiff_id.pow 2).add contDiff_const)
          fun t => by positivity
      exact hc.smul contDiff_const
  · simp only [separate, scalarForm, ha, if_false]
    exact contDiff_const

/-- **A separately smooth family need not be a path.** -/
theorem not_isPath_separate :
    ¬ IsPath (0 : Form (Manifold.FlatTorus 3)) (separate 1) separate := by
  intro h
  let p : ℝ → Manifold.FlatTorus 3 := fun r =>
    Manifold.FlatTorus.proj (WithLp.toLp 2 ![r, 0, 0])
  have hp : Continuous p := Manifold.FlatTorus.continuous_proj.comp (by fun_prop)
  have hw : ∀ r, wave (p r) = Real.sin (2 * Real.pi * r) := fun r => by
    simp [p, wave, Manifold.FlatTorus.torusPhase_proj, Fin.sum_univ_three, Complex.exp_im]
  have hc : Continuous fun r : ℝ => (separate (Real.sin (2 * Real.pi * r)) 0 (p r)).imI :=
    Quaternion.continuous_imI.comp (((h.2.2.2 0).continuous).comp
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).prodMk hp))
  have hval : (fun r : ℝ => (separate (Real.sin (2 * Real.pi * r)) 0 (p r)).imI) =ᶠ[𝓝[≠] 0]
      fun _ => (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
      (show (-1 / 4 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num))] with r hr hr'
    have hne : Real.sin (2 * Real.pi * r) ≠ 0 := by
      have hr0 : r ≠ 0 := hr
      intro h0
      have := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos, hr'.1])
        (by nlinarith [Real.pi_pos, hr'.2])).1 h0
      exact hr0 (by simpa [Real.pi_ne_zero] using this)
    simp [separate, scalarForm, hw, show (SingularInstanton.imUnit 0).imI = 1 from rfl]
    field_simp
    ring
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hhalf : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 _) := hlim.congr' hval
  have := tendsto_nhds_unique hhalf tendsto_const_nhds
  simp [separate, scalarForm, p] at this

end GaugeAnalysis.ClosedNotPath

end
