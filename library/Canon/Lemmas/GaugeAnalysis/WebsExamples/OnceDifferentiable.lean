/-
Connections, isomorphisms and bundles on bifolds need more than one derivative.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Canon.Lemmas.GaugeAnalysis.WebsExamples.SecondOrder

/-!
# Components and changes of frames with one derivative

The function `s|s|` has a continuous derivative and is not twice differentiable at `0`.  The
components `x₀|x₀| J dx₀` and the rotation by the angle `x₀|x₀|` are therefore once continuously
differentiable, and are no bifold connection, no form and no change of frames.

* `GaugeAnalysis.WebsExamples.not_contDiffAt_mul_abs`: the function.
* `GaugeAnalysis.WebsExamples.not_isConnection_onceForm`: the components.
* `GaugeAnalysis.WebsExamples.not_isBundleIso_onceRotation`,
  `GaugeAnalysis.WebsExamples.not_bifoldBundle_onceRotation`: the rotation.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel

namespace GaugeAnalysis.WebsExamples

/-- The function `s|s|` is not twice continuously differentiable at `0`. -/
theorem not_contDiffAt_mul_abs : ¬ ContDiffAt ℝ 2 (fun t : ℝ => t * |t|) 0 := fun h => by
  simpa using deriv_eq_zero_of_mul_abs (u := fun t => t) contDiffAt_id rfl h
    (Eventually.of_forall fun _ => rfl)

/-- The components `x₀|x₀| J dx₀`. -/
def onceForm : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => if μ = 0 then (x 0 * |x 0|) • generator else 0

/-- They are once continuously differentiable. -/
theorem contDiff_one_onceForm (μ : Fin 3) : ContDiff ℝ 1 fun x => onceForm () x μ := by
  by_cases h : μ = 0
  · simp only [onceForm, h, if_true]
    exact (Real.contDiff_one_mul_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul
      contDiff_const
  · simp only [onceForm, h, if_false]
    exact contDiff_const

/-- Their component along the first axis is not smooth. -/
theorem not_contDiffOn_onceForm :
    ¬ ContDiffOn ℝ ∞ (fun x => onceForm () x 0) (univ : Set (Coord 3)) := fun h => by
  have h1 : ContDiff ℝ 2 fun t : ℝ =>
      innerEnd (onceForm () (t • EuclideanSpace.single 0 1) 0) generator := by
    have hl : ContDiff ℝ 2 fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
      contDiff_id.smul contDiff_const
    have hc := ((contDiffOn_univ.1 h).of_le (WithTop.coe_le_coe.2 le_top)).comp hl
    simp only [innerEnd]
    refine ContDiff.div_const (ContDiff.sum fun k _ => ?_) _
    exact (hc.clm_apply (contDiff_const (c := EuclideanSpace.single k (1 : ℝ)))).inner ℝ
      (contDiff_const (c := generator (EuclideanSpace.single k 1)))
  refine not_contDiffAt_mul_abs (h1.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall ?_))
  intro t
  simp [onceForm, innerEnd, generator, ofMatrix_apply, Fin.sum_univ_three, PiLp.inner_apply]

/-- **One derivative does not make a connection or a form.** -/
theorem not_isConnection_onceForm :
    ¬ trivialBundle.IsConnection onceForm ∧ ¬ trivialBundle.IsOneForm onceForm :=
  ⟨fun h => not_contDiffOn_onceForm (h.1 () 0), fun h => not_contDiffOn_onceForm (h.1 () 0)⟩

/-- The rotation by the angle `x₀|x₀|`. -/
def onceRotation : FrameZeroForm (smoothAtlas 3) :=
  fun _ x => rotation (x 0 * |x 0|)

/-- It is once continuously differentiable. -/
theorem contDiff_one_onceRotation : ContDiff ℝ 1 (onceRotation ()) := by
  have hr : ContDiff ℝ 1 rotation := contDiff_one_iff_deriv.2
    ⟨fun t => (hasDerivAt_rotation t).differentiableAt, by
      rw [funext fun t => (hasDerivAt_rotation t).deriv]
      exact continuous_const.mul
        (continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotation t).continuousAt)⟩
  exact hr.comp (Real.contDiff_one_mul_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)

/-- It is no smooth function. -/
theorem not_contDiffOn_onceRotation :
    ¬ ContDiffOn ℝ ∞ (onceRotation ()) (univ : Set (Coord 3)) := fun h => by
  have hl : ContDiff ℝ 2 fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    contDiff_id.smul contDiff_const
  have hs : ContDiff ℝ 2 fun t : ℝ => Real.sin (t * |t|) := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      ((((contDiffOn_univ.1 h).of_le (WithTop.coe_le_coe.2 le_top)).comp hl).clm_apply
        (contDiff_const (c := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))))
    rw [show (fun t : ℝ => Real.sin (t * |t|)) = fun t : ℝ => onceRotation ()
      (t • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) 2 from
        funext fun t => by simp [onceRotation, rotation, ofMatrix_apply]]
    exact this
  have ha : ContDiffAt ℝ 2 (fun t : ℝ => Real.arcsin (Real.sin (t * |t|))) 0 :=
    (Real.contDiffAt_arcsin (by simp) (by simp)).comp 0 hs.contDiffAt
  refine not_contDiffAt_mul_abs (ha.congr_of_eventuallyEq ?_)
  filter_upwards [
    ((Real.contDiff_one_mul_abs.continuous.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
    (Icc_mem_nhds (a := -(Real.pi / 2)) (b := Real.pi / 2) (by simp [Real.pi_pos])
      (by simp [Real.pi_pos])))] with t ht
  exact (Real.arcsin_sin' ht).symm

/-- **One derivative does not make an isomorphism of bundles.** -/
theorem not_isBundleIso_onceRotation : ¬ trivialBundle.IsBundleIso trivialBundle onceRotation :=
  fun h => not_contDiffOn_onceRotation (h.1 ())

/-- **Changes of frames are smooth along changes of charts**: no bundle over space in two charts
changes frames by this rotation. -/
theorem not_bifoldBundle_onceRotation :
    ¬ ∃ P : BifoldBundle doubleAtlas, ∀ x, P.transition false true x x = onceRotation () x := by
  rintro ⟨P, hP⟩
  obtain ⟨h, hh, he⟩ := P.exists_extension false true univ id
    ⟨isOpen_univ, fun _ _ => mem_univ _, fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩
  exact not_contDiffOn_onceRotation
    (hh.congr fun x _ => ((he x (mem_univ _) (isFree_empty x)).trans (hP x)).symm)

end GaugeAnalysis.WebsExamples
