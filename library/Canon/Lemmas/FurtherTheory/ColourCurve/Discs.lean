/-
Discs bounded by the meridians and the parallels of the standard surfaces.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding

/-!
# Discs bounded by the meridians and the parallels

The meridian of a handle of `F_g` bounds a disc in the handlebody `V_g` and none in the cube with
tunnels; the parallel bounds a disc in the cube with tunnels and none in the handlebody.

## Main results

* `FurtherTheory.ColourCurve.BoundsDisc V γ`: the closed curve `γ` bounds a disc in `V`.
* `FurtherTheory.ColourCurve.boundsDisc_meridianPoint`, `boundsDisc_parallelPoint`: the discs.
* `FurtherTheory.ColourCurve.not_boundsDisc_meridianPoint`, `not_boundsDisc_parallelPoint`.
-/

open Set FiniteTypeFoundations Windings HandleTwist

noncomputable section

namespace FurtherTheory.ColourCurve

variable {g : ℕ}

/-- The closed curve `γ`, run once as its parameter runs over `2π`, bounds a disc in `V`. -/
def BoundsDisc (V : Set Space) (γ : ℝ → Space) : Prop :=
  ∃ D : C(Metric.closedBall (0 : ℂ) 1, V), ∀ (w : Metric.closedBall (0 : ℂ) 1) (t : ℝ),
    (w : ℂ) = Complex.exp (t * Complex.I) → (D w : Space) = γ t

/-- A curve in the surface which bounds a disc in a set `V` has class zero in `V`. -/
theorem BoundsDisc.map_loopHomology_eq_zero {V : Set Space} {γ : ℝ → Space} (h : BoundsDisc V γ)
    {hc : Continuous γ} {hmem : ∀ t, γ t ∈ standardSurface g} {hp : γ (2 * Real.pi) = γ 0}
    (u : C(standardSurface g, V)) (hu : ∀ x, (u x : Space) = x) :
    firstHomologyMap u (loopHomology γ hc hmem hp) = 0 := by
  obtain ⟨D, hD⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hb : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  let δ : Path (⟨_, hb 0⟩ : Metric.closedBall (0 : ℂ) 1) ⟨_, hb 0⟩ :=
    { toFun := fun t => ⟨_, hb (2 * Real.pi * t)⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine (firstHomologyMap_loopClassInt u _).trans
    (loopClassInt_eq_zero_of_simplyConnected D _ ?_ δ fun t => ?_) <;>
  exact Subtype.ext ((hD _ _ rfl).trans (hu ⟨γ _, hmem _⟩).symm)

/-- The meridian of a handle bounds a disc across its solid tube. -/
theorem boundsDisc_meridianPoint (i : Fin g) :
    BoundsDisc (standardHandlebody g) (meridianPoint i) := by
  have hmem : ∀ w : Metric.closedBall (0 : ℂ) 1,
      handlePoint i 0 ((w : ℂ).im / 12) (1 / 4 + (w : ℂ).re / 12) ∈ standardHandlebody g :=
    fun w => by
      have hn := mem_closedBall_zero_iff.1 w.2
      have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hn)
      have him := (Complex.abs_im_le_norm _).trans hn
      refine ⟨abs_handlePoint_zero_le i (by simp) _ _, ?_, Or.inr ⟨?_, i, ?_⟩⟩
      · show |(w : ℂ).im / 12| ≤ 1
        rw [abs_div]
        norm_num
        linarith
      · show 0 ≤ 1 / 4 + (w : ℂ).re / 12
        linarith
      · have e := Complex.sq_norm (w : ℂ)
        rw [Complex.normSq_apply] at e
        rw [coreDistSq, handleCoord_handlePoint, sub_self, add_zero]
        show (√((0 : ℝ) ^ 2 + (1 / 4 + (w : ℂ).re / 12) ^ 2) - 1 / 4) ^ 2 +
          ((w : ℂ).im / 12) ^ 2 ≤ _
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]
        nlinarith [norm_nonneg (w : ℂ)]
  refine ⟨⟨fun w => ⟨_, hmem w⟩, by unfold handlePoint; fun_prop⟩, fun w t h => ?_⟩
  show handlePoint i 0 ((w : ℂ).im / 12) (1 / 4 + (w : ℂ).re / 12) = _
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, meridianPoint]

/-- The parallel of a handle bounds a disc over the square, outside its tube. -/
theorem boundsDisc_parallelPoint (i : Fin g) : BoundsDisc (tunnelCube g) (parallelPoint i) := by
  have hmem : ∀ w : Metric.closedBall (0 : ℂ) 1,
      parallelDisc i ((w : ℂ).re / 3, (w : ℂ).im / 3) ∈ tunnelCube g := fun w =>
    parallelDisc_mem i (by
      have hn := mem_closedBall_zero_iff.1 w.2
      have e := Complex.sq_norm (w : ℂ)
      rw [Complex.normSq_apply] at e
      simp only
      nlinarith [norm_nonneg (w : ℂ)])
  refine ⟨⟨fun w => ⟨_, hmem w⟩, by unfold parallelDisc handlePoint; fun_prop⟩, fun w t h => ?_⟩
  have e : (1 : ℝ) / 9 - (Real.cos t / 3) ^ 2 - (Real.sin t / 3) ^ 2 = 0 := by
    linear_combination (-1 / 9 : ℝ) * Real.sin_sq_add_cos_sq t
  show parallelDisc i ((w : ℂ).re / 3, (w : ℂ).im / 3) = _
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, parallelDisc, e, Real.sqrt_zero,
    sub_zero, add_zero, parallelPoint]

/-- The meridian of a handle bounds no disc in the cube with tunnels. -/
theorem not_boundsDisc_meridianPoint (i : Fin g) :
    ¬ BoundsDisc (tunnelCube g) (meridianPoint i) := fun h => by
  have h0 : meridianClass i ∈ surfaceComplement g := by
    rw [← ker_tunnelInclusion]
    exact h.map_loopHomology_eq_zero (tunnelInclusion g) fun _ => rfl
  have h1 : surfaceComplement g ≤ LinearMap.ker (winding (angleMap i)) :=
    Submodule.span_le.2 (range_subset_iff.2 fun j => core_parallelClass i j)
  have h2 : winding (angleMap i) (meridianClass i) = 0 := h1 h0
  rw [core_meridianClass, if_pos rfl] at h2
  norm_num at h2

/-- The parallel of a handle bounds no disc in the handlebody. -/
theorem not_boundsDisc_parallelPoint (i : Fin g) :
    ¬ BoundsDisc (standardHandlebody g) (parallelPoint i) := fun h => by
  have := winding_alongMap_eq_zero i
    (h.map_loopHomology_eq_zero (handlebodyInclusion g) fun _ => rfl : parallelClass i ∈ _)
  rw [along_parallelClass, if_pos rfl] at this
  norm_num at this

end FurtherTheory.ColourCurve

end
