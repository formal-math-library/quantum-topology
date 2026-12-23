/-
Maps to the circle whose collapse is the capped map of a Seifert map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertFibre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# Angles on the closure of a Seifert map

The capped map of a Seifert map is often the collapse of an angle on the closure.  Both then have
one class, and the diagonal curve is odd on the fibre of the angle.

## Main results

* `InstantonKnot.sameClassOn_collapse`: a map to the circle and its collapse have one class.
* `InstantonKnot.IsSeifertMap.isOddSurface_of_collapse`: the fibre of the angle is odd.
-/

noncomputable section

open Set Function Topology
open GaugeAnalysis GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- A map to the circle and its collapse have one class. -/
theorem sameClassOn_collapse {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {E : Y → ℂ} (hE : IsCircleMap E) :
    SameClassOn univ E fun p => collapse 1 (E p) := by
  have h1 := hE.norm_eq_one
  refine ⟨fun p => (collapse 1 (E p) * (starRingEnd ℂ) (E p)).arg,
    Continuous.continuousOn (continuous_iff_continuousAt.2 fun p => ?_), fun p _ => ?_⟩
  · have hc := hE.contMDiff.continuous.continuousAt (x := p)
    exact ContinuousAt.comp (f := fun p => collapse 1 (E p) * (starRingEnd ℂ) (E p))
      (Complex.continuousAt_arg (collapse_mul_conj_mem_slitPlane one_pos le_rfl (h1 p)))
      (((contDiffAt_collapse one_pos le_rfl (h1 p)).continuousAt.comp hc).mul
        (Complex.continuous_conj.continuousAt.comp hc))
  · have h3 := Complex.norm_mul_exp_arg_mul_I (collapse 1 (E p) * (starRingEnd ℂ) (E p))
    rw [norm_mul, RCLike.norm_conj, h1, norm_collapse one_pos le_rfl (h1 p), mul_one,
      Complex.ofReal_one, one_mul] at h3
    rw [h3, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- **The fibre of an angle on the closure is odd** for the diagonal curve, if the angle is the
first coordinate of the torus and its collapse is the capped map of a Seifert map. -/
theorem IsSeifertMap.isOddSurface_of_collapse (h : IsSeifertMap T F 1 θ) {E : Closed T → ℂ}
    (hE : IsCircleMap E) (hr : ∀ y : piece, E ((gluing T).inr y) = (torusCoord 0 y.1 : ℂ))
    (hc : ∀ p, cappedDual T 1 θ p = collapse 1 (E p)) {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    IsOddSurface (range (middleCircle T .id)) E (g + 1) := by
  have h1 (p : Closed T) : cappedDual T 1 θ p = 1 ↔ E p = 1 := by
    rw [hc, collapse_eq_one_iff one_pos le_rfl (hE.norm_eq_one p)]
  have h2 (z : Circle) : E (middleCircle T .id z) = z :=
    (hr _).trans (congrArg _ (torusCoord_zero _ _ _))
  refine ⟨hE, fun y hy h0 => ?_, ?_,
    isTransverseCurve_middleCircle T .id hE.contMDiff fun t ht => ⟨1, one_ne_zero, ?_⟩, ?_⟩
  · refine mfderiv_ne_zero_of_angularForm_ne_zero
      (h.angularForm_cappedDual_ne_zero ((h1 y).2 hy)) ?_
    rw [funext hc]
    have h3 := mfderiv_comp y ((contDiffAt_collapse one_pos le_rfl
      (hE.norm_eq_one y)).differentiableAt (by simp)).mdifferentiableAt
      (hE.contMDiff.mdifferentiable (by simp) y)
    exact h3.trans (by rw [h0]; exact ContinuousLinearMap.comp_zero _)
  · exact (ext h1 : {p | cappedDual T 1 θ p = 1} = _) ▸ h.isOfType_cappedDual hg
  · simp only [h2] at ht ⊢
    have h3 : (fun s : ℝ => (Circle.exp s : ℂ).im) = Real.sin := funext fun s => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [h3]
    refine (Real.hasDerivAt_sin t).congr_deriv ?_
    rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, ht, Complex.one_re]
  · rw [ncard_range_middleCircle_inter T .id (z₀ := 1) fun z => by rw [h2, Circle.coe_eq_one]]
    exact odd_one

end FurtherProofs.InstantonKnot

end
