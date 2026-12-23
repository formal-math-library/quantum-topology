/-
Directions of smooth closed curves on spheres, read off their velocities.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The direction of a change of parameter, read off the velocities

Two differentiable curves in an inner product space that differ by a change of parameter run in
the same direction as soon as their velocities at one common point differ by a positive factor.

## Main results

* `FurtherTheory.not_strictAnti_of_deriv_eq_smul`: the change of parameter is then not decreasing.
* `FurtherTheory.deriv_coe_link_ne_zero`: the velocity in the ambient space of a component of a
  link of the 3-sphere vanishes nowhere.
-/

open Filter Topology Metric
open scoped RealInnerProductSpace Manifold ContDiff

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function with positive derivative at a point is larger just to the right of it and smaller
just to the left of it. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x)
    (hd : 0 < d) : ∀ᶠ u in 𝓝[≠] x, (x < u → f x < f u) ∧ (u < x → f u < f x) := by
  filter_upwards [h.tendsto_slope (Ioi_mem_nhds hd)] with u (hu : 0 < slope f x u)
  rw [slope_def_field] at hu
  rcases div_pos_iff.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨fun _ => sub_pos.1 h₁, fun hlt => absurd (sub_pos.1 h₂) (not_lt.2 hlt.le)⟩
  · exact ⟨fun hlt => absurd (sub_neg.1 h₂) (not_lt.2 hlt.le), fun _ => sub_neg.1 h₁⟩

/-- A curve that is another one run through a decreasing change of parameter does not have, at
any point, a velocity that is a positive multiple of the non-zero velocity of the other one. -/
theorem not_strictAnti_of_deriv_eq_smul {F G : ℝ → E} {u : ℝ → ℝ} {s c : ℝ}
    (hu : Continuous u) (hFG : ∀ t, F t = G (u t)) (hF : DifferentiableAt ℝ F s)
    (hG : DifferentiableAt ℝ G (u s)) (hv : deriv G (u s) ≠ 0) (hc : 0 < c)
    (hd : deriv F s = c • deriv G (u s)) : ¬ StrictAnti u := by
  intro hanti
  set v := deriv G (u s)
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  have hφ : HasDerivAt (fun t => ⟪v, F t⟫) (c * ‖v‖ ^ 2) s := by
    have := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s hF.hasDerivAt
    simpa [Function.comp_def, hd, inner_smul_right, real_inner_self_eq_norm_sq] using this
  have hψ : HasDerivAt (fun t => ⟪v, G t⟫) (‖v‖ ^ 2) (u s) := by
    have := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (u s) hG.hasDerivAt
    simpa [Function.comp_def, v, real_inner_self_eq_norm_sq] using this
  have h₁ : ∀ᶠ t in 𝓝[>] s, ⟪v, F s⟫ < ⟪v, F t⟫ :=
    ((eventually_lt_of_hasDerivAt_pos hφ (mul_pos hc hvpos)).filter_mono (nhdsGT_le_nhdsNE s)).mp
      (eventually_mem_nhdsWithin.mono fun t ht hf => hf.1 ht)
  have hlim : Tendsto u (𝓝[>] s) (𝓝[≠] (u s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hu.tendsto s).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht => (hanti ht).ne⟩
  obtain ⟨t, hts, hlt, hgt⟩ := (eventually_mem_nhdsWithin.and
    (h₁.and (hlim.eventually (eventually_lt_of_hasDerivAt_pos hψ hvpos)))).exists
  have := hgt.2 (hanti hts)
  rw [← hFG, ← hFG] at this
  exact lt_irrefl _ (this.trans hlt)

/-- The components of a link of the 3-sphere are differentiable curves of the ambient space. -/
theorem differentiable_coe_link {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) :
    Differentiable ℝ fun t => (K i t : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp
    (K.contMDiff i))).differentiable (by simp)

/-- The velocity in the ambient space of a component of a link of the 3-sphere vanishes
nowhere. -/
theorem deriv_coe_link_ne_zero {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) (t : ℝ) :
    deriv (fun s => (K i s : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := by
  intro h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  apply K.mfderiv_ne_zero i t
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_coe_sphere
  have hcomp := mfderiv_comp t ((hc.mdifferentiable (by simp)) (K i t))
    (((K.contMDiff i).mdifferentiable (by simp)) t)
  refine ContinuousLinearMap.ext fun w => injective_mvfderiv_subtypeVal_sphere (n := 3) (K i t) ?_
  have hz : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val ∘ K i) t = 0 := by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv]
    exact h
  rw [hcomp] at hz
  have := congrArg (fun L => L w) hz
  exact this.trans (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) (K i t))).symm

end FurtherTheory
