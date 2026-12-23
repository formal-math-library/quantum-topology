/-
Smoothly embedded spheres read in the two charts of the Riemann sphere.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Spheres in a manifold with boundary

A sphere in a manifold with boundary is recorded as a map of the one-point compactification of the
plane which is an embedding and is smooth in the two charts `z` and `1 / z`.

## Main definitions and results

* `Kirby.ExoticTrace.infChart`: the chart at infinity.
* `Kirby.ExoticTrace.GoodAt`: smooth with injective differential at a point.
* `Kirby.ExoticTrace.InteriorSphere`: spheres in the interior.
* `Kirby.ExoticTrace.InteriorSphere.map`: the image under a diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

/-- The chart at infinity of the one-point compactification of the plane, `w ↦ 1 / w`. -/
def infChart (w : ℂ) : OnePoint ℂ := if w = 0 then OnePoint.infty else ↑(w⁻¹)

/-- The chart at infinity sends zero to infinity. -/
theorem infChart_zero : infChart 0 = OnePoint.infty := if_pos rfl

/-- The chart at infinity away from zero. -/
theorem infChart_of_ne_zero {w : ℂ} (hw : w ≠ 0) : infChart w = ↑(w⁻¹) := if_neg hw

/-- A function on the sphere is continuous if it is so in the two charts. -/
theorem continuous_of_charts {X : Type*} [TopologicalSpace X] {f : OnePoint ℂ → X}
    (h1 : Continuous fun z : ℂ => f z) (h2 : ContinuousAt (f ∘ infChart) 0) : Continuous f := by
  refine (OnePoint.continuous_iff f).2 ⟨?_, h1⟩
  have h3 : Tendsto (fun z : ℂ => (f ∘ infChart) z⁻¹) (Bornology.cobounded ℂ)
      (𝓝 ((f ∘ infChart) 0)) := h2.tendsto.comp tendsto_inv₀_cobounded
  rw [Metric.cobounded_eq_cocompact] at h3
  rw [coclosedCompact_eq_cocompact]
  rw [comp_apply, infChart_zero] at h3
  refine h3.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  rw [comp_apply, infChart_of_ne_zero (inv_ne_zero hz), inv_inv]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `f` is smooth with injective differential at `x`. -/
def GoodAt (f : E → W) (x : E) : Prop :=
  ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ f x ∧ Injective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) f x)

/-- Being good at a point depends on the germ alone. -/
theorem GoodAt.congr {f g : E → W} {x : E} (h : GoodAt f x) (e : g =ᶠ[𝓝 x] f) : GoodAt g x :=
  ⟨h.1.congr_of_eventuallyEq e, by rw [e.mfderiv_eq]; exact h.2⟩

/-- A good map after a smooth map with injective differential is good. -/
theorem GoodAt.comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : E → W}
    {h : E' → E} {x : E'} (hg : GoodAt g (h x)) (hh : ContDiffAt ℝ ∞ h x)
    (hd : Injective (fderiv ℝ h x)) : GoodAt (g ∘ h) x := by
  refine ⟨hg.1.comp x hh.contMDiffAt, ?_⟩
  rw [mfderiv_comp x (hg.1.mdifferentiableAt (by simp))
    (hh.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hg.2.comp hd

/-- A sphere smoothly embedded in the interior. -/
structure InteriorSphere (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] where
  /-- The map of the sphere. -/
  toFun : OnePoint ℂ → W
  /-- It is an immersion in the plane. -/
  goodAt_coe : ∀ z : ℂ, GoodAt (fun z : ℂ => toFun z) z
  /-- It is an immersion at infinity. -/
  goodAt_inf : GoodAt (toFun ∘ infChart) 0
  /-- It is injective. -/
  injective : Injective toFun
  /-- It lies in the interior. -/
  mem_interior : ∀ x, (𝓡∂ 4).IsInteriorPoint (toFun x)

namespace InteriorSphere

/-- The map of a sphere is continuous. -/
theorem continuous (S : InteriorSphere W) : Continuous S.toFun :=
  continuous_of_charts (continuous_iff_continuousAt.2 fun z => (S.goodAt_coe z).1.continuousAt)
    S.goodAt_inf.1.continuousAt

variable {W' : Type*} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']

/-- A diffeomorphism carries spheres to spheres. -/
def map (S : InteriorSphere W) (h : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') : InteriorSphere W' where
  toFun := h ∘ S.toFun
  goodAt_coe z := by
    refine ⟨h.contMDiff.contMDiffAt.comp z (S.goodAt_coe z).1, ?_⟩
    rw [show (fun z : ℂ => (h ∘ S.toFun) z) = h ∘ fun z : ℂ => S.toFun z from rfl,
      mfderiv_comp z (h.mdifferentiable (by simp) _)
        ((S.goodAt_coe z).1.mdifferentiableAt (by simp))]
    exact (h.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (S.goodAt_coe z).2
  goodAt_inf := by
    refine ⟨h.contMDiff.contMDiffAt.comp 0 S.goodAt_inf.1, ?_⟩
    rw [comp_assoc, mfderiv_comp 0 (h.mdifferentiable (by simp) _)
      (S.goodAt_inf.1.mdifferentiableAt (by simp))]
    exact (h.mfderivToContinuousLinearEquiv (by simp) _).injective.comp S.goodAt_inf.2
  injective := h.injective.comp S.injective
  mem_interior x := ((h.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (S.mem_interior x)

end InteriorSphere

end Kirby.ExoticTrace

end
