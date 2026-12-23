/-
Two linked tubes in the flat three-torus and the traces of the holonomies round them.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples
import Canon.Lemmas.GaugeAnalysis.TwistedTorus
import Canon.Lemmas.InstantonFloer.Admissible.TorusModel

/-!
# Two linked tubes

In the flat three-torus `ℝ³ / ℤ³` let the first tube be straight along the first coordinate, and let
the second wind once round it.  The trace of the holonomy round the circles of a tube is a cylinder
function.

## Main definitions

* `FurtherNotions.InstantonFloer.LinkedTubes.point`: the tubes over the space.
* `FurtherNotions.InstantonFloer.LinkedTubes.tube`: the cylinder functions.
* `FurtherNotions.InstantonFloer.LinkedTubes.loopIntegral`: the integrals of one-forms round the
  circles.
-/

open scoped Manifold ContDiff
open Set MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open InstantonFloer.Admissible.TorusModel hiding bundle
open Manifold.FlatTorus (proj)
open CylinderExamples (traceFun traceFun_eq traceFun_conj densityBump density_eq_zero)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-- The circle through the point `y` of the disc over the space: for `k = 0` it is straight, for
`k = 1` it winds once round the straight ones. -/
def point (k : Fin 2) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Coord 3 :=
  !₂[t / (2 * Real.pi), 1 / 2 + k / 4 * Real.cos t + y 0 / 16,
    1 / 2 + k / 4 * Real.sin t + y 1 / 16]

/-- The velocity of the circles. -/
def velocity (k : Fin 2) (t : ℝ) : Fin 3 → ℝ :=
  ![1 / (2 * Real.pi), -(k / 4 * Real.sin t), k / 4 * Real.cos t]

theorem contDiff_point (k : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  have h (j : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 j :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ) (i := j)).comp contDiff_snd
  fin_cases i
  · exact contDiff_fst.div_const _
  · exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst))).add
      ((h 0).div_const _)
  · exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).add
      ((h 1).div_const _)

/-- The derivative of the tube. -/
theorem fderiv_point (k : Fin 2) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2) (t, y) v =
      !₂[v.1 * velocity k t 0, v.1 * velocity k t 1 + v.2 0 / 16,
        v.1 * velocity k t 2 + v.2 1 / 16] := by
  have hd := (((contDiff_point k).differentiable (by simp)) (t, y)).hasFDerivAt
  have key : ∀ i, fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2 i) (t, y) v =
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2) (t, y) v i := fun i =>
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (t, y) hd).fderiv) v
  have c : ∀ j : Fin 2, HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 j)
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (t, y) := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (t, y) :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  refine coord_ext fun i => ?_
  rw [← key i]
  fin_cases i
  · have e : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2 0) _ (t, y) :=
      hf.mul_const (2 * Real.pi)⁻¹
    simp [e.fderiv, velocity, mul_comm]
  · have e : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2 1) _ (t, y) :=
      ((hf.cos.const_mul (k / 4 : ℝ)).const_add (1 / 2)).add ((c 0).mul_const (16 : ℝ)⁻¹)
    simp [e.fderiv, velocity]
    ring
  · have e : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2 2) _ (t, y) :=
      ((hf.sin.const_mul (k / 4 : ℝ)).const_add (1 / 2)).add ((c 1).mul_const (16 : ℝ)⁻¹)
    simp [e.fderiv, velocity]
    ring

/-- The tubes are immersed. -/
theorem injective_mfderiv_proj_point (k : Fin 2) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (proj (point k p.1 p.2) : Torus)) (t, y)) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (proj : Coord 3 → Torus) (point k t y) :=
    (Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
  have h2 := ((contDiff_point k).differentiable (by simp)) (t, y)
  have h3 := mfderiv_comp (t, y) h1 h2.mdifferentiableAt
  have h4 : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (proj (point k p.1 p.2) : Torus)) =
      proj ∘ fun p => point k p.1 p.2 := rfl
  rw [h4, h3, Manifold.FlatTorus.mfderiv_proj, mfderiv_eq_fderiv]
  refine (injective_iff_map_eq_zero (fderiv ℝ
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => point k p.1 p.2) (t, y))).2 fun v hv => ?_
  rw [fderiv_point] at hv
  have e0 := congrArg (fun z : Coord 3 => z 0) hv
  have e1 := congrArg (fun z : Coord 3 => z 1) hv
  have e2 := congrArg (fun z : Coord 3 => z 2) hv
  have hπ := Real.pi_ne_zero
  simp [velocity, hπ] at e0 e1 e2
  simp only [e0, zero_mul, neg_zero, zero_add, div_eq_zero_iff, OfNat.ofNat_ne_zero,
    or_false] at e1 e2
  refine Prod.ext e0 (PiLp.ext fun j => ?_)
  fin_cases j
  exacts [e1, e2]

/-- **The trace of the holonomy** round the circles of a tube as a cylinder function. -/
def tube (w : Set Torus) (k : Fin 2) : CylinderDatum atlas univ w where
  l := 1
  q _ t y := proj (point k t y)
  marked _ := false
  h v := traceFun (v.2 0)
  μ := densityBump.normed volume
  contMDiff_q _ := (Manifold.FlatTorus.contMDiff_proj ∞).comp (contDiff_point k).contMDiff
  periodic_q _ y t := by
    refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    have hπ := Real.pi_ne_zero
    fin_cases i
    · exact ⟨-1, by simp [point]; field_simp; ring⟩
    · exact ⟨0, by simp [point]⟩
    · exact ⟨0, by simp [point]⟩
  immersion_q _ t y _ := injective_mfderiv_proj_point k t y
  regular_q _ _ _ _ := id
  marked_q _ _ _ h := Bool.noConfusion h
  base_q _ _ _ _ := rfl
  contDiff_h := by
    simp only [traceFun_eq]
    refine ContDiff.sum fun j _ => ?_
    exact (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := j)).comp
      (((contDiff_apply ℝ End3 (0 : Fin 1)).comp contDiff_snd).clm_apply contDiff_const)
  invariant_h g R hg u v := traceFun_conj hg (v 0)
  contDiff_μ := densityBump.contDiff_normed
  nonneg_μ _ := densityBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun _ => density_eq_zero⟩
  integral_μ := densityBump.integral_normed

/-- The integral of a one-form with the components `f` round the circle through `y`. -/
def loopIntegral (k : Fin 2) (f : Fin 3 → Coord 3 → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, ∑ μ, velocity k t μ * f μ (point k t y)

/-- The first coordinates of a one-form over the space: those which the half turn along the first
period keeps. -/
def axial (b : FrameOneForm atlas) (μ : Fin 3) (x : Coord 3) : ℝ :=
  TwistedTorus.coordinate 0 (b x x μ)

end FurtherNotions.InstantonFloer.LinkedTubes
