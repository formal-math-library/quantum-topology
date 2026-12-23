/-
Turns of the circles of the torus by angles that depend on the circle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Shear
import Canon.Lemmas.Manifold.Orientation.Family
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Turns of the circles of the torus

A smooth function `w` of period one turns each circle `x₀ = t` of the torus `ℝ² / ℤ²` by `w t` full
turns.  On the sphere such a map is a turn about the axis by an angle that depends on the height.

## Main definitions

* `LevelVacua.sliceTurn`: the turns, times a real factor.
* `LevelVacua.sliceDiffeo`: the turns as diffeomorphisms.

## Main results

* `LevelVacua.preserves_sliceDiffeo`: they preserve the orientation.
* `LevelVacua.rotate_sphPt`: a turn of the sphere in spherical coordinates.
-/

noncomputable section

open BordismB.SphereTorus FarTopology.PlumbedTorus
open Manifold (FlatTorus)
open scoped Manifold ContDiff Topology Real

namespace LevelVacua

variable {w : ℝ → ℝ} {r : ℝ}

/-- Smooth functions of period one are smooth functions of the first coordinate of the torus. -/
theorem contMDiff_slice (hw : ContDiff ℝ ∞ w) (hp : ∀ t, w (Int.fract t) = w t) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y : FlatTorus 2 => w (FlatTorus.lift y 0) := by
  rw [FlatTorus.contMDiff_iff_contDiff_comp_proj,
    show (fun y : FlatTorus 2 => w (FlatTorus.lift y 0)) ∘ FlatTorus.proj = fun z => w (z 0) from
      funext fun z => (congrArg w (lift_proj_apply z 0)).trans (hp _)]
  exact hw.comp (contDiff_euclidean.1 contDiff_id 0)

/-- The turn of each circle `x₀ = t` of the torus by `r w(t)` full turns. -/
def sliceTurn (w : ℝ → ℝ) (r : ℝ) (y : FlatTorus 2) : FlatTorus 2 :=
  FlatTorus.addDiffeo
    (FlatTorus.proj ((r * w (FlatTorus.lift y 0)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) y

/-- The turns in the coordinates of the plane. -/
theorem sliceTurn_proj (hp : ∀ t, w (Int.fract t) = w t) (r : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sliceTurn w r (FlatTorus.proj z) =
      FlatTorus.proj ((r * w (z 0)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + z) := by
  rw [sliceTurn, lift_proj_apply, hp, FlatTorus.addDiffeo_apply, ← FlatTorus.proj_add]

/-- The turns depend smoothly on the factor and the point. -/
theorem contMDiff_sliceTurn (hw : ContDiff ℝ ∞ w) (hp : ∀ t, w (Int.fract t) = w t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × FlatTorus 2 => sliceTurn w p.1 p.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × FlatTorus 2 => p.1 * w (FlatTorus.lift p.2 0) :=
    contMDiff_fst.mul ((contMDiff_slice hw hp).comp contMDiff_snd)
  exact (FlatTorus.contMDiff_addDiffeo_smul (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).comp
    (h.prodMk contMDiff_snd)

/-- The circles whose angle is zero are not turned. -/
theorem sliceTurn_eq_self {y : FlatTorus 2} (h : r * w (FlatTorus.lift y 0) = 0) :
    sliceTurn w r y = y := by
  rw [sliceTurn, h, zero_smul, FlatTorus.proj_zero, FlatTorus.addDiffeo_zero]
  rfl

/-- The opposite turn undoes a turn. -/
theorem sliceTurn_sliceTurn (hp : ∀ t, w (Int.fract t) = w t) {r' : ℝ} (h : r' = -r)
    (y : FlatTorus 2) : sliceTurn w r' (sliceTurn w r y) = y := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective y
  rw [sliceTurn_proj hp, sliceTurn_proj hp]
  simp [h]

/-- The turns as diffeomorphisms. -/
def sliceDiffeo (hw : ContDiff ℝ ∞ w) (hp : ∀ t, w (Int.fract t) = w t) (r : ℝ) :
    Diffeomorph (𝓡 2) (𝓡 2) (FlatTorus 2) (FlatTorus 2) ∞ where
  toFun := sliceTurn w r
  invFun := sliceTurn w (-r)
  left_inv := sliceTurn_sliceTurn hp rfl
  right_inv := sliceTurn_sliceTurn hp (neg_neg r).symm
  contMDiff_toFun := (contMDiff_sliceTurn hw hp).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_sliceTurn hw hp).comp (contMDiff_const.prodMk contMDiff_id)

/-- The turns preserve the orientation of the torus. -/
theorem preserves_sliceDiffeo (hw : ContDiff ℝ ∞ w) (hp : ∀ t, w (Int.fract t) = w t) (r : ℝ) :
    (FlatTorus.orientation 2).Preserves (FlatTorus.orientation 2) (sliceDiffeo hw hp r) :=
  Manifold.Orientation.preserves_of_family (F := sliceTurn w) (FlatTorus.orientation 2)
    (contMDiff_sliceTurn hw hp)
    (fun t p => ((sliceDiffeo hw hp t).mfderivToContinuousLinearEquiv (by simp) p).bijective)
    (by
      rw [show sliceTurn w 0 = id from funext fun y => sliceTurn_eq_self (zero_mul _)]
      exact (FlatTorus.orientation 2).preserves_diffeomorph_refl) r

/-- A turn of the sphere about its axis in spherical coordinates. -/
theorem rotate_sphPt (f : ℝ → ℝ) (t s : ℝ) :
    rotate f (sphPt !₂[t, s]) = sphPt !₂[t, f (Real.cos (π * t)) / (2 * π) + s] := by
  have h : 2 * π * (f (Real.cos (π * t)) / (2 * π) + s) = f (Real.cos (π * t)) + 2 * π * s := by
    field_simp
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change rotateVec f (sphPt !₂[t, s]).1 i = _
  rw [coe_sphPt, coe_sphPt]
  fin_cases i
  · simp [rotateVec, h, Real.cos_add]
    ring
  · simp [rotateVec, h, Real.sin_add]
    ring
  · simp [rotateVec]

end LevelVacua

end
