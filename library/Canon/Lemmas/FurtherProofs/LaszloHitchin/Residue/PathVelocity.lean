/-
The velocity of a path in Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.MarkingPath

/-!
# The velocity of a path in Teichmüller space

The maps of the half-plane from the first point of a path in Teichmüller space to the others have a
velocity.  Its derivative `∂̄` is that of the Beltrami coefficients, and it moves the generators of
the group of the surface.

## Main definition

* `LaszloHitchin.pathVelocity`: the velocity of the maps from the first curve to the others.
-/

open Complex Set Filter Topology FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace LaszloHitchin

variable {g : ℕ} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The velocity of the maps of the half-plane from the first point of a path in Teichmüller space
to the others. -/
def pathVelocity (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (χ : ℂ → ℝ) (z : ℂ) : ℂ :=
  deriv (fun t => pathMap c χ t z) 0

variable (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c) (hχ : IsCutoff (markingHom (c 0)) χ) {z : ℂ}
  (hz : z ∈ upperHalfPlaneSet)
include hg hc hχ

/-- The velocity is smooth. -/
theorem contDiffOn_pathVelocity : ContDiffOn ℝ ∞ (pathVelocity c χ) upperHalfPlaneSet :=
  contDiffOn_deriv_param (contDiffOn_pathMap hg hc hχ) 0

include hz

/-- The derivative `∂̄` of the velocity is that of the Beltrami coefficients. -/
theorem dzbar_pathVelocity : dzbar (pathVelocity c χ) z = conj (beltramiVelocity c χ z) := by
  have h1 := contDiffOn_pathMap hg hc hχ
  have h2 : ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (Function.uncurry (pathMap c χ)) (0, w) :=
    fun w hw => contDiffAt_param h1 0 hw
  have h3 : ∀ {f : ℝ × ℂ → ℂ} {w : ℂ}, DifferentiableAt ℝ f (0, w) →
      cderiv (paramVector (1, 0)) f (0, w) = deriv (fun t => f (t, w)) 0 := fun hf => by
    rw [cderiv_paramVector hf, FurtherTheory.Faithful.cderiv, map_zero, smul_zero, add_zero,
      fderiv_apply_one_eq_deriv]
  have h4 := h2 z hz
  rw [beltramiVelocity, conj_conj]
  have e1 : cderiv (barVector ℝ) (cderiv (paramVector (1, 0)) (Function.uncurry (pathMap c χ)))
      (0, z) = dzbar (pathVelocity c χ) z := by
    rw [cderiv_barVector ((contDiffAt_cderiv h4).differentiableAt (by simp))]
    exact (dz_congr (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw =>
      h3 ((h2 w hw).differentiableAt (by simp)))).2
  rw [← e1, cderiv_comm h4, h3 ((contDiffAt_cderiv h4).differentiableAt (by simp))]
  refine Filter.EventuallyEq.deriv_eq (Eventually.of_forall fun t => ?_)
  exact cderiv_barVector ((contDiffAt_param h1 t hz).differentiableAt (by simp))

/-- The derivative in the time of the transformations of a generator. -/
theorem hasDerivAt_moebius_markedGenerator (x : Fin g × Fin 2) :
    HasDerivAt (fun t => moebius (markedGenerator (c t) x) z)
      (pathVelocity c χ (moebius (markedGenerator (c 0) x) z) -
        deriv (moebius (markedGenerator (c 0) x)) z * pathVelocity c χ z) 0 := by
  have h1 := contDiffOn_pathMap hg hc hχ
  have hd : ∀ {w}, w ∈ upperHalfPlaneSet →
      HasDerivAt (fun t => pathMap c χ t w) (pathVelocity c χ w) 0 := fun {w} hw =>
    (((contDiffAt_param h1 0 hw).comp (0 : ℝ) (f := fun t : ℝ => (t, w))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
  have hF := ((contDiffAt_moebius_param (q₀ := (0 : ℝ)) (a := fun t => markedGenerator (c t) x)
    (fun i j => (hc.2 x i j).contDiffAt) hz).1.differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fun p : ℝ × ℂ => moebius (markedGenerator (c p.1) x) p.2) (0, z)
  have e1 : HasDerivAt (fun t => moebius (markedGenerator (c t) x) z) (D (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => (t, z)) hF
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z))
  have h0 := pathMap_zero hg hc hχ hz
  have e2 : HasDerivAt (fun t => moebius (markedGenerator (c t) x) (pathMap c χ t z))
      (D (1, pathVelocity c χ z)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun p : ℝ × ℂ =>
      moebius (markedGenerator (c p.1) x) p.2) (f := fun t => (t, pathMap c χ t z)) ?_
      ((hasDerivAt_id (0 : ℝ)).prodMk (hd hz))
    rw [h0]
    exact hF
  have e3 : (fun t => moebius (markedGenerator (c t) x) (pathMap c χ t z)) =
      fun t => pathMap c χ t (moebius (markedGenerator (c 0) x) z) := by
    funext t
    simpa using (pathMap_moebius hg hc hχ t (FreeGroup.of x) hz).symm
  rw [e3] at e2
  have e4 := e2.unique (hd (moebius_mem _ hz))
  have e5 : D (0, pathVelocity c χ z) =
      deriv (moebius (markedGenerator (c 0) x)) z * pathVelocity c χ z := by
    have e6 : HasFDerivAt (moebius (markedGenerator (c 0) x)) (D ∘L ContinuousLinearMap.inr ℝ ℝ ℂ)
        z := hF.comp z (hasFDerivAt_prodMk_right (0 : ℝ) z)
    have e7 := (differentiableAt_moebius (markedGenerator (c 0) x) hz).hasDerivAt.hasFDerivAt
    have e8 := e6.unique (e7.restrictScalars ℝ)
    have e9 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (pathVelocity c χ z)) e8
    simpa [mul_comm] using e9
  refine e1.congr_deriv ?_
  rw [← e4, ← e5, ← map_sub]
  simp

end LaszloHitchin
