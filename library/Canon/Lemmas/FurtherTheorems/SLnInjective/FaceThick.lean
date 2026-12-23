/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxChart
import Canon.Lemmas.Skein.ShearEmbedding
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The coordinates of the thickened faces

The half-plane charts of the faces of a triangulated surface give coordinates on the thickened
open faces, and coordinate balls defined on the whole space for the boxes over the faces.

## Main results

* `FurtherTheorems.SLnInjective.contMDiffAt_thickChart`, `preservesAt_thickChart`: the thickened
  coordinates are smooth and preserve orientation where the coordinates of the face are and do.
* `FurtherTheorems.SLnInjective.IsFaceCharts.injOn_thickChart`: they are injective over the open face.
* `FurtherTheorems.SLnInjective.IsFaceCharts.isOrientedBall_boxChart`, `injective_boxChart` and
  `disjoint_range_boxChart`: the boxes over the faces.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The tilt at a port is smooth. -/
theorem contDiff_portTilt : ContDiff ℝ ∞ portTilt := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
    have hs' : |s| < 1 / 4 := by simpa [Real.dist_eq] using hs
    rw [portTilt, Real.smoothTransition.one_of_one_le (by linarith), mul_one, id]
  · exact contDiffAt_id.mul (Real.smoothTransition.contDiff.contDiffAt.comp s
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_abs hs))))

/-- The height that is added at the ports is a smooth function of the place. -/
theorem contDiff_heightTilt (ε : Fin 3 → ℝ) : ContDiff ℝ ∞ (heightTilt ε) :=
  ContDiff.sum fun _ _ => contDiff_const.mul
    (contDiff_portTilt.comp (contDiff_id.sub contDiff_const))

variable {S : Type*} {c : EuclideanSpace ℝ (Fin 2) → S} {ε : Fin 3 → ℝ}
  {p : EuclideanSpace ℝ (Fin 3)}

/-- The thickened coordinates are injective where the coordinates of the surface are. -/
theorem injOn_thickChart {s : Set (EuclideanSpace ℝ (Fin 2))} (h : InjOn c s) (ε : Fin 3 → ℝ) :
    InjOn (thickChart c ε) {p | !₂[p 0, p 1] ∈ s} := by
  intro p hp q hq hpq
  have h1 := h hp hq (congrArg Prod.fst hpq)
  have e0 : p 0 = q 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have e1 : p 1 = q 1 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  have e2 : p 2 + heightTilt ε (p 1) = q 2 + heightTilt ε (q 1) := congrArg Prod.snd hpq
  rw [e1] at e2
  ext i
  fin_cases i
  exacts [e0, e1, add_right_cancel e2]

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The thickened coordinates are smooth where the coordinates of the surface are. -/
theorem contMDiffAt_thickChart (h : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ c !₂[p 0, p 1]) :
    ContMDiffAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (thickChart c ε) p := by
  have hp : ∀ i : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) p :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff p
  exact (h.comp p (planeCoordinates.contDiff.contMDiff p)).prodMk
    ((hp 2).add ((contDiff_heightTilt ε).contMDiff.contMDiffAt.comp p (hp 1)))

/-- The thickened coordinates preserve orientation where the coordinates of the surface do. -/
theorem preservesAt_thickChart (h : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ c !₂[p 0, p 1])
    (ho : (Manifold.Orientation.euclidean 2).PreservesAt o c !₂[p 0, p 1]) :
    (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation o) (thickChart c ε) p := by
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun q : EuclideanSpace ℝ (Fin 2) => heightTilt ε (q 1) :=
    ((contDiff_heightTilt ε).comp
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).contMDiff
  have h1 := preserves_splitEuclidean p
  have hd1 : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) p :=
    (hasMFDerivAt_splitEuclidean p).mdifferentiableAt
  have h2 := Manifold.Orientation.PreservesAt.comp
    (f := fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2))
    (preserves_shearMap_id (Manifold.Orientation.euclidean 2) hg _) h1
    ((contMDiff_shearMap contMDiff_id hg).mdifferentiableAt (by simp)) hd1
  have h3 : (thickenedOrientation (Manifold.Orientation.euclidean 2)).PreservesAt
      (thickenedOrientation o) (Prod.map c (id : ℝ → ℝ))
      ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2 + heightTilt ε (p 1)) :=
    Manifold.Orientation.PreservesAt.prodMap ho (Manifold.Orientation.preservesAt_id _ _)
      (h.mdifferentiableAt (by simp)) mdifferentiableAt_id
  exact Manifold.Orientation.PreservesAt.comp (g := Prod.map c (id : ℝ → ℝ))
    (f := shearMap (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun q => heightTilt ε (q 1)) ∘
        fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) h3 h2
    ((h.mdifferentiableAt (by simp)).prodMap' mdifferentiableAt_id)
    (((contMDiff_shearMap contMDiff_id hg).mdifferentiableAt (by simp)).comp p hd1)

/-- The change of coordinates of the boxes over the faces. -/
private def boxShift (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[boxDistance (q 0), q 1 + 3, q 2]

/-- The change of coordinates is smooth. -/
private theorem contDiff_boxShift : ContDiff ℝ ∞ boxShift := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [contDiff_boxDistance.comp (hp 0), (hp 1).add contDiff_const, hp 2]

/-- The change of coordinates preserves orientation. -/
private theorem preserves_boxShift :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) boxShift := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasFDerivWithinAt_euclidean (t := univ)).1
    (contDiff_boxShift.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h2 : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      fderiv ℝ boxShift x v i = ![deriv boxDistance (x 0) * v 0, v 1, v 2] i := by
    intro v i
    have h3 := (h1 i).hasFDerivAt Filter.univ_mem
    fin_cases i
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h3.unique
        (((contDiff_boxDistance.differentiable (by simp) (x 0)).hasDerivAt).comp_hasFDerivAt x
          (hp 0)))
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h3.unique
        ((hp 1).add_const 3))
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h3.unique (hp 2))
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ boxShift x (EuclideanSpace.single j (1 : ℝ))) =
      !![deriv boxDistance (x 0), 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, h2]
    fin_cases i <;> fin_cases j <;> simp
  rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
  simpa using deriv_boxDistance_pos (x 0)

namespace IsFaceCharts

/-- The thickened coordinates of a face are injective over the open face. -/
theorem injOn_thickChart (hk : IsFaceCharts o lam κ) (f : F) (ε : Fin 3 → ℝ) :
    InjOn (thickChart (κ f) ε) {p | 0 < p 0} :=
  SLnInjective.injOn_thickChart (hk.injOn f) ε

/-- The box over a face is injective. -/
theorem injective_boxChart (hk : IsFaceCharts o lam κ) (f : F) (ε : Fin 3 → ℝ) :
    Function.Injective (boxChart (κ f) ε) := by
  intro p q hpq
  have h := hk.injOn_thickChart f ε (boxDistance_pos (p 0)) (boxDistance_pos (q 0)) hpq
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  ext i
  fin_cases i
  · exact (strictMono_of_deriv_pos deriv_boxDistance_pos).injective e0
  · exact add_right_cancel e1
  · exact e2

/-- **The box over a face is an oriented coordinate ball.** -/
theorem isOrientedBall_boxChart (hk : IsFaceCharts o lam κ) (f : F) (ε : Fin 3 → ℝ) :
    IsOrientedBall (thickenedOrientation o) (boxChart (κ f) ε) := by
  have hs : ∀ q, ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) !₂[boxShift q 0, boxShift q 1] := fun q =>
    hk.contMDiffAt f _ (boxDistance_pos (q 0))
  have ht : ∀ q, ContMDiffAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (thickChart (κ f) ε) (boxShift q) :=
    fun q => contMDiffAt_thickChart (hs q)
  refine ⟨fun q => (ht q).comp q contDiff_boxShift.contMDiff.contMDiffAt, fun q => ?_,
    (hk.injective_boxChart f ε).injOn⟩
  exact Manifold.Orientation.PreservesAt.comp (f := boxShift)
    (preservesAt_thickChart (hs q) (hk.preservesAt f _ (boxDistance_pos (q 0))))
    (preserves_boxShift q) ((ht q).mdifferentiableAt (by simp))
    (contDiff_boxShift.contMDiff.mdifferentiableAt (by simp))

/-- The open faces are disjoint. -/
theorem eq_of_apply_eq (hk : IsFaceCharts o lam κ) {f g : F} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 < p 0) (hq : 0 < q 0) (h : κ f p = κ g q) : f = g := by
  obtain ⟨x, hx, hxp⟩ := (hk.image_eq f).subset (mem_image_of_mem _ hp)
  obtain ⟨y, -, hyq⟩ := (hk.image_eq g).subset (mem_image_of_mem _ hq)
  rcases lam.faceMap_eq_faceMap_iff.1 (hxp.trans (h.trans hyq.symm)) with h | ⟨k, l, -, -, h0, -⟩
  · exact h.1
  · exact absurd h0 (hx _).ne'

/-- The boxes over different faces are disjoint. -/
theorem disjoint_range_boxChart (hk : IsFaceCharts o lam κ) {f g : F} (hfg : f ≠ g)
    (ε ε' : Fin 3 → ℝ) : Disjoint (range (boxChart (κ f) ε)) (range (boxChart (κ g) ε')) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  exact hfg (hk.eq_of_apply_eq (boxDistance_pos (p 0)) (boxDistance_pos (q 0))
    (congrArg Prod.fst h).symm)

end IsFaceCharts

end FurtherTheorems.SLnInjective
