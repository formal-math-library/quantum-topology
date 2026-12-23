/-
Coordinate frames of oriented coordinate systems of a three-manifold.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Model
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Orientation

/-!
# Coordinate frames

A coordinate system of a three-manifold is an open partial homeomorphism with coordinate
three-space that is smooth in both directions.  Its coordinate frame at a point `x` of the image
consists of the images of the standard vectors under the differential of the inverse.

## Main definitions

* `Gauge.CylinderDecay.coordFrame`: the coordinate frame.
* `Gauge.CylinderDecay.IsSmoothSystem`, `Gauge.CylinderDecay.IsPositiveSystem`: smooth coordinate
  systems, and those whose frames are positively oriented.

## Main results

* `Gauge.CylinderDecay.coordFrame_change`: the change of frames under a change of coordinates.
* `Gauge.CylinderDecay.IsPositiveSystem.det_jac_pos`: changes between positive systems have
  positive Jacobian determinant.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.CylinderDecay

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The `i`-th vector of the coordinate frame of the system `ψ` at the point with coordinates
`x`. -/
def coordFrame (ψ : OpenPartialHomeomorph M Coord) (x : Coord) (i : Fin 3) :
    TangentSpace (𝓡 3) (ψ.symm x) :=
  mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x (Pi.single i 1 : Coord)

/-- An open partial homeomorphism with coordinate three-space that is smooth in both
directions. -/
structure IsSmoothSystem (ψ : OpenPartialHomeomorph M Coord) : Prop where
  /-- The coordinates are smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, Coord) ∞ ψ ψ.source
  /-- The parametrisation is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Coord) (𝓡 3) ∞ ψ.symm ψ.target

namespace IsSmoothSystem

variable {ψ ψ' : OpenPartialHomeomorph M Coord} {x : Coord}

/-- The parametrisation is differentiable at the points of the image. -/
theorem mdifferentiableAt_symm (h : IsSmoothSystem ψ) (hx : x ∈ ψ.target) :
    MDifferentiableAt 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x :=
  (h.contMDiffOn_symm.contMDiffAt (ψ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The coordinates are differentiable at the points of their domain. -/
theorem mdifferentiableAt (h : IsSmoothSystem ψ) {p : M} (hp : p ∈ ψ.source) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Coord) ψ p :=
  (h.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)

/-- The differential of the parametrisation is injective. -/
theorem mfderiv_symm_injective (h : IsSmoothSystem ψ) (hx : x ∈ ψ.target) :
    Function.Injective (mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x) := by
  have hc := mfderiv_comp x (h.mdifferentiableAt (ψ.map_target hx)) (h.mdifferentiableAt_symm hx)
  have hid : (⇑ψ ∘ ⇑ψ.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [ψ.open_target.mem_nhds hx] with z hz using ψ.right_inv hz
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  intro u v huv
  exact (congr($hc u)).trans (((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ (ψ.symm x)) huv)).trans
    (congr($hc v)).symm)

/-- The coordinate frame is a basis of the tangent space. -/
theorem exists_basis (h : IsSmoothSystem ψ) (hx : x ∈ ψ.target) :
    ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ψ.symm x)), ∀ i, B i = coordFrame ψ x i := by
  let L : Coord →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (show Coord →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x).toLinearMap
  have hL : Function.Injective L := h.mfderiv_symm_injective hx
  let e := LinearEquiv.ofInjectiveOfFinrankEq L hL (by simp)
  refine ⟨(Pi.basisFun ℝ (Fin 3)).map e, fun i => ?_⟩
  show e (Pi.basisFun ℝ (Fin 3) i) = _
  rw [Pi.basisFun_apply]
  rfl

/-- The change of coordinates is differentiable on the overlap. -/
theorem differentiableAt_change (h : IsSmoothSystem ψ) (h' : IsSmoothSystem ψ')
    (hx : x ∈ ψ.target) (hx' : ψ.symm x ∈ ψ'.source) :
    DifferentiableAt ℝ (ψ' ∘ ψ.symm) x :=
  ((h'.mdifferentiableAt hx').comp x (h.mdifferentiableAt_symm hx)).differentiableAt

/-- The coordinate frames of two systems are related by the Jacobian matrix of the change of
coordinates. -/
theorem coordFrame_change (h : IsSmoothSystem ψ) (h' : IsSmoothSystem ψ')
    (hx : x ∈ ψ.target) (hx' : ψ.symm x ∈ ψ'.source) (i : Fin 3) :
    (coordFrame ψ x i : EuclideanSpace ℝ (Fin 3)) =
      ∑ j, jac (ψ' ∘ ψ.symm) x i j •
        (coordFrame ψ' (ψ' (ψ.symm x)) j : EuclideanSpace ℝ (Fin 3)) := by
  have hev : (⇑ψ.symm) =ᶠ[𝓝 x] (⇑ψ'.symm ∘ (⇑ψ' ∘ ⇑ψ.symm)) := by
    filter_upwards [ψ.open_target.mem_nhds hx,
      (ψ.symm.continuousAt (by simpa using hx)).preimage_mem_nhds (ψ'.open_source.mem_nhds hx')]
      with z _ hz'
    exact (ψ'.left_inv hz').symm
  have hd := h.differentiableAt_change h' hx hx'
  have hc := mfderiv_comp x (h'.mdifferentiableAt_symm (ψ'.map_source hx'))
    hd.mdifferentiableAt
  rw [← hev.mfderiv_eq, mfderiv_eq_fderiv] at hc
  let L : Coord →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ'.symm (ψ' (ψ.symm x))
  have hv : fderiv ℝ (⇑ψ' ∘ ⇑ψ.symm) x (Pi.single i 1) =
      ∑ j, jac (⇑ψ' ∘ ⇑ψ.symm) x i j • (Pi.single j 1 : Coord) :=
    pi_eq_sum_univ' _
  refine (congr($hc (Pi.single i 1 : Coord))).trans ?_
  show L (fderiv ℝ (⇑ψ' ∘ ⇑ψ.symm) x (Pi.single i 1)) = _
  rw [hv, map_sum]
  simp_rw [map_smul]
  rfl

end IsSmoothSystem

variable [IsManifold (𝓡 3) ∞ M]

/-- The coordinate frames of the system are bases of positive orientation. -/
def IsPositiveSystem (o : Manifold.Orientation (𝓡 3) M) (ψ : OpenPartialHomeomorph M Coord) :
    Prop :=
  ∀ x ∈ ψ.target, ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ψ.symm x)),
    (∀ i, B i = coordFrame ψ x i) ∧
      (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        o.toFun (ψ.symm x)

/-- The change of coordinates between two positive systems has positive Jacobian determinant. -/
theorem IsPositiveSystem.det_jac_pos {o : Manifold.Orientation (𝓡 3) M}
    {ψ ψ' : OpenPartialHomeomorph M Coord} (ho : IsPositiveSystem o ψ)
    (ho' : IsPositiveSystem o ψ') (h : IsSmoothSystem ψ) (h' : IsSmoothSystem ψ') {x : Coord}
    (hx : x ∈ ψ.target) (hx' : ψ.symm x ∈ ψ'.source) :
    0 < (jac (ψ' ∘ ψ.symm) x).det := by
  obtain ⟨B, hB, hBo⟩ := ho x hx
  obtain ⟨B', hB', hB'o⟩ := ho' _ (ψ'.map_source hx')
  have key : ∀ p q : M, p = q → ∀ (C : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p))
      (C' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) q)) (J : Matrix (Fin 3) (Fin 3) ℝ),
      (C.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        o.toFun p →
      (C'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        o.toFun q →
      (∀ i, (C i : EuclideanSpace ℝ (Fin 3)) = ∑ j, J i j • (C' j : EuclideanSpace ℝ (Fin 3))) →
      0 < J.det := by
    rintro p _ rfl C C' J hC hC' hJ
    have hpos : 0 < C'.det C := by
      have := (C'.reindex _).orientation_eq_iff_det_pos
        (C.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) |>.1
          (hC'.trans hC.symm)
      simpa [Basis.det_reindex, Function.comp_def] using this
    have hm : C'.toMatrix C = J.transpose := by
      ext j i
      rw [Basis.toMatrix_apply, Matrix.transpose_apply,
        show (C i) = ∑ j, J i j • C' j from hJ i]
      simp [Finsupp.single_apply]
    rwa [Basis.det_apply, hm, Matrix.det_transpose] at hpos
  refine key (ψ.symm x) (ψ'.symm (ψ' (ψ.symm x))) (ψ'.left_inv hx').symm B B' _ hBo hB'o fun i => ?_
  rw [hB i]
  refine (h.coordFrame_change h' hx hx' i).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hB' j]

end Gauge.CylinderDecay

end
