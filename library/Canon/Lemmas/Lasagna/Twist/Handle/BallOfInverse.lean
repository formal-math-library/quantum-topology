/-
Balls given by smooth maps with smooth left inverses, up to one reflection.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Balls from maps with left inverses

A map of `ℝ⁴` which is smooth near the closed unit ball and has there a smooth left inverse is a
ball, if it is composed with the reflection in one coordinate when it reverses orientation.

## Main definitions and results

* `Lasagna.flipCoord`: the reflection in one coordinate.
* `Lasagna.exists_ball_of_leftInverse`: the ball.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The reflection in the coordinate `i`. -/
def flipCoord (i : Fin 4) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.id ℝ E4 -
    (2 : ℝ) • (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

theorem flipCoord_apply (i j : Fin 4) (x : E4) :
    flipCoord i x j = if j = i then -x j else x j := by
  rcases eq_or_ne j i with rfl | h
  · simp [flipCoord]; ring
  · simp [flipCoord, h]

theorem flipCoord_flipCoord (i : Fin 4) (x : E4) : flipCoord i (flipCoord i x) = x := by
  ext j
  rw [flipCoord_apply, flipCoord_apply]
  split_ifs <;> simp

theorem norm_flipCoord (i : Fin 4) (x : E4) : ‖flipCoord i x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flipCoord_apply]
  split_ifs <;> simp

theorem det_flipCoord (i : Fin 4) : (flipCoord i).det = -1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (flipCoord i : E4 →ₗ[ℝ] E4) =
      Matrix.diagonal fun j => if j = i then (-1 : ℝ) else 1 := by
    ext a b
    simp [LinearMap.toMatrix_apply, flipCoord_apply, Matrix.diagonal]
    split_ifs <;> simp_all
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    h, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

theorem det_flipCoord_pair (i j : Fin 4) : ((flipCoord i).comp (flipCoord j)).det = 1 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    show LinearMap.det (flipCoord i : E4 →ₗ[ℝ] E4) = -1 from det_flipCoord i,
    show LinearMap.det (flipCoord j : E4 →ₗ[ℝ] E4) = -1 from det_flipCoord j]
  norm_num

/-- **A ball from a map with a left inverse.**  If `φ` is smooth on an open set `U` around the
closed unit ball and `g` is a smooth left inverse on an open set, then either `φ` or its composite
with the reflection in the coordinate `i` is a ball. -/
theorem exists_ball_of_leftInverse (i : Fin 4) {φ g : E4 → E4} {U V : Set E4} (hU : IsOpen U)
    (hcU : closedBall 0 1 ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U) (hV : IsOpen V) (hUV : MapsTo φ U V)
    (hg : ContDiffOn ℝ ∞ g V) (hgφ : ∀ x ∈ U, g (φ x) = x) :
    ∃ (S : E4 →L[ℝ] E4) (b : Ball (Manifold.Orientation.euclidean 4)),
      (S = ContinuousLinearMap.id ℝ E4 ∨ S = flipCoord i) ∧ ∀ x, b.toFun x = φ (S x) := by
  have hne : ∀ x ∈ U, (fderiv ℝ φ x).det ≠ 0 := fun x hx h => by
    have hφd := (hφ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hgd := (hg.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hUV hx))
    have hc : fderiv ℝ (g ∘ φ) x = (fderiv ℝ g (φ x)).comp (fderiv ℝ φ x) := fderiv_comp x hgd hφd
    have hid : fderiv ℝ (g ∘ φ) x = ContinuousLinearMap.id ℝ E4 := by
      rw [Filter.EventuallyEq.fderiv_eq (f := _root_.id), fderiv_id]
      filter_upwards [hU.mem_nhds hx] with y hy using hgφ y hy
    have := congrArg ContinuousLinearMap.det (hc.symm.trans hid)
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show LinearMap.det (fderiv ℝ φ x : E4 →ₗ[ℝ] E4) = 0 from h, mul_zero] at this
    simp [ContinuousLinearMap.det] at this
  have hcont : ContinuousOn (fun x => (fderiv ℝ φ x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hU (by simp))
  have h0 : (0 : E4) ∈ U := hcU (mem_closedBall_self zero_le_one)
  -- the sign of the determinant is that at the centre
  have hsign : ∀ x ∈ closedBall (0 : E4) 1,
      0 < (fderiv ℝ φ 0).det * (fderiv ℝ φ x).det := fun x hx => by
    by_contra hle
    obtain ⟨y, hy, he⟩ := (convex_closedBall (0 : E4) 1).isPreconnected.intermediate_value hx
      (mem_closedBall_self zero_le_one)
      ((continuousOn_const.mul hcont).mono hcU :
        ContinuousOn (fun x => (fderiv ℝ φ 0).det * (fderiv ℝ φ x).det) _)
      ⟨not_lt.1 hle, (mul_self_pos.2 (hne 0 h0)).le⟩
    exact mul_ne_zero (hne 0 h0) (hne y (hcU hy)) he
  -- a linear map which makes it positive
  obtain ⟨S, hS, hSn, hSS, hdet⟩ : ∃ S : E4 →L[ℝ] E4,
      (S = ContinuousLinearMap.id ℝ E4 ∨ S = flipCoord i) ∧ (∀ x, ‖S x‖ = ‖x‖) ∧
      (∀ x, S (S x) = x) ∧ 0 < (fderiv ℝ φ 0).det * S.det := by
    rcases (hne 0 h0).lt_or_gt with h | h
    · exact ⟨_, Or.inr rfl, norm_flipCoord i, flipCoord_flipCoord i, by
        rw [det_flipCoord]; linarith⟩
    · exact ⟨_, Or.inl rfl, fun _ => rfl, fun _ => rfl, by
        simpa [ContinuousLinearMap.det] using h⟩
  set U' : Set E4 := {x | S x ∈ U ∧ 0 < (fderiv ℝ φ (S x)).det * S.det} with hU'
  have hU'o : IsOpen U' :=
    ((hcont.mul continuousOn_const).comp S.continuous.continuousOn
      (mapsTo_preimage S U)).isOpen_inter_preimage (hU.preimage S.continuous) isOpen_Ioi
  have hball : closedBall (0 : E4) 1 ⊆ U' := fun x hx => by
    have hSx : S x ∈ closedBall (0 : E4) 1 := by rwa [mem_closedBall_zero_iff, hSn,
      ← mem_closedBall_zero_iff]
    refine ⟨hcU hSx, ?_⟩
    have h1 := hsign _ hSx
    by_contra hle
    nlinarith [mul_pos h1 hdet, mul_nonpos_iff.1 (le_of_not_gt hle),
      mul_self_nonneg (fderiv ℝ φ 0).det]
  refine ⟨S, ⟨fun x => φ (S x), U', hU'o, hball, ?_, ?_, fun p hp => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩, hS, fun _ => rfl⟩
  · exact contMDiffOn_iff_contDiffOn.2
      ((hφ.comp S.contDiff.contDiffOn (mapsTo_preimage S U)).mono fun x hx => hx.1)
  · intro x hx y hy he
    have := congrArg g he
    rw [hgφ _ hx.1, hgφ _ hy.1] at this
    rw [← hSS x, this, hSS]
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have hd := (hφ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp.1)
    rw [show (fun x => φ (S x)) = φ ∘ S from rfl, fderiv_comp p hd S.differentiableAt, S.fderiv]
    show 0 < LinearMap.det ((fderiv ℝ φ (S p) : E4 →ₗ[ℝ] E4) ∘ₗ (S : E4 →ₗ[ℝ] E4))
    rw [LinearMap.det_comp]
    exact hp.2

end Lasagna

end
