/-
Closed balls in the sphere of unit quaternions.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.Knot.Stereographic

/-!
# Closed balls in the 3-sphere

The inverse stereographic projection carries embedded closed balls of `ℝ³` to closed balls in the
sphere of unit quaternions.  So there are arbitrarily many disjoint closed balls in the sphere.

## Main results

* `isClosedBall_stereoInv`: images of embedded closed balls of `ℝ³`.
* `exists_isClosedBall_pairwise_disjoint`: disjoint closed balls.
-/

open Set Metric SingularInstanton
open scoped Quaternion ContDiff

namespace Supplements.InstantonFamilies

/-- A closed ball in the sphere is compact. -/
theorem IsClosedBall.isCompact {B : Set ℍ[ℝ]} (h : IsClosedBall B) : IsCompact B := by
  obtain ⟨φ, hφ, -, -, rfl⟩ := h
  exact (isCompact_closedBall _ _).image hφ.1.continuous

/-- The points of a closed ball in the sphere have norm one. -/
theorem IsClosedBall.norm_eq_one {B : Set ℍ[ℝ]} (h : IsClosedBall B) {x : ℍ[ℝ]} (hx : x ∈ B) :
    ‖x‖ = 1 := by
  obtain ⟨φ, hφ, -, -, rfl⟩ := h
  obtain ⟨p, -, rfl⟩ := hx
  exact hφ.2 p

/-- The inverse stereographic projection is injective as a map into the quaternions. -/
theorem injective_toQuaternion_stereoInv :
    Function.Injective fun y => toQuaternion (Knot.stereoInv y) :=
  Quaternion.linearIsometryEquivTuple.symm.injective.comp
    (Subtype.val_injective.comp Knot.stereoInv_injective)

/-- **Embedded closed balls of `ℝ³`** are carried to closed balls in the sphere by the inverse
stereographic projection. -/
theorem isClosedBall_stereoInv {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ p ∈ closedBall 0 1, Function.Injective (fderiv ℝ φ p))
    (hi : (closedBall 0 1).InjOn φ) :
    IsClosedBall ((fun p => toQuaternion (Knot.stereoInv (φ p))) '' closedBall 0 1) := by
  let L := Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv
  refine ⟨fun p => toQuaternion (Knot.stereoInv (φ p)),
    ⟨contDiff_toQuaternion.comp (Knot.contDiff_coe_stereoInv.comp hφ), fun p => ?_⟩,
    fun p hp => ?_, injective_toQuaternion_stereoInv.comp_injOn hi, rfl⟩
  · rw [norm_toQuaternion, norm_eq_of_mem_sphere]
  · have h1 := (Knot.contDiff_coe_stereoInv.differentiable (by simp) (φ p)).hasFDerivAt.comp p
      (hφ.differentiable (by simp) p).hasFDerivAt
    have h2 := L.hasFDerivAt.comp p h1
    rw [show fderiv ℝ (fun p => toQuaternion (Knot.stereoInv (φ p))) p = _ from h2.fderiv]
    exact L.injective.comp ((Knot.fderiv_coe_stereoInv_injective _).comp (hd p hp))

/-- **Disjoint closed balls**: there are arbitrarily many in the sphere. -/
theorem exists_isClosedBall_pairwise_disjoint (N : ℕ) : ∃ B : Fin N → Set ℍ[ℝ],
    (∀ i, IsClosedBall (B i)) ∧ Pairwise fun i j => Disjoint (B i) (B j) := by
  let c (i : Fin N) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (3 * (i : ℝ))
  have hc (i : Fin N) (p : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun p => c i + p) (.id ℝ _) p := (hasFDerivAt_id p).const_add _
  refine ⟨fun i => (fun p => toQuaternion (Knot.stereoInv (c i + p))) '' closedBall 0 1,
    fun i => isClosedBall_stereoInv (by fun_prop) (fun p _ => ?_) (add_right_injective _).injOn,
    fun i j hij => disjoint_left.2 ?_⟩
  · rw [(hc i p).fderiv]
    exact Function.injective_id
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have h1 : c j + q = c i + p := injective_toQuaternion_stereoInv e
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
    have h3 := (PiLp.norm_apply_le p 0).trans (mem_closedBall_zero_iff.1 hp)
    have h4 := (PiLp.norm_apply_le q 0).trans (mem_closedBall_zero_iff.1 hq)
    have h5 : 3 * (j : ℝ) + q 0 = 3 * i + p 0 := by simpa [c] using h2
    rw [Real.norm_eq_abs, abs_le] at h3 h4
    rcases lt_or_gt_of_ne hij with h | h
    · have h6 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have h6 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith

end Supplements.InstantonFamilies
