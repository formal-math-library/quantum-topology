/-
Even sign changes of four coordinates as sign changes of quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ImTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignActions
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Polar

/-!
# The coordinates of a quaternion and their signs

The even sign changes of the four coordinates of a quaternion act on the imaginary quaternions by
half turns.

## Main definitions

* `FurtherProofs.Orbifold.TetrahedralEnd.axisCoord`: the coordinates.
* `FurtherProofs.Orbifold.TetrahedralEnd.axisSigns`: the signs of the coordinates.
* `FurtherProofs.Orbifold.TetrahedralEnd.flatAction`: the action on the imaginary quaternions.

## Main results

* `FurtherProofs.Orbifold.TetrahedralEnd.axisCoord_signs`: sign changes in the coordinates.
* `FurtherProofs.Orbifold.TetrahedralEnd.exists_axisSigns`: these are all even sign changes.
* `FurtherProofs.Orbifold.TetrahedralEnd.isSignAction_flatAction`
-/

open scoped Quaternion
open InstantonWeb
open FurtherProofs.InstantonKnot.Official (imTurn imTurn_trans isRotation_imTurn quaternionTurn
  quaternionTurn_eq quaternionTurn_imTurn re_add_imQuaternion_vecPart)

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

/-- The coordinates of a quaternion in the directions of the axes. -/
def axisCoord : ℍ[ℝ] ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun q := WithLp.toLp 2 ![-q.re, q.imI, q.imJ, q.imK]
      map_add' q r := by
        ext k
        fin_cases k <;> simp [add_comm]
      map_smul' c q := by
        ext k
        fin_cases k <;> simp
      invFun x := ⟨-x 0, x 1, x 2, x 3⟩
      left_inv q := Quaternion.ext _ _ (neg_neg _) rfl rfl rfl
      right_inv x := by
        ext k
        fin_cases k <;> simp }

theorem axisCoord_apply (q : ℍ[ℝ]) :
    axisCoord q = WithLp.toLp 2 ![-q.re, q.imI, q.imJ, q.imK] := rfl

theorem axisCoord_axis (k : Fin 4) : axisCoord (axis k) = EuclideanSpace.single k 1 := by
  rw [axisCoord_apply]
  ext l
  fin_cases k <;> fin_cases l <;> simp [axis]

/-- The signs of the coordinates. -/
def axisSigns (g : ℤˣ × ℤˣ × ℤˣ) : Fin 4 → ℤˣ :=
  ![g.1, g.1 * g.2.2, g.1 * g.2.1, g.1 * (g.2.1 * g.2.2)]

theorem axisCoord_signs (g : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ]) :
    axisCoord (signs g q) = signAct (axisSigns g) (axisCoord q) := by
  rw [signs_apply, axisCoord_apply, axisCoord_apply]
  ext k
  fin_cases k <;> simp [signAct, axisSigns, signTurn_apply, mul_assoc] <;> rfl

theorem axisSigns_mem (g : ℤˣ × ℤˣ × ℤˣ) :
    axisSigns g ∈ signGroup (Finset.univ : Finset (Fin 4)) := by
  refine ⟨fun k hk => absurd (Finset.mem_univ k) hk, ?_⟩
  revert g
  decide

/-- Two signs of a quaternion from those of its coordinates. -/
def turnSigns (s : Fin 4 → ℤˣ) : ℤˣ × ℤˣ := (s 0 * s 2, s 0 * s 1)

theorem turnSigns_axisSigns (g : ℤˣ × ℤˣ × ℤˣ) : turnSigns (axisSigns g) = g.2 := by
  revert g
  decide

theorem exists_axisSigns {s : Fin 4 → ℤˣ} (hs : s ∈ signGroup (Finset.univ : Finset (Fin 4))) :
    ∃ g, axisSigns g = s := by
  have h : ∀ s : Fin 4 → ℤˣ, ∏ k, s k = 1 → axisSigns (s 0, turnSigns s) = s := by decide
  exact ⟨_, h s hs.2⟩

/-- The action of the even sign changes on the fibre. -/
def flatAction (s : Fin 4 → ℤˣ) : End3 := imTurn (signTurn (turnSigns s).1 (turnSigns s).2)

theorem quaternionTurn_flatAction (s : Fin 4 → ℤˣ) (p : ℍ[ℝ]) :
    quaternionTurn (flatAction s) p = signTurn (turnSigns s).1 (turnSigns s).2 p :=
  quaternionTurn_imTurn (signTurn_map_mul _ _) p

theorem turnSigns_mul (s t : Fin 4 → ℤˣ) : turnSigns (s * t) = turnSigns s * turnSigns t :=
  Prod.ext (mul_mul_mul_comm _ _ _ _) (mul_mul_mul_comm _ _ _ _)

open Official in
theorem isSignAction_flatAction : IsSignAction Finset.univ flatAction where
  isRotation _ := isRotation_imTurn (signTurn_map_mul _ _)
  map_mul {s t} _ _ := by
    rw [flatAction, flatAction, flatAction, ← imTurn_trans (signTurn_map_mul _ _)]
    refine congrArg imTurn (ContinuousLinearMap.ext fun p => Eq.trans ?_
      (signTurn_signTurn _ _ _ _ p).symm)
    rw [turnSigns_mul]
    rfl
  ne_one {j k} _ _ hjk h := by
    have h1 : ∀ j k : Fin 4, j ≠ k → turnSigns (twoSigns j k) ≠ 1 := by decide
    have h2 (p : ℍ[ℝ]) :
        signTurn (turnSigns (twoSigns j k)).1 (turnSigns (twoSigns j k)).2 p = p := by
      rw [← quaternionTurn_flatAction, h]
      exact (quaternionTurn_eq FlatModel.isRotation_one p).trans (re_add_imQuaternion_vecPart p)
    have h3 {a : ℤˣ} (h : ((a : ℤ) : ℝ) * 1 = 1) : a = 1 :=
      Units.ext (Int.cast_eq_one.1 ((mul_one _).symm.trans h))
    exact h1 j k hjk (Prod.ext (h3 (congrArg QuaternionAlgebra.imJ (h2 ⟨0, 0, 1, 0⟩)))
      (h3 (congrArg QuaternionAlgebra.imI (h2 ⟨0, 1, 0, 0⟩))))

end FurtherProofs.Orbifold.TetrahedralEnd
