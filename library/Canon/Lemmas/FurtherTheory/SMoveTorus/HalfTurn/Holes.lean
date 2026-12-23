/-
The full turn and the half twist of the glued holes.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn
import Canon.Lemmas.FurtherTheory.SMoveTorus.SeamTurn
import Canon.TensorCat.ExtendedModularFunctor

/-!
# The half turn on the sphere with three holes

The full turn of a collar of the hole `1` and the half twist of the holes `1` and `2` respect the
holes of the sphere, and on the glued surface their composite is the half turn of the torus.

## Main results

* `FurtherTheory.SMoveTorus.holeTurn`, `holeTwist`: the two homeomorphisms of the sphere.
* `FurtherTheory.SMoveTorus.halfTurn_toFun`: the half turn comes from them.
-/

open Set Function Metric
open scoped unitInterval
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Surface.Planar (halfTwist)

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The half twist of the holes `1` and `2`. -/
def holeTwist : threeHoled.surface.carrier ≃ₜ threeHoled.surface.carrier :=
  ((StereoSphere.turnMap 4 (-Real.pi) (1 / 2) (3 / 5)).trans
    (StereoSphere.turnMap 2 (-Real.pi) (1 / 2) (3 / 5))).trans
      (StereoSphere.turnMap 3 Real.pi (8 / 5) 2)

/-- The full turn in the coordinate. -/
theorem holeTurn_model (z : ℂ) : holeTurn (StereoSphere.model (z : OnePoint ℂ)) =
    StereoSphere.model ((Surface.Planar.turn 2 (2 * Real.pi) (1 / 2) (3 / 5) z : ℂ) : OnePoint ℂ) :=
  StereoSphere.sphereMap_model _ z

/-- The half twist in the coordinate. -/
theorem holeTwist_model (z : ℂ) : holeTwist (StereoSphere.model (z : OnePoint ℂ)) =
    StereoSphere.model ((3 + halfTwist (z - 3) : ℂ) : OnePoint ℂ) := by
  have e : ∀ (a : ℂ) (θ r s : ℝ) (w : ℂ),
      Surface.Planar.turn (a + 3) θ r s (3 + w) = 3 + Surface.Planar.turn a θ r s w :=
    fun a θ r s w => by
    simp only [Surface.Planar.turn, show 3 + w - (a + 3) = w - a by ring]
    ring
  have e4 := e 1
  have e2 := e (-1)
  have e3 := e 0
  norm_num at e4 e2 e3
  have h : ∀ (a : ℂ) (θ r s : ℝ) (w : ℂ),
      StereoSphere.turnMap a θ r s (StereoSphere.model (w : OnePoint ℂ)) =
        StereoSphere.model ((Surface.Planar.turn a θ r s w : ℂ) : OnePoint ℂ) :=
    fun _ _ _ _ w => StereoSphere.sphereMap_model _ w
  obtain ⟨w, rfl⟩ : ∃ w, z = 3 + w := ⟨z - 3, by ring⟩
  show StereoSphere.turnMap 3 _ _ _ (StereoSphere.turnMap 2 _ _ _
    (StereoSphere.turnMap 4 _ _ _ _)) = _
  rw [h, h, h, e4, e2, e3, add_sub_cancel_left]
  rfl

/-- The full turn is the one of the twist move. -/
theorem isTurnAt_holeTurn : threeHoledStandard.IsTurnAt 1 holeTurn := fun z => by
  refine (holeTurn_model z).trans ?_
  show StereoSphere.model _ = StereoSphere.model _
  norm_num

/-- The half twist is the one of the braiding move. -/
theorem isHalfTwistAt_holeTwist :
    threeHoledStandard.IsHalfTwistAt threeHoledStandard 1 holeTwist := fun z => by
  refine (holeTwist_model z).trans ?_
  show StereoSphere.model _ = StereoSphere.model _
  norm_num

/-- The half twist respects the holes and exchanges the last two. -/
theorem isDiscHomeo_holeTwist :
    IsDiscHomeo (S := threeHoled) (T := threeHoled) (Equiv.swap (1 : Fin 3) 2) holeTwist := by
  refine ⟨((StereoSphere.preserves_turnMap _ _ _ _ (by norm_num)).trans_of_isInteriorPoint
    (StereoSphere.preserves_turnMap _ _ _ _ (by norm_num))
      fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
    (StereoSphere.preserves_turnMap _ _ _ _ (by norm_num))
      fun _ _ => BoundarylessManifold.isInteriorPoint, fun k w hw => ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  refine (holeTwist_model _).trans (congrArg (fun v : ℂ => StereoSphere.model (v : OnePoint ℂ)) ?_)
  have hw2 : ‖w / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  fin_cases k
  · have h : 2 ≤ ‖w / 2 - 3‖ := by
      have h := norm_sub_norm_le (3 : ℂ) (w / 2)
      rw [Complex.norm_ofNat, norm_sub_rev] at h
      linarith
    show 3 + halfTwist (2 * ((0 : ℕ) : ℂ) + w / 2 - 3) =
      2 * ((Equiv.swap (1 : Fin 3) 2 0 : Fin 3) : ℕ) + w / 2
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    simp only [Nat.cast_zero, mul_zero, zero_add, Surface.Planar.halfTwist_outer h,
      Fin.val_zero]
    ring
  · show 3 + halfTwist (2 * ((1 : ℕ) : ℂ) + w / 2 - 3) =
      2 * ((Equiv.swap (1 : Fin 3) 2 1 : Fin 3) : ℕ) + w / 2
    rw [Equiv.swap_apply_left, Surface.Planar.halfTwist_left]
    · push_cast
      norm_num
      ring
    · refine le_of_eq_of_le (congrArg _ ?_) hw2
      push_cast
      ring
  · show 3 + halfTwist (2 * ((2 : ℕ) : ℂ) + w / 2 - 3) =
      2 * ((Equiv.swap (1 : Fin 3) 2 2 : Fin 3) : ℕ) + w / 2
    rw [Equiv.swap_apply_right, Surface.Planar.halfTwist_right]
    · push_cast
      norm_num
      ring
    · refine le_of_eq_of_le (congrArg _ ?_) hw2
      push_cast
      ring

/-- **The half turn of the torus comes from the half twist after the full turn.** -/
theorem halfTurn_toFun {p : threeHoled.surface.carrier} (hp : p ∈ threeHoled.body) :
    halfTurn (gluing.toFun p) = gluing.toFun (holeTwist (holeTurn p)) := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  have e : holeTwist (holeTurn (StereoSphere.model x)) = StereoSphere.model (sphereMove 0 x) := by
    induction x using OnePoint.rec with
    | infty =>
      have h : ∀ (a : ℂ) (θ r s : ℝ),
          StereoSphere.turnMap a θ r s (StereoSphere.model OnePoint.infty) =
            StereoSphere.model OnePoint.infty := fun _ _ _ _ => StereoSphere.sphereMap_infty _
      show StereoSphere.turnMap 3 _ _ _ (StereoSphere.turnMap 2 _ _ _
        (StereoSphere.turnMap 4 _ _ _ (StereoSphere.turnMap 2 _ _ _ _))) = _
      rw [h, h, h, h, sphereMove_infty]
    | coe z =>
      have h : Surface.Planar.turn (-1) (2 * Real.pi) (1 / 2) (3 / 5) (z - 3) =
          Surface.Planar.turn 2 (2 * Real.pi) (1 / 2) (3 / 5) z - 3 := by
        simp only [Surface.Planar.turn, show z - 3 - -1 = z - 2 by ring]
        ring
      rw [holeTurn_model, holeTwist_model, sphereMove_coe, Icc.coe_zero, holeMove_zero, h, add_comm]
  rw [e]
  exact (congrArg halfTurn (gluing_toFun_model x)).trans
    ((torusMove_sphereTorus 0 (model_mem_body.1 hp).1).trans (gluing_toFun_model _).symm)

end FurtherTheory.SMoveTorus

end
