import Canon.Lemmas.Links3.Hyperbolic.PlaneProduct
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Walls
import Canon.Published3.Hyperbolic.InvariantCirclePattern
import Canon.Published3.Hyperbolic.RightAngledFamily

/-!
# Circle patterns that are invariant under a group

The circle patterns of the proof about the universal pairing are the official orthogonal circle
patterns that are invariant under a group, with a point on the positive side of every plane.  The
proof bounds the product of the normal vectors of two planes that are apart.  With such a point this
says that the half-spaces on their negative sides are disjoint.

## Main definition

* `Published3.Links.InvariantCirclePattern.circlePatternEquiv`: the patterns correspond.
-/

namespace Published3.Links.InvariantCirclePattern

open _root_.Hyperbolic (UpperHalfSpace)
open Published3.Hyperbolic Published3.Links.OrientedPlane
open UniversalPairing (CirclePattern)

variable {X F : Type} [Group X] [MulAction X F] {D : SimpleGraph F}

/-- **Invariant circle patterns.**  A circle pattern of the proof is an official orthogonal circle
pattern that is invariant under the group, with a point on the positive sides of its planes. -/
def circlePatternEquiv : CirclePattern X D ≃
    {x : (X →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) × (F → OrientedPlane) × UpperHalfSpace //
      IsInvariantCirclePattern D x.1 x.2.1 ∧ x.2.2 ∈ OrientedPlane.openChamber x.2.1} where
  toFun C :=
    have hpos v : 0 < (planeEquiv (C.wall v)).side C.base :=
      pos_of_mul_pos_right (value_eq _ _ ▸ C.value_base_pos v) two_pos.le
    ⟨(C.φ, fun v => planeEquiv (C.wall v), C.base),
      { orthogonal _ _ h := C.inner_eq_zero h
        disjoint v w hvw h :=
          OrientedPlane.side_pos_or_side_pos (C.inner_le hvw h) (hpos v) (hpos w)
        mem_orientationPreserving := C.orientation
        side_smul g v p := by
          have h := C.value_smul g v p
          rw [value_eq, value_eq] at h
          exact mul_left_cancel₀ two_ne_zero h }, hpos⟩
  invFun x :=
    { φ := x.1.1
      orientation := x.2.1.mem_orientationPreserving
      wall v := planeEquiv.symm (x.1.2.1 v)
      value_smul g v p := by
        rw [value_eq, value_eq]
        exact congrArg (2 * ·) (x.2.1.side_smul g v p)
      inner_eq_zero h := x.2.1.orthogonal h
      inner_le hvw h := OrientedPlane.lorentzProduct_le_neg_one (x.2.1.disjoint hvw h)
      base := x.1.2.2
      value_base_pos v := by
        rw [value_eq]
        exact mul_pos two_pos (x.2.2 v) }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.InvariantCirclePattern
