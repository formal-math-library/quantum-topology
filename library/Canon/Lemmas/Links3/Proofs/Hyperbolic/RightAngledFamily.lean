import Canon.Lemmas.Hyperbolic.Reflection.Group
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Published3.Hyperbolic.RightAngledFamily

/-!
# Right-angled families of planes

The right-angled families of walls of the proofs, `Hyperbolic.RightAngledWalls`, are the official
right-angled families of oriented planes together with a point of the open chamber. Their reflection
groups and their chambers are the official ones.

## Main definition and results

* `rightAngledWallsEquiv`: the two kinds of families correspond to each other.
* `group_eq`, `openChamber_eq`, `closedChamber_eq`: the reflection groups and the chambers agree.
-/

namespace Published3.Links.RightAngledFamily

open _root_.Hyperbolic (RightAngledWalls UpperHalfSpace)
open Published3.Hyperbolic Published3.Links.OrientedPlane

variable {ι : Type*} (P : RightAngledWalls ι)

/-- The reflection group of a family of walls is that of the oriented planes. -/
theorem group_eq : P.group = OrientedPlane.reflectionGroup fun i => planeEquiv (P.wall i) :=
  rfl

/-- The open chamber of a family of walls is that of the oriented planes. -/
theorem openChamber_eq :
    P.openChamber = OrientedPlane.openChamber fun i => planeEquiv (P.wall i) := by
  ext p
  exact forall_congr' fun i => by rw [value_eq, mul_pos_iff_of_pos_left two_pos]

/-- The closed chamber of a family of walls is that of the oriented planes. -/
theorem closedChamber_eq :
    P.closedChamber = OrientedPlane.closedChamber fun i => planeEquiv (P.wall i) := by
  ext p
  exact forall_congr' fun i => by rw [value_eq, mul_nonneg_iff_of_pos_left two_pos]

/-- **Right-angled families.** A right-angled family of walls is an official right-angled family of
oriented planes with a point of its open chamber. -/
def rightAngledWallsEquiv : RightAngledWalls ι ≃ {x : (ι → OrientedPlane) × UpperHalfSpace //
    OrientedPlane.IsRightAngled x.1 ∧ x.2 ∈ OrientedPlane.openChamber x.1} where
  toFun P := ⟨(fun i => planeEquiv (P.wall i), P.base),
    ⟨⟨P.base, openChamber_eq P ▸ P.base_mem_openChamber⟩,
      fun _ _ hij => P.inner_eq_zero_or_le _ _ hij⟩, openChamber_eq P ▸ P.base_mem_openChamber⟩
  invFun x := {
    wall i := planeEquiv.symm (x.1.1 i)
    inner_eq_zero_or_le _ _ hij := x.2.1.pairwise hij
    base := x.1.2
    value_base_pos i := by
      rw [value_eq]
      exact mul_pos two_pos (x.2.2 i) }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.RightAngledFamily
