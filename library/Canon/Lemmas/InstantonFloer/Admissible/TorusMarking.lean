/-
The three-torus marked by a set with interior has no marked connection.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusModel

/-!
# The three-torus marked by a set with interior

On a ball the lift of a bundle to `SU(2)` extends, so a set with interior has no monodromy around
it.  With such a marking there is no marked connection, and each statement on marked connections is
empty.

## Main results

* `InstantonFloer.Admissible.TorusModel.isEmpty_markedConnection`: sets with interior.
* `InstantonFloer.Admissible.TorusModel.isEmpty_markedConnection_univ`: the whole torus.
-/

open Set
open InstantonWeb InstantonWeb.FlatModel

namespace InstantonFloer.Admissible.TorusModel

/-- **A set with interior marks no connection**: the lift would extend across a ball in it. -/
theorem isEmpty_markedConnection {w : Set Torus} (p : Coord 3)
    (h : Manifold.FlatTorus.proj '' Metric.ball p (1 / 2) ⊆ w) :
    IsEmpty (MarkedConnection atlas (univ : Set Torus) w) := by
  refine ⟨fun c => ?_⟩
  have hp : p ∈ Metric.ball p (1 / 2) := Metric.mem_ball_self (by norm_num)
  refine (c.isMarking.2 (Manifold.FlatTorus.proj p)
    ⟨⟨h ⟨p, hp, rfl⟩, mem_univ _⟩, notMem_empty _⟩).2 (Manifold.FlatTorus.proj '' Metric.ball p (1 / 2))
    (Manifold.FlatTorus.isOpenMap_proj _ Metric.isOpen_ball) ⟨p, hp, rfl⟩ (by simp)
    { pieces := {(p, Metric.ball p (1 / 2))}
      isOpen_piece := by
        rintro q rfl
        exact ⟨Metric.isOpen_ball, fun x hx => ⟨⟨hx, isFree_empty x⟩, x, hx, rfl⟩⟩
      exists_piece := by
        rintro m ⟨x, hx, rfl⟩
        exact ⟨_, rfl, x, hx, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro q rfl q' rfl x hx y hy h
        obtain rfl := eq_of_proj_eq hx hy h
        rw [c.bundle.transition_self _ x ⟨hx, isFree_empty x⟩]
        exact liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const } ?_
  exact ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ hT => absurd (h hT.1) hT.2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT => absurd (h hT.1) hT.2,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩

/-- Marked everywhere the torus carries no marked connection. -/
theorem isEmpty_markedConnection_univ :
    IsEmpty (MarkedConnection atlas (univ : Set Torus) univ) :=
  isEmpty_markedConnection 0 (subset_univ _)

end InstantonFloer.Admissible.TorusModel
