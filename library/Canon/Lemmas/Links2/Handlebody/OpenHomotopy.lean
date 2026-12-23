/-
The open standard handlebody has the homotopy type of the standard handlebody.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Published2.Handlebody.Open
import Mathlib.Topology.Homotopy.Contractible

/-!
# The homotopy type of the open handlebody

The disc with holes is pushed off its boundary along the collar of its boundary circles, so its
inclusion of the interior is a homotopy equivalence.  The product with an interval gives the
same for the standard handlebody and its interior.

## Main results

* `Published2.Handlebody.nonempty_homotopyEquiv_interior_discWithHoles`: the planar statement.
* `Published2.Handlebody.nonempty_homotopyEquiv`: the statement for the open handlebody.
-/

open Set Manifold3 Manifold3.SmoothModel Manifold3.FrontierPush
open scoped unitInterval

noncomputable section

namespace Published2.Handlebody

/-- The signed length by which the point `z` of the disc with holes is moved along `field g z` at
the time `u`.  The field points to the boundary, so the length is minus half of what is missing in
the capped distance of `z` to the boundary: the point moves off the boundary. -/
def pushAmount (g : ℕ) (u : ℝ) (z : ℂ) : ℝ := u * ((depth g z - 1 / 20) / 2)

/-- The push off the boundary at the time `u`. -/
def push (g : ℕ) (u : ℝ) (z : ℂ) : ℂ := z + (pushAmount g u z : ℂ) * field g z

/-- The push is continuous in the time and the point. -/
theorem continuous_push (g : ℕ) : Continuous fun p : ℝ × ℂ => push g p.1 p.2 := by
  have h1 := continuous_field g
  have h2 := continuous_depth g
  unfold push pushAmount
  fun_prop

/-- The push starts with the identity. -/
theorem push_zero (g : ℕ) (z : ℂ) : push g 0 z = z := by
  simp [push, pushAmount]

/-- A point of the disc with holes lies in the interior exactly when its capped distance to the
boundary is positive. -/
theorem mem_interior_iff_depth_pos {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    z ∈ interior (discWithHoles g) ↔ 0 < depth g z := by
  rw [← self_sdiff_frontier, mem_sdiff, ← depth_eq_zero_iff hz, (depth_spec hz).1.lt_iff_ne']
  exact and_iff_right hz

/-- The push stays in the disc with holes, and the capped distance to the boundary grows. -/
theorem push_spec {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    push g u z ∈ discWithHoles g ∧
      depth g (push g u z) = depth g z + u * ((1 / 20 - depth g z) / 2) := by
  obtain ⟨hd0, hd1, -⟩ := depth_spec hz
  rcases hd1.eq_or_lt with h | h
  · have : push g u z = z := by simp [push, pushAmount, h]
    rw [this, h]
    exact ⟨hz, by ring⟩
  · obtain ⟨h2, h3, -⟩ := shift_spec hz h (s := pushAmount g u z)
      (by unfold pushAmount; nlinarith) (by unfold pushAmount; nlinarith)
    exact ⟨h2, h3.trans (by unfold pushAmount; ring)⟩

/-- At positive times the push carries the disc with holes to its interior. -/
theorem push_mem_interior {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) {u : ℝ} (h0 : 0 < u)
    (h1 : u ≤ 1) : push g u z ∈ interior (discWithHoles g) := by
  obtain ⟨h2, h3⟩ := push_spec hz h0.le h1
  obtain ⟨hd0, hd1, -⟩ := depth_spec hz
  rw [mem_interior_iff_depth_pos h2, h3]
  rcases hd0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith

/-- The push keeps the interior of the disc with holes. -/
theorem push_mem_interior_of_mem {g : ℕ} {z : ℂ} (hz : z ∈ interior (discWithHoles g)) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 1) : push g u z ∈ interior (discWithHoles g) := by
  rcases h0.eq_or_lt with rfl | h
  · rwa [push_zero]
  · exact push_mem_interior (interior_subset hz) h h1

/-- The inclusion of the interior of the disc with holes is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_interior_discWithHoles (g : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (interior (discWithHoles g)) (discWithHoles g)) := by
  have hc := continuous_push g
  refine ⟨⟨⟨inclusion interior_subset, continuous_inclusion _⟩,
    ⟨fun z => ⟨push g 1 z, push_mem_interior z.2 one_pos le_rfl⟩, by fun_prop⟩, ⟨?_⟩, ⟨?_⟩⟩⟩
  · exact
      { toFun := fun p => ⟨push g (1 - p.1) p.2, push_mem_interior_of_mem p.2.2
          (by linarith [p.1.2.2]) (by linarith [p.1.2.1])⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (by simp)
        map_one_left := fun z => Subtype.ext (by simp [push_zero]) }
  · exact
      { toFun := fun p => ⟨push g (1 - p.1) p.2, (push_spec p.2.2
          (by linarith [p.1.2.2]) (by linarith [p.1.2.1])).1⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (by simp)
        map_one_left := fun z => Subtype.ext (by simp [push_zero]) }

/-- The open standard handlebody is homotopy equivalent to the standard handlebody. -/
theorem nonempty_homotopyEquiv (g : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (openHandlebody g) (handlebody g)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_interior_discWithHoles g
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 zero_lt_one)
  obtain ⟨h⟩ := ContractibleSpace.hequiv (Ioo (0 : ℝ) 1) (Icc (0 : ℝ) 1)
  exact ⟨(((Homeomorph.setCongr (interior_handlebody g)).trans
    (Homeomorph.Set.prod _ _)).toHomotopyEquiv.trans (e.prodCongr h)).trans
      (Homeomorph.Set.prod _ _).symm.toHomotopyEquiv⟩

end Published2.Handlebody
