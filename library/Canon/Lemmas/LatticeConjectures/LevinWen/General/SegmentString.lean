import Canon.Lemmas.LatticeConjectures.LevinWen.General.Descent
import Canon.Lemmas.LatticeConjectures.LevinWen.General.OpenString
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Region
import Canon.Lemmas.LatticeConjectures.Surface.Segment

/-!
# The open string along a segment of the boundary

In the region of a set `H` of faces each legged boundary dart carries a free dart, its leg. The
corners outside along the segment from a legged dart to the next are the corners of an open
string that empties the first leg, runs on glued darts and ends on the second leg; the other free
darts are away from it.

## Main definitions

* `LatticeConjectures.LevinWenNet.segmentSet`.

## Main results

* `LatticeConjectures.LevinWenNet.isReached_segmentSet`, `legDart_mem_segmentSet_iff`,
  `segmentSet_closed`: the hypotheses on an open string.
* `LatticeConjectures.LevinWenNet.not_mem_segmentSet_of_free`: the other legs are away from it.
-/

namespace LatticeConjectures.LevinWenNet

open CombinatorialMapB

variable {D V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq F]
  {Γ : CombinatorialMapB D V E F} {H : Finset F}

/-- The legged boundary darts of a finite set of faces. -/
abbrev LeggedDart (Γ : CombinatorialMapB D V E F) (H : Finset F) : Type _ :=
  {b : {d // Surface.IsBoundaryDart Γ (H : Set F) d} // Surface.IsLegged Γ (H : Set F) b.1}

/-- A leg is a free dart of the region. -/
theorem legDart_mem_freeDarts (b : LeggedDart Γ H) :
    legDart Γ b ∈ freeDarts Γ (regionVerts Γ H) (regionDarts Γ H) := by
  have hb : Γ.flip b.1.1 ∈ regionDarts Γ H :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (by rw [Γ.flip_flip]; exact b.1.2.1)⟩
  simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rw [legDart, vert_rot_eq Γ]
    exact (isRegion_of_faces Γ H).vert_mem _ hb
  · intro h
    rcases (Finset.mem_filter.1 h).2 with h | h
    · exact b.2 h
    · rw [legDart, face_flip_eq, Equiv.symm_apply_apply] at h
      exact b.1.2.2 h

omit [DecidableEq D] [DecidableEq V] in
/-- The outer ends of boundary darts are glued. -/
theorem flip_mem_regionDarts (x : {d // Surface.IsBoundaryDart Γ (H : Set F) d}) :
    Γ.flip x.1 ∈ regionDarts Γ H :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (by rw [Γ.flip_flip]; exact x.2.1)⟩

variable (hΓ : Γ.IsTrivalent)

/-- The corners of the segment that starts at a legged dart, as a finite set. -/
noncomputable def segmentSet (b : LeggedDart Γ H) : Finset D :=
  (Surface.segmentCorners hΓ b.1 b.2).toFinset

include hΓ

omit [DecidableEq V] [DecidableEq F] in
/-- The corners of a segment: the leg, and the outer ends of the steps up to the next legged
dart. -/
theorem mem_segmentSet {b : LeggedDart Γ H} {d : D} :
    d ∈ segmentSet hΓ b ↔ d = legDart Γ b ∨ ∃ j ≤ Surface.segmentSteps hΓ b.1 b.2,
      d = Γ.flip ((Surface.boundaryPerm hΓ ^ (j + 1)) b.1).1 := by
  simp only [segmentSet, Surface.segmentCorners, List.mem_toFinset, List.mem_cons, List.mem_map,
    List.mem_range, Nat.lt_succ_iff, legDart, eq_comm (a := d)]

omit [DecidableEq D] [DecidableEq V] [DecidableEq F] in
/-- The corner before the first step of a segment is the leg. -/
theorem rot_symm_segment_zero (b : LeggedDart Γ H) :
    Γ.rot.symm ((Surface.boundaryPerm hΓ ^ 1) b.1).1 = legDart Γ b := by
  rw [pow_one, Surface.boundaryPerm_apply, Surface.boundaryNext_of_not_mem b.2, legDart,
    Equiv.symm_apply_eq, Equiv.symm_apply_eq, hΓ.rot_rot_rot]

omit [DecidableEq D] [DecidableEq V] [DecidableEq F] in
/-- The corner before a later step of a segment is the outer end of the step before. -/
theorem rot_symm_segment_succ (b : LeggedDart Γ H) {j : ℕ}
    (hj : j < Surface.segmentSteps hΓ b.1 b.2) :
    Γ.rot.symm ((Surface.boundaryPerm hΓ ^ (j + 2)) b.1).1 =
      Γ.flip ((Surface.boundaryPerm hΓ ^ (j + 1)) b.1).1 := by
  rw [pow_succ' _ (j + 1), Equiv.Perm.mul_apply, Surface.boundaryPerm_apply,
    Surface.boundaryNext_of_mem (not_not.1 (Surface.not_isLegged_segment hΓ b.1 b.2 hj)),
    Equiv.symm_apply_apply]

omit [DecidableEq D] [DecidableEq V] [DecidableEq F] in
/-- The last corner of a segment is beside the leg at its end. -/
theorem rot_segment_last (b : LeggedDart Γ H) :
    Γ.rot (Γ.flip ((Surface.boundaryPerm hΓ ^ (Surface.segmentSteps hΓ b.1 b.2 + 1)) b.1).1) =
      legDart Γ (Surface.nextLegged hΓ b) := by
  rw [legDart, Surface.nextLegged_apply]

/-- **Segments are closed along glued darts.** -/
theorem segmentSet_closed (b : LeggedDart Γ H) :
    ∀ d ∈ regionDarts Γ H, Γ.rot.symm (Γ.flip d) ∈ segmentSet hΓ b ↔ d ∈ segmentSet hΓ b := by
  intro d hd
  rw [mem_segmentSet hΓ, mem_segmentSet hΓ]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · refine Or.inr ⟨0, Nat.zero_le _, ?_⟩
      rw [← rot_symm_segment_zero hΓ b, Equiv.apply_eq_iff_eq] at h
      rw [← h, Γ.flip_flip]
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · refine Or.inr ⟨j + 1, hj, ?_⟩
        rw [← rot_symm_segment_succ hΓ b hj, Equiv.apply_eq_iff_eq] at h
        rw [← h, Γ.flip_flip]
      · exfalso
        rw [Equiv.symm_apply_eq, rot_segment_last hΓ b] at h
        have hfree := legDart_mem_freeDarts (Surface.nextLegged hΓ b)
        rw [← h] at hfree
        exact (Finset.mem_filter.1 hfree).2.2 ((isRegion_of_faces Γ H).flip_mem d hd)
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact absurd hd (Finset.mem_filter.1 (legDart_mem_freeDarts b)).2.2
    · rw [Γ.flip_flip]
      rcases j with _ | j
      · exact Or.inl (rot_symm_segment_zero hΓ b)
      · exact Or.inr ⟨j, by omega, rot_symm_segment_succ hΓ b (by omega)⟩

/-- The corners of a segment are at vertices of the region. -/
theorem vert_mem_of_mem_segmentSet {b : LeggedDart Γ H} {d : D} (hd : d ∈ segmentSet hΓ b) :
    Γ.vert d ∈ regionVerts Γ H := by
  rcases (mem_segmentSet hΓ).1 hd with rfl | ⟨j, -, rfl⟩
  · exact (Finset.mem_filter.1 (legDart_mem_freeDarts b)).2.1
  · exact (isRegion_of_faces Γ H).vert_mem _ (flip_mem_regionDarts _)

omit [DecidableEq V] [DecidableEq F] in
/-- The corners of a segment lie outside the set. -/
theorem face_not_mem_of_mem_segmentSet {b : LeggedDart Γ H} {d : D}
    (hd : d ∈ segmentSet hΓ b) : Γ.face d ∉ H :=
  (Surface.face_segmentCorners hΓ b.1 b.2 (List.mem_toFinset.1 hd)).2

omit [DecidableEq V] [DecidableEq F] in
/-- The segment is on one side of its first leg, unless it comes back to it. -/
theorem legDart_mem_segmentSet_iff {b : LeggedDart Γ H} (hb : Surface.nextLegged hΓ b ≠ b) :
    legDart Γ b ∈ segmentSet hΓ b ↔ Γ.rot.symm (legDart Γ b) ∉ segmentSet hΓ b := by
  refine iff_of_true ((mem_segmentSet hΓ).2 (Or.inl rfl)) fun h => ?_
  rw [mem_segmentSet hΓ, legDart, Equiv.symm_apply_apply] at h
  rcases h with h | ⟨j, hj, h⟩
  · exact (hΓ _).2 h.symm
  · have hx := Subtype.ext (Γ.flip.injective h)
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact Surface.not_isLegged_segment hΓ b.1 b.2 hj (by rw [← hx]; exact b.2)
    · exact hb (Subtype.ext (by rw [Surface.nextLegged_apply, ← hx]))

/-- **A segment is reached from the leg at its end.** -/
theorem isReached_segmentSet {b : LeggedDart Γ H} (hb : Surface.nextLegged hΓ b ≠ b) :
    IsReached Γ (regionVerts Γ H) (regionDarts Γ H) (segmentSet hΓ b) (legDart Γ b) := by
  let n := Surface.segmentSteps hΓ b.1 b.2
  let g : ℕ → D := fun j => Γ.flip ((Surface.boundaryPerm hΓ ^ (j + 1)) b.1).1
  refine isReached_of_list (legDart_mem_freeDarts (Surface.nextLegged hΓ b))
    (fun h => hb (legDart_injective h)) (legDart Γ b :: (List.range n).map g) (g n) ?_
    (Or.inr ?_) fun d hd => ?_
  · rw [List.cons_append, show (List.range n).map g ++ [g n] = (List.range (n + 1)).map g by
      simp [List.range_succ]]
    have key : ∀ j, j ≤ n → List.IsChain
        (fun x y => y ∈ regionDarts Γ H ∧ Γ.rot.symm (Γ.flip y) = x)
        (legDart Γ b :: (List.range (j + 1)).map g) := by
      intro j hj
      induction j with
      | zero =>
        rw [show (List.range (0 + 1)).map g = [g 0] from rfl, List.isChain_cons_cons]
        exact ⟨⟨flip_mem_regionDarts _, by
          rw [Γ.flip_flip, rot_symm_segment_zero hΓ b]⟩, List.isChain_singleton _⟩
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append]
        refine List.isChain_append.2 ⟨ih (by omega), List.isChain_singleton _, fun x hx y hy => ?_⟩
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
          List.getLast?_append] at hx
        simp only [List.getLast?_singleton, Option.some_or, Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hx hy
        exact ⟨flip_mem_regionDarts _, by
          rw [Γ.flip_flip]; exact rot_symm_segment_succ hΓ b (by omega)⟩
    exact key n le_rfl
  · rw [← rot_segment_last hΓ b, Equiv.symm_apply_apply]
  · rcases (mem_segmentSet hΓ).1 hd with rfl | ⟨j, hj, rfl⟩
    · exact List.mem_append_left _ (List.mem_cons_self ..)
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
      · exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- **The other legs are away from a segment**: at a free dart other than the two ends neither
corner is on the segment. -/
theorem not_mem_segmentSet_of_free {b : LeggedDart Γ H} {d : D}
    (hd : d ∈ freeDarts Γ (regionVerts Γ H) (regionDarts Γ H)) (h₀ : d ≠ legDart Γ b)
    (h₁ : d ≠ legDart Γ (Surface.nextLegged hΓ b)) :
    d ∉ segmentSet hΓ b ∧ Γ.rot.symm d ∉ segmentSet hΓ b := by
  have hgl := (Finset.mem_filter.1 hd).2.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases (mem_segmentSet hΓ).1 h with rfl | ⟨j, -, rfl⟩
    · exact h₀ rfl
    · exact hgl (flip_mem_regionDarts _)
  · rcases (mem_segmentSet hΓ).1 h with h | ⟨j, hj, h⟩
    · refine hgl ?_
      rw [Equiv.symm_apply_eq] at h
      rw [h, legDart]
      have hb := flip_mem_regionDarts (Surface.boundaryPerm hΓ b.1)
      rw [Surface.boundaryPerm_apply, Surface.boundaryNext_of_not_mem b.2] at hb
      have he : Γ.rot.symm (Γ.flip b.1.1) = Γ.rot (Γ.rot (Γ.flip b.1.1)) := by
        rw [Equiv.symm_apply_eq, hΓ.rot_rot_rot]
      rw [he] at hb
      simpa [Γ.flip_flip] using (isRegion_of_faces Γ H).flip_mem _ hb
    · rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · refine hgl ?_
        rw [← rot_symm_segment_succ hΓ b hj, Equiv.apply_eq_iff_eq] at h
        rw [h]
        simpa [Γ.flip_flip] using (isRegion_of_faces Γ H).flip_mem _
          (flip_mem_regionDarts ((Surface.boundaryPerm hΓ ^ (j + 2)) b.1))
      · rw [Equiv.symm_apply_eq, rot_segment_last hΓ b] at h
        exact h₁ h

end LatticeConjectures.LevinWenNet
