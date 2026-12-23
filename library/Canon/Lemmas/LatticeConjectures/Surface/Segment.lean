/-
The legs of a piece of a set of faces and the stretches of boundary between them.
-/
import Canon.Lemmas.CombinatorialMap.FirstReturn
import Canon.Lemmas.LatticeConjectures.Surface.Boundary

/-!
# Legs and segments

A boundary dart is legged when the third dart at its head is a leg. The boundary from one legged
dart to the next is a segment. All its steps but the ends turn, so one face lies outside along
the whole segment: the face between the two legs. When a piece has one boundary circle, its legged
darts form one cycle of the next legged dart, so they can be listed round the circle.

## Main definitions

* `LatticeConjectures.Surface.IsLegged`, `LatticeConjectures.Surface.segmentSteps`,
  `LatticeConjectures.Surface.segmentCorners`, `LatticeConjectures.Surface.nextLegged`.

## Main results

* `LatticeConjectures.Surface.face_flip_segment`: one face outside along a segment.
* `LatticeConjectures.Surface.sameCycle_nextLegged`: the legs of a piece form one cycle.
* `LatticeConjectures.Surface.exists_free_legs`: one leg left free in each piece, as
  `mem_of_two_of_three` needs, and an order of the others towards it.
-/

namespace LatticeConjectures.Surface

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} {H : Set F}

/-- A boundary dart is legged when the third dart at its head has its left side outside the set,
and then both sides: it is a leg. -/
def IsLegged (M : CombinatorialMapB D V E F) (H : Set F) (b : D) : Prop :=
  M.face (M.rot (M.flip b)) ∉ H

variable (hM : M.IsTrivalent)
include hM

/-- Behind a legged dart some power of the boundary step is legged again. -/
theorem exists_pow_isLegged (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) :
    ∃ n : ℕ, IsLegged M H ((boundaryPerm hM ^ (n + 1)) b).1 := by
  obtain ⟨i, hi, -, he⟩ := (Equiv.Perm.SameCycle.refl (boundaryPerm hM) b).exists_pow_eq''
  exact ⟨i - 1, by rw [Nat.sub_add_cancel hi, he]; exact hb⟩

open Classical in
/-- The number of turns between a legged dart and the next one. -/
noncomputable def segmentSteps (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) : ℕ :=
  Nat.find (exists_pow_isLegged hM b hb)

/-- A segment ends at a legged dart. -/
theorem isLegged_segment_end (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) :
    IsLegged M H ((boundaryPerm hM ^ (segmentSteps hM b hb + 1)) b).1 := by
  classical
  exact Nat.find_spec (exists_pow_isLegged hM b hb)

/-- Before its end a segment only turns. -/
theorem not_isLegged_segment (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) {j : ℕ}
    (hj : j < segmentSteps hM b hb) :
    ¬IsLegged M H ((boundaryPerm hM ^ (j + 1)) b).1 := by
  classical
  exact Nat.find_min (exists_pow_isLegged hM b hb) hj

/-- The first dart of a segment runs along the face of its legged dart and has the face after the
leg on its right. -/
theorem face_flip_boundaryNext_of_legged {d : D} (h : IsLegged M H d) :
    M.face (M.flip (boundaryNext M H d)) = M.face (M.rot (M.flip d)) := by
  rw [boundaryNext_of_not_mem h, face_flip_eq, show M.rot.symm (M.rot.symm (M.flip d)) =
    M.rot (M.flip d) by rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hM.rot_rot_rot]]

omit hM in
/-- Where the boundary turns, the face outside stays the same. -/
theorem face_flip_boundaryNext_of_not_legged {d : D} (h : ¬IsLegged M H d) :
    M.face (M.flip (boundaryNext M H d)) = M.face (M.flip d) := by
  rw [boundaryNext_of_mem (not_not.1 h), face_flip_eq, Equiv.symm_apply_apply]

/-- **One face outside along a segment**: the face between the leg at its start and the next. -/
theorem face_flip_segment (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) {j : ℕ}
    (hj : j ≤ segmentSteps hM b hb) :
    M.face (M.flip ((boundaryPerm hM ^ (j + 1)) b).1) = M.face (M.rot (M.flip b.1)) := by
  induction j with
  | zero =>
    rw [pow_one, boundaryPerm_apply]
    exact face_flip_boundaryNext_of_legged hM hb
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, boundaryPerm_apply,
      face_flip_boundaryNext_of_not_legged (not_isLegged_segment hM b hb (by omega))]
    exact ih (by omega)

/-- The corners outside along a segment, each given by its dart: the one after the leg at the
start, one at each turn, and the one before the leg at the end. -/
noncomputable def segmentCorners (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) :
    List D :=
  M.rot (M.flip b.1) ::
    (List.range (segmentSteps hM b hb + 1)).map fun j =>
      M.flip ((boundaryPerm hM ^ (j + 1)) b).1

/-- The corners along a segment lie in one face, outside the set. -/
theorem face_segmentCorners (b : {d // IsBoundaryDart M H d}) (hb : IsLegged M H b.1) {a : D}
    (ha : a ∈ segmentCorners hM b hb) :
    M.face a = M.face (M.rot (M.flip b.1)) ∧ M.face a ∉ H := by
  simp only [segmentCorners, List.mem_cons, List.mem_map, List.mem_range] at ha
  have : M.face a = M.face (M.rot (M.flip b.1)) := by
    rcases ha with rfl | ⟨j, hj, rfl⟩
    · rfl
    · exact face_flip_segment hM b hb (by omega)
  exact ⟨this, this ▸ hb⟩

/-- The end of a segment as a map on legged boundary darts is injective. -/
theorem segment_end_injective :
    Function.Injective fun b : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1} =>
      (⟨(boundaryPerm hM ^ (segmentSteps hM b.1 b.2 + 1)) b.1, isLegged_segment_end hM b.1 b.2⟩ :
        {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1}) := by
  suffices key : ∀ a c : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1},
      segmentSteps hM a.1 a.2 ≤ segmentSteps hM c.1 c.2 →
      (boundaryPerm hM ^ (segmentSteps hM a.1 a.2 + 1)) a.1 =
        (boundaryPerm hM ^ (segmentSteps hM c.1 c.2 + 1)) c.1 → a = c by
    intro a c h
    rcases le_total (segmentSteps hM a.1 a.2) (segmentSteps hM c.1 c.2) with hle | hle
    · exact key a c hle (congrArg Subtype.val h)
    · exact (key c a hle (congrArg Subtype.val h).symm).symm
  intro a c hle h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show segmentSteps hM a.1 a.2 + k + 1 = segmentSteps hM a.1 a.2 + 1 + k by omega,
    pow_add _ (segmentSteps hM a.1 a.2 + 1) k, Equiv.Perm.mul_apply] at h
  have hac := (boundaryPerm hM ^ (segmentSteps hM a.1 a.2 + 1)).injective h
  rcases k with _ | k
  · exact Subtype.ext (by simpa using hac)
  · exact absurd (hac ▸ a.2) (not_isLegged_segment hM c.1 c.2 (by omega))

/-- The permutation of the legged boundary darts that sends each to the end of its segment. -/
noncomputable def nextLegged :
    Equiv.Perm {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1} :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (segment_end_injective hM))

/-- The next legged dart is the end of the segment. -/
theorem nextLegged_apply (b : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1}) :
    (nextLegged hM b).1 = (boundaryPerm hM ^ (segmentSteps hM b.1 b.2 + 1)) b.1 :=
  rfl

/-- Two legged darts follow each other under `nextLegged` exactly when they lie on one boundary
circle. -/
theorem sameCycle_nextLegged_iff
    (b c : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1}) :
    (nextLegged hM).SameCycle b c ↔ (boundaryPerm hM).SameCycle b.1 c.1 := by
  refine sameCycle_iff_of_firstReturn (boundaryPerm hM) (nextLegged hM) Subtype.val
    Subtype.val_injective (fun x => ⟨segmentSteps hM x.1 x.2, ?_, fun m hm => ?_⟩) b c
  · rw [nextLegged_apply, Equiv.Perm.iterate_eq_pow]
  · rintro ⟨y, hy⟩
    rw [Equiv.Perm.iterate_eq_pow] at hy
    exact not_isLegged_segment hM x.1 x.2 hm (hy ▸ y.2)

/-- **The legs of a piece form one cycle.** -/
theorem sameCycle_nextLegged [Fintype D] [DecidableEq V]
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) →
      (∀ d, z d ≠ 0 → M.face d ∈ H ∨ M.face (M.flip d) ∈ H) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
        ∀ d, z d = m (M.face d) + m (M.face (M.flip d)))
    (b c : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1})
    (h : Linked M H (M.face b.1.1) (M.face c.1.1)) : (nextLegged hM).SameCycle b c :=
  (sameCycle_nextLegged_iff hM b c).2 (sameCycle_boundaryPerm hM hcyc b.1 c.1 h)

/-- Every dart with both sides outside the set, at a vertex with an edge of the set, is the leg of
one legged boundary dart. -/
theorem exists_legged_of_leg {r y : D} (hr : M.face r ∉ H) (hr' : M.face (M.flip r) ∉ H)
    (hv : M.vert y = M.vert r) (hy : M.face y ∈ H ∨ M.face (M.flip y) ∈ H) :
    ∃ b : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1},
      M.rot (M.flip b.1.1) = r := by
  have hsym : M.rot.symm r = M.rot (M.rot r) := by
    rw [Equiv.symm_apply_eq, hM.rot_rot_rot]
  rw [face_flip_eq, hsym] at hr'
  have h1 : M.face (M.rot r) ∈ H := by
    rcases hM.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
    · rcases hy with hy | hy
      · exact absurd hy hr
      · rw [face_flip_eq, hsym] at hy
        exact absurd hy hr'
    · rcases hy with hy | hy
      · exact hy
      · rw [face_flip_eq, Equiv.symm_apply_apply] at hy
        exact absurd hy hr
    · rcases hy with hy | hy
      · exact absurd hy hr'
      · rwa [face_flip_eq, Equiv.symm_apply_apply] at hy
  refine ⟨⟨⟨M.flip (M.rot (M.rot r)), ?_, ?_⟩, ?_⟩, ?_⟩
  · rwa [face_flip_eq, Equiv.symm_apply_apply]
  · rwa [M.flip_flip]
  · rw [IsLegged, M.flip_flip, hM.rot_rot_rot]
    exact hr
  · rw [M.flip_flip, hM.rot_rot_rot]

/-- **Free legs.** In each piece with legs one legged dart can be left free: no two free ones have
heads joined by edges of the set, and every legged dart has a distance to a free one along the
segments, zero for the free ones and one less at the end of each segment. -/
theorem exists_free_legs [Fintype D] [DecidableEq V]
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) →
      (∀ d, z d ≠ 0 → M.face d ∈ H ∨ M.face (M.flip d) ∈ H) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
        ∀ d, z d = m (M.face d) + m (M.face (M.flip d))) :
    ∃ (free : Set {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1})
      (dist : {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1} → ℕ),
      (∀ x ∈ (fun b => M.vert (M.flip b.1.1)) '' free,
        ∀ y ∈ (fun b => M.vert (M.flip b.1.1)) '' free,
          Joined M {d | M.face d ∈ H ∨ M.face (M.flip d) ∈ H} x y → x = y) ∧
      (∀ b, dist b = 0 ↔ b ∈ free) ∧
      ∀ b, b ∉ free → dist (nextLegged hM b) + 1 = dist b := by
  classical
  let r : Setoid {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1} :=
    Equiv.Perm.SameCycle.setoid (nextLegged hM)
  let free : Set {b : {d // IsBoundaryDart M H d} // IsLegged M H b.1} :=
    {b | (Quotient.mk r b).out = b}
  have hex : ∀ b, ∃ n : ℕ, (nextLegged hM ^ n) b ∈ free := fun b => by
    obtain ⟨n, hn⟩ := (Quotient.mk_out (s := r) b).symm.exists_nat_pow_eq
    exact ⟨n, by rw [hn]; change _ = _; rw [Quotient.out_eq]⟩
  refine ⟨free, fun b => Nat.find (hex b), ?_, fun b => by simp, fun b hb => ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hj
    have hside : ∀ x : {d // IsBoundaryDart M H d},
        ∃ a, M.face a = M.face x.1 ∧ M.vert a = M.vert (M.flip x.1) := fun x =>
      ⟨M.rot.symm (M.flip x.1), by rw [← face_flip_eq, M.flip_flip],
        by rw [← vert_rot_apply M (M.rot.symm (M.flip x.1)), Equiv.apply_symm_apply]⟩
    obtain ⟨a, ha, hav⟩ := hside b.1
    obtain ⟨e, he, hev⟩ := hside c.1
    beta_reduce at hj ⊢
    rw [← hav, ← hev] at hj
    have hl := linked_of_joined hM (ha ▸ b.1.2.1) (he ▸ c.1.2.1) hj
    rw [ha, he] at hl
    have hq : (Quotient.mk r b) = Quotient.mk r c :=
      Quotient.sound (sameCycle_nextLegged hM hcyc b c hl)
    rw [← (hb : _ = b), hq, (hc : _ = c)]
  · change Nat.find (hex (nextLegged hM b)) + 1 = Nat.find (hex b)
    rw [Nat.find_comp_succ (hex b) (by
      obtain ⟨n, hn⟩ := hex (nextLegged hM b)
      exact ⟨n, by rw [pow_succ, Equiv.Perm.mul_apply]; exact hn⟩)
      (by simpa using hb)]
    simp only [pow_succ, Equiv.Perm.mul_apply]

end LatticeConjectures.Surface
