/-
The maps of a matching of split cubes on the faces at the moving crossing.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.FaceHomotopy

/-!
# The maps of faces of matched split cubes

The moving crossing is first in one cube and last in the other.  A matching gives one map between
the smooth faces there, an isomorphism, and one between the thick faces, through their small
parts.  Their sum commutes with the steps at the two other crossings, down or up, and with the
steps at the moving one up to a defect that the small parts do not see.  So it serves all four
choices of signs.

* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLast`, `SplitMatch.lastToFirst`: the maps.
* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLast_inner_down`, `_up`,
  `SplitMatch.lastToFirst_inner_down`, `_up`: they commute with the steps at the other crossings.
* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLast_defect_down`, `_up`,
  `SplitMatch.lastToFirst_defect_down`, `_up`: the defect vanishes on or in the small part.
* `KhovanovStudies.LasagnaBraid.SplitMatch.lastToFirst_firstToLast`: there and back is the projection.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  {K : SplitCube R S} {L : SplitCube R S'}

namespace SplitCube

variable (K : SplitCube R S)

/-- Down at `c` from the kernel at the top. -/
theorem down_topPart (x : S .abc) : K.down (show IsDrop 2 .abc .ab by decide) (K.topPart x) =
    K.down (show IsDrop 2 .abc .ab by decide) x + K.up (show IsDrop 1 .ab .a by decide)
      (K.ret (K.down (show IsDrop 1 .abc .ac by decide) x)) := by
  simp [topPart, K.down_up_sec]

/-- Down at `a` from the kernel at the top. -/
theorem down_topPart_last (x : S .abc) :
    K.down (show IsDrop 0 .abc .bc by decide) (K.topPart x) =
      K.down (show IsDrop 0 .abc .bc by decide) x + K.up (show IsDrop 1 .bc .c by decide)
        (K.turn (K.ret (K.down (show IsDrop 1 .abc .ac by decide) x))) := by
  simp [topPart, K.down_up_sec_last]

/-- Down at `b` from the kernel at the top, through the face at `a`. -/
theorem down_mid_topPart (x : S .abc) :
    K.down (show IsDrop 1 .abc .ac by decide) (K.topPart x) =
      K.sec (K.down (show IsDrop 1 .ab .a by decide)
        (K.down (show IsDrop 2 .abc .ab by decide) (K.topPart x))) := by
  rw [← K.down_down (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide)
    (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide) (by decide)]
  refine sub_eq_zero.1 (K.eq_zero _ ?_ ?_)
  · simp [map_sub, K.down_sec]
  · simp [map_sub, K.ret_sec, K.ret_down_topPart]

/-- Down at `b` from the kernel at the top, through the face at `c`. -/
theorem down_mid_topPart_last (x : S .abc) :
    K.down (show IsDrop 1 .abc .ac by decide) (K.topPart x) =
      K.sec (K.turnBack (K.down (show IsDrop 1 .bc .c by decide)
        (K.down (show IsDrop 0 .abc .bc by decide) (K.topPart x)))) := by
  rw [K.down_down (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide)
    (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide) (by decide)]
  refine sub_eq_zero.1 (K.eq_zero_last _ ?_ ?_)
  · simp [map_sub, K.down_sec_turnBack]
  · simp [map_sub, K.ret_sec, K.ret_down_topPart]

/-- The way back carries the step up at `c` to that at `a`. -/
theorem turnBack_up (o : S .none) : K.turnBack (K.up (show IsDrop 2 .c .none by decide) o) =
    K.up (show IsDrop 0 .a .none by decide) o := by
  rw [← K.turn_up, K.turnBack_turn_apply]

/-- The steps down from `{a}` after the way back and from `{c}` agree. -/
theorem down_turnBack (r : S .c) : K.down (show IsDrop 0 .a .none by decide) (K.turnBack r) =
    K.down (show IsDrop 2 .c .none by decide) r := by
  rw [← K.down_turn, K.turn_turnBack_apply]

/-- The retraction of the step up at `a` turns back. -/
@[simp]
theorem ret_up_fst (r : S .c) :
    K.ret (K.up (show IsDrop 0 .ac .c by decide) r) = K.turnBack r :=
  rfl

/-- Down at `a` after the section turns. -/
@[simp]
theorem down_sec_fst (p : S .a) :
    K.down (show IsDrop 0 .ac .c by decide) (K.sec p) = K.turn p :=
  rfl

/-- The idempotent after the step up at `c`. -/
theorem topPart_up (y : S .ab) : K.topPart (K.up (show IsDrop 2 .abc .ab by decide) y) =
    K.up (show IsDrop 2 .abc .ab by decide) y + K.up (show IsDrop 1 .abc .ac by decide)
      (K.sec (K.down (show IsDrop 1 .ab .a by decide) y)) := by
  simp [topPart, K.ret_down_up]

/-- The idempotent after the step up at `a`. -/
theorem topPart_up_last (y : S .bc) : K.topPart (K.up (show IsDrop 0 .abc .bc by decide) y) =
    K.up (show IsDrop 0 .abc .bc by decide) y + K.up (show IsDrop 1 .abc .ac by decide)
      (K.sec (K.turnBack (K.down (show IsDrop 1 .bc .c by decide) y))) := by
  simp [topPart, K.ret_down_up_last]

/-- The idempotent sees of the middle corner the part under the face at `a`. -/
theorem topPart_up_mid (w : S .ac) : K.topPart (K.up (show IsDrop 1 .abc .ac by decide) w) =
    K.topPart (K.up (show IsDrop 2 .abc .ab by decide)
      (K.up (show IsDrop 1 .ab .a by decide) (K.ret w))) := by
  have h0 : ∀ p, K.topPart (K.up (show IsDrop 1 .abc .ac by decide) (K.sec p)) = 0 := fun p => by
    simp [topPart, K.detour]
  conv_lhs => rw [← K.middle_eq w]
  simp [h0, K.up_up (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide)
    (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide) (by decide)]

/-- The idempotent sees of the middle corner the part under the face at `c`. -/
theorem topPart_up_mid_last (w : S .ac) :
    K.topPart (K.up (show IsDrop 1 .abc .ac by decide) w) =
      K.topPart (K.up (show IsDrop 0 .abc .bc by decide)
        (K.up (show IsDrop 1 .bc .c by decide) (K.turn (K.ret w)))) := by
  rw [← K.up_up (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide)
    (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide) (by decide),
    K.topPart_up_mid, K.topPart_up_mid (w := K.up (show IsDrop 0 .ac .c by decide) _),
    show ∀ r, K.ret (K.up (show IsDrop 0 .ac .c by decide) r) = K.turnBack r from fun _ => rfl,
    K.turnBack_turn_apply]

end SplitCube

namespace SplitMatch

variable (m : SplitMatch K L)

/-- Down at `b'` from the last pair. -/
theorem bc_down (x : S .bc) : L.down (show IsDrop 1 .ab .a by decide) (m.bc x) =
    L.turnBack (m.b (K.down (show IsDrop 2 .bc .b by decide) x)) := by
  rw [← m.bc_down_mid, L.turnBack_turn_apply]

/-- Up at `b` to the first pair, from `{a}`. -/
theorem ab_up (p : S .a) : m.ab (K.up (show IsDrop 1 .ab .a by decide) p) =
    L.up (show IsDrop 2 .bc .b by decide) (m.c (K.turn p)) := by
  rw [← m.ab_up_mid, K.turnBack_turn_apply]

/-- The components from the cube with the moving crossing first. -/
def firstToLastEntry : ∀ x y, S x →ₗ[R] S' y
  | .none, .none => m.none.toLinearMap
  | .b, .a => L.turnBack ∘ₗ m.b.toLinearMap
  | .c, .b => m.c.toLinearMap
  | .bc, .ab => m.bc.toLinearMap
  | .abc, .abc => m.top
  | .ab, .bc => m.ab.toLinearMap
  | .ac, .bc => -(m.ab.toLinearMap ∘ₗ K.up (show IsDrop 1 .ab .a by decide) ∘ₗ K.ret)
  | .ab, .ac =>
    -(L.sec ∘ₗ L.turnBack ∘ₗ L.down (show IsDrop 1 .bc .c by decide) ∘ₗ m.ab.toLinearMap)
  | .ac, .ac => L.sec ∘ₗ L.turnBack ∘ₗ L.down (show IsDrop 1 .bc .c by decide) ∘ₗ
      m.ab.toLinearMap ∘ₗ K.up (show IsDrop 1 .ab .a by decide) ∘ₗ K.ret
  | _, _ => 0

/-- The components from the cube with the moving crossing last. -/
def lastToFirstEntry : ∀ x y, S x →ₗ[R] S' y
  | .none, .none => m.none.toLinearMap
  | .a, .b => m.c.toLinearMap ∘ₗ K.turn
  | .b, .c => m.b.toLinearMap
  | .ab, .bc => m.ab.toLinearMap
  | .abc, .abc => m.top
  | .bc, .ab => m.bc.toLinearMap
  | .ac, .ab =>
    -(m.bc.toLinearMap ∘ₗ K.up (show IsDrop 1 .bc .c by decide) ∘ₗ K.turn ∘ₗ K.ret)
  | .bc, .ac => -(L.sec ∘ₗ L.down (show IsDrop 1 .ab .a by decide) ∘ₗ m.bc.toLinearMap)
  | .ac, .ac => L.sec ∘ₗ L.down (show IsDrop 1 .ab .a by decide) ∘ₗ m.bc.toLinearMap ∘ₗ
      K.up (show IsDrop 1 .bc .c by decide) ∘ₗ K.turn ∘ₗ K.ret
  | _, _ => 0

/-- The map of the faces, the moving crossing first in the source. -/
def firstToLast : (∀ x, S x) →ₗ[R] ∀ x, S' x :=
  crossMap m.firstToLastEntry

/-- The map of the faces, the moving crossing last in the source. -/
def lastToFirst : (∀ x, S x) →ₗ[R] ∀ x, S' x :=
  crossMap m.lastToFirstEntry

/-- Down at `b'` from the top into the face at `c'`. -/
theorem top_down_mid_last (x : S .abc) : L.down (show IsDrop 1 .abc .ac by decide) (m.top x) =
    L.sec (L.turnBack (L.down (show IsDrop 1 .bc .c by decide)
      (m.ab (K.down (show IsDrop 2 .abc .ab by decide) (K.topPart x))))) := by
  rw [← m.topPart_top, L.down_mid_topPart_last, m.topPart_top, m.top_down_fst]

/-- Down at `b'` from the top into the face at `a'`. -/
theorem top_down_mid_fst (x : S .abc) : L.down (show IsDrop 1 .abc .ac by decide) (m.top x) =
    L.sec (L.down (show IsDrop 1 .ab .a by decide)
      (m.bc (K.down (show IsDrop 0 .abc .bc by decide) (K.topPart x)))) := by
  rw [← m.topPart_top, L.down_mid_topPart, m.topPart_top, m.top_down_last]

/-- Up at `c` to the top, through the face at `c'`. -/
theorem top_up_eq (x : S .ab) : m.top (K.up (show IsDrop 2 .abc .ab by decide) x) =
    L.up (show IsDrop 0 .abc .bc by decide) (m.ab x) + L.up (show IsDrop 1 .abc .ac by decide)
      (L.sec (L.turnBack (L.down (show IsDrop 1 .bc .c by decide) (m.ab x)))) := by
  rw [m.top_up_last, L.topPart_up_last]

/-- Up at `a` to the top, through the face at `a'`. -/
theorem top_up_eq_last (x : S .bc) : m.top (K.up (show IsDrop 0 .abc .bc by decide) x) =
    L.up (show IsDrop 2 .abc .ab by decide) (m.bc x) + L.up (show IsDrop 1 .abc .ac by decide)
      (L.sec (L.down (show IsDrop 1 .ab .a by decide) (m.bc x))) := by
  rw [m.top_up_fst, L.topPart_up]

/-- Up at `b` to the top. -/
theorem top_up_mid (w : S .ac) : m.top (K.up (show IsDrop 1 .abc .ac by decide) w) =
    m.top (K.up (show IsDrop 2 .abc .ab by decide)
      (K.up (show IsDrop 1 .ab .a by decide) (K.ret w))) := by
  rw [← m.top_topPart, K.topPart_up_mid, m.top_topPart]

/-- Up at `b` to the top, through the face at `c`. -/
theorem top_up_mid_last (w : S .ac) : m.top (K.up (show IsDrop 1 .abc .ac by decide) w) =
    m.top (K.up (show IsDrop 0 .abc .bc by decide)
      (K.up (show IsDrop 1 .bc .c by decide) (K.turn (K.ret w)))) := by
  rw [← m.top_topPart, K.topPart_up_mid_last, m.top_topPart]

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The map commutes with the steps down at the other crossings. -/
theorem firstToLast_inner_down (v : ∀ x, S x) :
    m.firstToLast (K.firstInner false v) = L.lastInner false (m.firstToLast v) := by
  funext y
  cases y <;>
    simp [firstToLast, SplitCube.firstInner, SplitCube.lastInner, crossMap_apply,
      TwoWayCube.sum_corners, firstToLastEntry, K.edge_one_down, K.edge_two_down,
      L.edge_zero_down, L.edge_one_down, L.down_sec_turnBack, m.bc_down_fst, m.bc_down,
      m.c_down, m.top_down_fst, m.top_down_mid_last, K.down_topPart, L.down_turnBack, m.b_down]
  all_goals try abel

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The map commutes with the steps up at the other crossings. -/
theorem firstToLast_inner_up (v : ∀ x, S x) :
    m.firstToLast (K.firstInner true v) = L.lastInner true (m.firstToLast v) := by
  funext y
  cases y <;>
    simp [firstToLast, SplitCube.firstInner, SplitCube.lastInner, crossMap_apply,
      TwoWayCube.sum_corners, firstToLastEntry, K.edge_one_up, K.edge_two_up,
      L.edge_zero_up, L.edge_one_up, K.ret_up, m.b_up, m.c_up, m.bc_up_last, m.bc_up_mid,
      L.turnBack_up, m.top_up_mid, m.top_up_eq]
  all_goals try abel

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The map commutes with the steps down at the other crossings. -/
theorem lastToFirst_inner_down (v : ∀ x, S x) :
    m.lastToFirst (K.lastInner false v) = L.firstInner false (m.lastToFirst v) := by
  funext y
  cases y <;>
    simp [lastToFirst, SplitCube.firstInner, SplitCube.lastInner, crossMap_apply,
      TwoWayCube.sum_corners, lastToFirstEntry, K.edge_zero_down, K.edge_one_down,
      L.edge_one_down, L.edge_two_down, L.down_sec, m.ab_down_mid, m.ab_down_last,
      m.b_down, m.c_down, m.top_down_last, m.top_down_mid_fst, K.down_topPart_last, K.down_turn]
  all_goals try abel

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The map commutes with the steps up at the other crossings. -/
theorem lastToFirst_inner_up (v : ∀ x, S x) :
    m.lastToFirst (K.lastInner true v) = L.firstInner true (m.lastToFirst v) := by
  funext y
  cases y <;>
    simp [lastToFirst, SplitCube.firstInner, SplitCube.lastInner, crossMap_apply,
      TwoWayCube.sum_corners, lastToFirstEntry, K.edge_zero_up, K.edge_one_up, L.edge_one_up,
      L.edge_two_up, m.b_up, m.c_up, m.ab_up, m.ab_up_fst, K.turn_up, m.top_up_mid_last,
      m.top_up_eq_last]
  all_goals try abel

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The defect at the moving crossing vanishes on the small part, the crossing stepping down. -/
theorem firstToLast_defect_down (v : ∀ x, S x) :
    m.firstToLast (K.edge 0 false (K.firstProj v)) =
      L.edge 2 false (m.firstToLast (K.firstProj v)) := by
  funext y
  cases y <;>
    simp [firstToLast, SplitCube.firstProj, crossMap_apply, TwoWayCube.sum_corners,
      firstToLastEntry, SplitCube.firstProjEntry, K.edge_zero_down, L.edge_two_down,
      m.top_down_last, K.topPart_topPart, m.ab_down_mid, m.ab_down_last, K.ret_sec, L.down_sec]
  all_goals try abel

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The defect at the moving crossing vanishes in the small part, the crossing stepping up. -/
theorem firstToLast_defect_up (v : ∀ x, S x) :
    L.lastProj (m.firstToLast (K.edge 0 true v)) =
      L.lastProj (L.edge 2 true (m.firstToLast v)) := by
  funext y
  cases y <;>
    simp [firstToLast, SplitCube.lastProj, crossMap_apply, TwoWayCube.sum_corners,
      firstToLastEntry, SplitCube.lastProjEntry, K.edge_zero_up, L.edge_two_up, m.top_up_fst,
      L.topPart_topPart, L.ret_sec, L.ret_up, m.ab_up_fst, m.ab_up_mid]

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The defect at the moving crossing vanishes on the small part, the crossing stepping down. -/
theorem lastToFirst_defect_down (v : ∀ x, S x) :
    m.lastToFirst (K.edge 2 false (K.lastProj v)) =
      L.edge 0 false (m.lastToFirst (K.lastProj v)) := by
  funext y
  cases y <;>
    simp [lastToFirst, SplitCube.lastProj, crossMap_apply, TwoWayCube.sum_corners,
      lastToFirstEntry, SplitCube.lastProjEntry, K.edge_two_down, L.edge_zero_down,
      m.top_down_fst, K.topPart_topPart, K.ret_sec, K.down_sec, m.bc_down, m.bc_down_fst]
  all_goals try abel

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- The defect at the moving crossing vanishes in the small part, the crossing stepping up. -/
theorem lastToFirst_defect_up (v : ∀ x, S x) :
    L.firstProj (m.lastToFirst (K.edge 2 true v)) =
      L.firstProj (L.edge 0 true (m.lastToFirst v)) := by
  funext y
  cases y <;>
    simp [lastToFirst, SplitCube.firstProj, crossMap_apply, TwoWayCube.sum_corners,
      lastToFirstEntry, SplitCube.firstProjEntry, K.edge_two_up, L.edge_zero_up, m.top_up_last,
      L.topPart_topPart, L.ret_sec, K.ret_up, m.bc_up_last, m.bc_up_mid]

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- **There and back, the moving crossing first, is the projection.** -/
theorem lastToFirst_firstToLast (v : ∀ x, S x) :
    m.symm.lastToFirst (m.firstToLast v) = K.firstProj v := by
  funext y
  cases y <;>
    simp [firstToLast, lastToFirst, SplitCube.firstProj, crossMap_apply,
      TwoWayCube.sum_corners, firstToLastEntry, lastToFirstEntry, SplitCube.firstProjEntry,
      symm, m.topBack_top, L.ret_sec, m.ab_down_mid]

set_option maxHeartbeats 1000000 in
-- all corners of both cubes are checked
/-- **There and back, the moving crossing last, is the projection.** -/
theorem firstToLast_lastToFirst (v : ∀ x, S x) :
    m.symm.firstToLast (m.lastToFirst v) = K.lastProj v := by
  funext y
  cases y <;>
    simp [firstToLast, lastToFirst, SplitCube.lastProj, crossMap_apply,
      TwoWayCube.sum_corners, firstToLastEntry, lastToFirstEntry, SplitCube.lastProjEntry,
      symm, m.topBack_top, L.ret_sec]

end SplitMatch

end KhovanovStudies.LasagnaBraid

end
