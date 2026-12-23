/-
The matrices of the third moves, entry by entry.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeInverse

/-!
# The matrices of the third moves

The chain maps between matched split cubes are matrices of zips and unzips, creations and
annihilations of digons and slides of thick edges.  Two tables, one for each direction, have their
entries for the four choices of signs.  They are the entries of the matrices that Morrison, Walker
and Wedrich draw for third moves, with their parameter `y = 0`.

* `KhovanovStudies.LasagnaBraid.SplitMatch.thirdEntry`: the table, the crossing passed being the last
  before and the first after.
* `KhovanovStudies.LasagnaBraid.SplitMatch.thirdEntryBack`: the table for the other direction.
* `KhovanovStudies.LasagnaBraid.SplitMatch.lastToFirstMap_eq`, `SplitMatch.firstToLastMap_eq`: the maps
  have these entries.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid.SplitMatch

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  {K : SplitCube R S} {L : SplitCube R S'} (m : SplitMatch K L)

/-- **The matrices of the four third moves**, as drawn by Morrison, Walker and Wedrich, at `y = 0`.
The moving strand is behind the two others if the first value is `true`, and the crossing it passes
is negative if the second is.  A corner names the crossings with a thick edge: `a`, `b`, `c` from
the first on.  The map `up` is a zip and `down` an unzip, `sec` creates a digon and `ret` takes one
off, `top` is the six-valent vertex, and the other parts of `m` and `turn` are identities of webs
up to isotopy.  The first eight entries raise the degree at the crossing passed, the others keep
it and are the same in all four moves.

In the drawings the crossings are numbered from the highest on.  Numbered from the lowest on, the
table is that of the drawings after half a turn, with all strands reversed. -/
def thirdEntry : Bool → Bool → ∀ x y, S x →ₗ[R] S' y
  | false, false, .c, .b => m.c.toLinearMap
  | false, false, .ac, .bc =>
    -(m.ab.toLinearMap ∘ₗ K.up (show IsDrop 1 .ab .a by decide) ∘ₗ K.ret)
  | true, false, .ac, .none =>
    -(m.none.toLinearMap ∘ₗ K.down (show IsDrop 0 .a .none by decide) ∘ₗ K.ret)
  | true, false, .abc, .b =>
    m.c.toLinearMap ∘ₗ K.turn ∘ₗ K.ret ∘ₗ K.down (show IsDrop 1 .abc .ac by decide)
  | false, true, .none, .ac =>
    L.sec ∘ₗ L.up (show IsDrop 0 .a .none by decide) ∘ₗ m.none.toLinearMap
  | false, true, .b, .abc =>
    -(L.up (show IsDrop 1 .abc .ac by decide) ∘ₗ L.sec ∘ₗ L.turnBack ∘ₗ m.b.toLinearMap)
  | true, true, .b, .a => L.turnBack ∘ₗ m.b.toLinearMap
  | true, true, .ab, .ac =>
    -(L.sec ∘ₗ L.turnBack ∘ₗ L.down (show IsDrop 1 .bc .c by decide) ∘ₗ m.ab.toLinearMap)
  | _, _, .none, .none => m.none.toLinearMap
  | _, _, .a, .b => m.c.toLinearMap ∘ₗ K.turn
  | _, _, .b, .c => m.b.toLinearMap
  | _, _, .ab, .bc => m.ab.toLinearMap
  | _, _, .bc, .ab => m.bc.toLinearMap
  | _, _, .bc, .ac => -(L.sec ∘ₗ L.down (show IsDrop 1 .ab .a by decide) ∘ₗ m.bc.toLinearMap)
  | _, _, .ac, .ab =>
    -(m.bc.toLinearMap ∘ₗ K.up (show IsDrop 1 .bc .c by decide) ∘ₗ K.turn ∘ₗ K.ret)
  | _, _, .ac, .ac => L.sec ∘ₗ L.up (show IsDrop 0 .a .none by decide) ∘ₗ m.none.toLinearMap ∘ₗ
      K.down (show IsDrop 0 .a .none by decide) ∘ₗ K.ret
  | _, _, .abc, .abc => m.top
  | _, _, _, _ => 0

/-- **The same matrices, the crossings numbered from the lowest on**: the crossing passed is the
first before the move and the last after it.  Besides the numbers this changes the sign of the
entries that change the number of thick edges by two.  Again the first eight entries raise the
degree at the crossing passed. -/
def thirdEntryBack : Bool → Bool → ∀ x y, S x →ₗ[R] S' y
  | false, false, .a, .b => m.c.toLinearMap ∘ₗ K.turn
  | false, false, .ac, .ab =>
    -(m.bc.toLinearMap ∘ₗ K.up (show IsDrop 1 .bc .c by decide) ∘ₗ K.turn ∘ₗ K.ret)
  | true, false, .ac, .none =>
    m.none.toLinearMap ∘ₗ K.down (show IsDrop 0 .a .none by decide) ∘ₗ K.ret
  | true, false, .abc, .b =>
    -(m.c.toLinearMap ∘ₗ K.turn ∘ₗ K.ret ∘ₗ K.down (show IsDrop 1 .abc .ac by decide))
  | false, true, .none, .ac =>
    -(L.sec ∘ₗ L.up (show IsDrop 0 .a .none by decide) ∘ₗ m.none.toLinearMap)
  | false, true, .b, .abc =>
    L.up (show IsDrop 1 .abc .ac by decide) ∘ₗ L.sec ∘ₗ L.turnBack ∘ₗ m.b.toLinearMap
  | true, true, .b, .c => m.b.toLinearMap
  | true, true, .bc, .ac => -(L.sec ∘ₗ L.down (show IsDrop 1 .ab .a by decide) ∘ₗ m.bc.toLinearMap)
  | _, _, .none, .none => m.none.toLinearMap
  | _, _, .b, .a => L.turnBack ∘ₗ m.b.toLinearMap
  | _, _, .c, .b => m.c.toLinearMap
  | _, _, .ab, .bc => m.ab.toLinearMap
  | _, _, .bc, .ab => m.bc.toLinearMap
  | _, _, .ab, .ac =>
    -(L.sec ∘ₗ L.turnBack ∘ₗ L.down (show IsDrop 1 .bc .c by decide) ∘ₗ m.ab.toLinearMap)
  | _, _, .ac, .bc => -(m.ab.toLinearMap ∘ₗ K.up (show IsDrop 1 .ab .a by decide) ∘ₗ K.ret)
  | _, _, .ac, .ac => L.sec ∘ₗ L.up (show IsDrop 0 .a .none by decide) ∘ₗ m.none.toLinearMap ∘ₗ
      K.down (show IsDrop 0 .a .none by decide) ∘ₗ K.ret
  | _, _, .abc, .abc => m.top
  | _, _, _, _ => 0

/-- A zip and an unzip elsewhere, in either order. -/
theorem down_bc_up (p : S .a) : L.down (show IsDrop 1 .ab .a by decide)
    (m.bc (K.up (show IsDrop 1 .bc .c by decide) (K.turn p))) =
      L.up (show IsDrop 0 .a .none by decide)
        (m.none (K.down (show IsDrop 0 .a .none by decide) p)) := by
  rw [m.bc_up_mid, L.down_up (show IsDrop 0 .ab .b by decide) (show IsDrop 1 .b .none by decide)
    (show IsDrop 1 .ab .a by decide) (show IsDrop 0 .a .none by decide) (by decide), m.c_down,
    K.down_turn]

/-- The same for the way back. -/
theorem turnBack_down_ab_up (p : S .a) : L.turnBack (L.down (show IsDrop 1 .bc .c by decide)
    (m.ab (K.up (show IsDrop 1 .ab .a by decide) p))) =
      L.up (show IsDrop 0 .a .none by decide)
        (m.none (K.down (show IsDrop 0 .a .none by decide) p)) := by
  rw [m.ab_up, L.down_up (show IsDrop 2 .bc .b by decide) (show IsDrop 1 .b .none by decide)
    (show IsDrop 1 .bc .c by decide) (show IsDrop 2 .c .none by decide) (by decide), m.c_down,
    K.down_turn, L.turnBack_up]

set_option maxHeartbeats 2000000 in
-- all corners of both cubes are checked
/-- **The chain map of a third move has the entries of the table.** -/
theorem lastToFirstMap_eq (u s : Bool) : m.lastToFirstMap u s = crossMap (m.thirdEntry u s) := by
  refine LinearMap.ext fun v => funext fun y => ?_
  cases s
  · cases u <;> cases y <;>
      simp [lastToFirstMap, lastToFirstDefect, SplitCube.lastHomotopy, lastToFirst,
        crossMap_apply, TwoWayCube.sum_corners, lastToFirstEntry, thirdEntry,
        SplitCube.lastHomotopyEntry, K.edge_two_down, L.edge_zero_down, K.ret_sec, K.down_sec,
        K.down_up_sec, K.down_turn, m.top_up_sec, m.down_bc_up]
    all_goals abel
  · cases u <;> cases y <;>
      simp [lastToFirstMap, lastToFirstDefect, SplitCube.firstHomotopy, lastToFirst,
        crossMap_apply, TwoWayCube.sum_corners, lastToFirstEntry, thirdEntry,
        SplitCube.firstHomotopyEntry, K.edge_two_up, L.edge_zero_up, L.ret_sec, m.top_up_eq,
        L.detour, m.down_bc_up]
    all_goals abel

set_option maxHeartbeats 2000000 in
-- all corners of both cubes are checked
/-- **So has the one in the other direction.** -/
theorem firstToLastMap_eq (u s : Bool) :
    m.firstToLastMap u s = crossMap (m.thirdEntryBack u s) := by
  refine LinearMap.ext fun v => funext fun y => ?_
  cases s
  · cases u <;> cases y <;>
      simp [firstToLastMap, firstToLastDefect, SplitCube.firstHomotopy, firstToLast,
        crossMap_apply, TwoWayCube.sum_corners, firstToLastEntry, thirdEntryBack,
        SplitCube.firstHomotopyEntry, K.edge_zero_down, L.edge_two_down, K.ret_sec,
        K.down_up_sec_last, m.top_up_sec, m.turnBack_down_ab_up]
    all_goals abel
  · cases u <;> cases y <;>
      simp [firstToLastMap, firstToLastDefect, SplitCube.lastHomotopy, firstToLast,
        crossMap_apply, TwoWayCube.sum_corners, firstToLastEntry, thirdEntryBack,
        SplitCube.lastHomotopyEntry, K.edge_zero_up, L.edge_two_up, L.ret_sec, L.ret_up,
        m.top_up_eq_last, L.turnBack_up, L.detour, m.turnBack_down_ab_up]
    all_goals abel

end KhovanovStudies.LasagnaBraid.SplitMatch

end
