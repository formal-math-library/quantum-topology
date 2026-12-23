import Canon.Lemmas.Jacobi.VogelLadder
import Canon.Lemmas.Jacobi.InsertAtConnected
import Canon.Lemmas.Jacobi.Vogel

/-!
# The ladders of Vogel are elements of `Λ`

The class `x_k` of the ladder with `k` rungs changes sign under every transposition of its three
legs, so that it is an element of Vogel's algebra `Λ` (Chmutov, Duzhin and Mostovoy, Exercise
7.7 (a)).

For the transposition of the first two legs this is the reflection of the ladder. For the
transposition of the last two legs, take the ladder with `k + 1` rungs, detach its cycle from
the top vertex at the first upper vertex, which now carries the leg `2`, and close the two free
half-edges of the top vertex to a loop. The Kirchhoff law, summed over the three legs, says that
the three graphs in which the top vertex is moved onto one of the legs have classes with sum
zero. On the leg `2` this is the ladder. On the leg `0` it is a graph with a symmetry that
exchanges the legs `1` and `2` and reverses the cyclic order at one vertex. On the leg `1` it is
the ladder whose two rails end at a common vertex, the tripod with `k + 1` triangles inserted one
after the other, which is the power `t ^ (k + 1)` of the triangle in `Λ`.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

/-! ### The ladder with a loop at its top vertex -/

/-- The pairing of the ladder with `k + 1` rungs whose top vertex is detached from the first
upper vertex: the first upper vertex carries the leg `2`, the slot `0` of the top vertex is
joined to the last upper vertex and its slots `1` and `2` are joined to each other. -/
def ladderLoopFun (k : ℕ) :
    HalfEdge (LadderVertex (k + 1)) (Fin 3) → HalfEdge (LadderVertex (k + 1)) (Fin 3)
  | Sum.inl (.apex, 0) => Sum.inl (.upper ⟨k, Nat.lt_succ_self k⟩, 1)
  | Sum.inl (.apex, 1) => Sum.inl (.apex, 2)
  | Sum.inl (.apex, 2) => Sum.inl (.apex, 1)
  | Sum.inl (.upper i, 0) => Sum.inl (.lower i, 0)
  | Sum.inl (.upper i, 1) =>
    if h : (i : ℕ) + 1 < k + 1 then Sum.inl (.upper ⟨i + 1, h⟩, 2) else Sum.inl (.apex, 0)
  | Sum.inl (.upper i, 2) =>
    if 0 < (i : ℕ) then Sum.inl (.upper ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 1)
    else Sum.inr 2
  | Sum.inl (.lower i, 0) => Sum.inl (.upper i, 0)
  | Sum.inl (.lower i, 1) =>
    if 0 < (i : ℕ) then Sum.inl (.lower ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 2)
    else Sum.inr 0
  | Sum.inl (.lower i, 2) =>
    if h : (i : ℕ) + 1 < k + 1 then Sum.inl (.lower ⟨i + 1, h⟩, 1) else Sum.inr 1
  | Sum.inr 0 => Sum.inl (.lower ⟨0, Nat.succ_pos k⟩, 1)
  | Sum.inr 1 => Sum.inl (.lower ⟨k, Nat.lt_succ_self k⟩, 2)
  | Sum.inr 2 => Sum.inl (.upper ⟨0, Nat.succ_pos k⟩, 2)

/-- The pairing of the ladder with a loop at its top vertex is an involution. -/
theorem ladderLoopFun_involutive (k : ℕ) : Function.Involutive (ladderLoopFun k) := by
  rintro (⟨_ | i | i, s⟩ | l)
  · fin_cases s <;> grind [ladderLoopFun]
  · fin_cases s <;> grind [ladderLoopFun]
  · fin_cases s <;> grind [ladderLoopFun]
  · fin_cases l <;> grind [ladderLoopFun]

/-- The pairing of the ladder with a loop at its top vertex has no fixed point. -/
theorem ladderLoopFun_ne (k : ℕ) (x : HalfEdge (LadderVertex (k + 1)) (Fin 3)) :
    ladderLoopFun k x ≠ x := by
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> grind [ladderLoopFun]
  · fin_cases s <;> grind [ladderLoopFun]
  · fin_cases s <;> grind [ladderLoopFun]
  · fin_cases l <;> grind [ladderLoopFun]

/-- The ladder with `k + 1` rungs with its top vertex detached from the first upper vertex and
closed to a loop: the upper vertices form a path from the leg `2` to the slot `0` of the top
vertex, the lower vertices a path from the leg `0` to the leg `1`, and the slots `1` and `2` of
the top vertex are joined to each other. -/
def ladderLoop (k : ℕ) : Diagram (LadderVertex (k + 1)) (Fin 3) where
  pair := (ladderLoopFun_involutive k).toPerm
  pair_pair := ladderLoopFun_involutive k
  pair_ne := ladderLoopFun_ne k

/-- The pairing of the ladder with a loop, applied to a half-edge. -/
theorem ladderLoop_pair (k : ℕ) (x : HalfEdge (LadderVertex (k + 1)) (Fin 3)) :
    (ladderLoop k).pair x = ladderLoopFun k x := rfl

/-- The pairing of the ladder, applied to a half-edge. -/
theorem vogelLadder_pair (k : ℕ) (x : HalfEdge (LadderVertex k) (Fin 3)) :
    (vogelLadder k).pair x = vogelLadderFun k x := rfl

/-- Moving the top vertex of the ladder with a loop onto the leg `2` gives the ladder, with the
half-edges of its top vertex permuted cyclically. -/
theorem ladderLoop_conj_swap_two (k : ℕ) :
    (ladderLoop k).conj (swap (Sum.inr 2) (Sum.inl (.apex, 2))) =
      ((vogelLadder (k + 1)).conj (swap (Sum.inl (.apex, 1)) (Sum.inl (.apex, 2)))).conj
        (swap (Sum.inl (.apex, 0)) (Sum.inl (.apex, 1))) := by
  refine Diagram.ext fun x => ?_
  simp only [map_pair, symm_swap, ladderLoop_pair, vogelLadder_pair]
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, vogelLadderFun]
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, vogelLadderFun] <;> grind
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, vogelLadderFun] <;> grind
  · fin_cases l <;> simp [swap_apply_def, ladderLoopFun, vogelLadderFun]

/-! ### The twisted closure of the ladder -/

/-- The pairing of the twisted closure of the ladder with `k + 1` rungs: the upper vertices form
a path from the leg `2` to the slot `0` of the top vertex, the lower vertices a path from the
slot `2` of the top vertex to the leg `1`, and the slot `1` of the top vertex carries the leg
`0`. -/
def ladderTwistFun (k : ℕ) :
    HalfEdge (LadderVertex (k + 1)) (Fin 3) → HalfEdge (LadderVertex (k + 1)) (Fin 3)
  | Sum.inl (.apex, 0) => Sum.inl (.upper ⟨k, Nat.lt_succ_self k⟩, 1)
  | Sum.inl (.apex, 1) => Sum.inr 0
  | Sum.inl (.apex, 2) => Sum.inl (.lower ⟨0, Nat.succ_pos k⟩, 1)
  | Sum.inl (.upper i, 0) => Sum.inl (.lower i, 0)
  | Sum.inl (.upper i, 1) =>
    if h : (i : ℕ) + 1 < k + 1 then Sum.inl (.upper ⟨i + 1, h⟩, 2) else Sum.inl (.apex, 0)
  | Sum.inl (.upper i, 2) =>
    if 0 < (i : ℕ) then Sum.inl (.upper ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 1)
    else Sum.inr 2
  | Sum.inl (.lower i, 0) => Sum.inl (.upper i, 0)
  | Sum.inl (.lower i, 1) =>
    if 0 < (i : ℕ) then Sum.inl (.lower ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 2)
    else Sum.inl (.apex, 2)
  | Sum.inl (.lower i, 2) =>
    if h : (i : ℕ) + 1 < k + 1 then Sum.inl (.lower ⟨i + 1, h⟩, 1) else Sum.inr 1
  | Sum.inr 0 => Sum.inl (.apex, 1)
  | Sum.inr 1 => Sum.inl (.lower ⟨k, Nat.lt_succ_self k⟩, 2)
  | Sum.inr 2 => Sum.inl (.upper ⟨0, Nat.succ_pos k⟩, 2)

/-- The pairing of the twisted closure of the ladder is an involution. -/
theorem ladderTwistFun_involutive (k : ℕ) : Function.Involutive (ladderTwistFun k) := by
  rintro (⟨_ | i | i, s⟩ | l)
  · fin_cases s <;> grind [ladderTwistFun]
  · fin_cases s <;> grind [ladderTwistFun]
  · fin_cases s <;> grind [ladderTwistFun]
  · fin_cases l <;> grind [ladderTwistFun]

/-- The pairing of the twisted closure of the ladder has no fixed point. -/
theorem ladderTwistFun_ne (k : ℕ) (x : HalfEdge (LadderVertex (k + 1)) (Fin 3)) :
    ladderTwistFun k x ≠ x := by
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> grind [ladderTwistFun]
  · fin_cases s <;> grind [ladderTwistFun]
  · fin_cases s <;> grind [ladderTwistFun]
  · fin_cases l <;> grind [ladderTwistFun]

/-- The twisted closure of the ladder with `k + 1` rungs: one path runs from the leg `2` along
the upper vertices, through the top vertex and along the lower vertices to the leg `1`; the top
vertex carries the leg `0`, and the rung `i` joins the upper vertex `i` to the lower vertex
`i`. -/
def ladderTwist (k : ℕ) : Diagram (LadderVertex (k + 1)) (Fin 3) where
  pair := (ladderTwistFun_involutive k).toPerm
  pair_pair := ladderTwistFun_involutive k
  pair_ne := ladderTwistFun_ne k

/-- The pairing of the twisted closure, applied to a half-edge. -/
theorem ladderTwist_pair (k : ℕ) (x : HalfEdge (LadderVertex (k + 1)) (Fin 3)) :
    (ladderTwist k).pair x = ladderTwistFun k x := rfl

/-- Moving the top vertex of the ladder with a loop onto the leg `0` gives the twisted
closure. -/
theorem ladderLoop_conj_swap_zero (k : ℕ) :
    (ladderLoop k).conj (swap (Sum.inr 0) (Sum.inl (.apex, 2))) = ladderTwist k := by
  refine Diagram.ext fun x => ?_
  simp only [map_pair, symm_swap, ladderLoop_pair, ladderTwist_pair]
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, ladderTwistFun]
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, ladderTwistFun] <;> grind
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, ladderTwistFun] <;> grind
  · fin_cases l <;> simp [swap_apply_def, ladderLoopFun, ladderTwistFun]

/-! ### The closed ladder -/

/-- The pairing of the closed ladder with `k` rungs: the upper vertices form a path from the leg
`2` to the slot `0` of the top vertex, the lower vertices a path from the leg `0` to the slot `2`
of the top vertex, and the slot `1` of the top vertex carries the leg `1`. Without rungs the top
vertex carries the legs `2`, `1`, `0` on its slots `0`, `1`, `2`. -/
def ladderCloseFun (k : ℕ) :
    HalfEdge (LadderVertex k) (Fin 3) → HalfEdge (LadderVertex k) (Fin 3)
  | Sum.inl (.apex, 0) =>
    if h : 0 < k then Sum.inl (.upper ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩, 1) else Sum.inr 2
  | Sum.inl (.apex, 1) => Sum.inr 1
  | Sum.inl (.apex, 2) =>
    if h : 0 < k then Sum.inl (.lower ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩, 2) else Sum.inr 0
  | Sum.inl (.upper i, 0) => Sum.inl (.lower i, 0)
  | Sum.inl (.upper i, 1) =>
    if h : (i : ℕ) + 1 < k then Sum.inl (.upper ⟨i + 1, h⟩, 2) else Sum.inl (.apex, 0)
  | Sum.inl (.upper i, 2) =>
    if 0 < (i : ℕ) then Sum.inl (.upper ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 1)
    else Sum.inr 2
  | Sum.inl (.lower i, 0) => Sum.inl (.upper i, 0)
  | Sum.inl (.lower i, 1) =>
    if 0 < (i : ℕ) then Sum.inl (.lower ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 2)
    else Sum.inr 0
  | Sum.inl (.lower i, 2) =>
    if h : (i : ℕ) + 1 < k then Sum.inl (.lower ⟨i + 1, h⟩, 1) else Sum.inl (.apex, 2)
  | Sum.inr 0 => if h : 0 < k then Sum.inl (.lower ⟨0, h⟩, 1) else Sum.inl (.apex, 2)
  | Sum.inr 1 => Sum.inl (.apex, 1)
  | Sum.inr 2 => if h : 0 < k then Sum.inl (.upper ⟨0, h⟩, 2) else Sum.inl (.apex, 0)

/-- The pairing of the closed ladder is an involution. -/
theorem ladderCloseFun_involutive (k : ℕ) : Function.Involutive (ladderCloseFun k) := by
  rintro (⟨_ | i | i, s⟩ | l)
  · fin_cases s <;> grind [ladderCloseFun]
  · fin_cases s <;> grind [ladderCloseFun]
  · fin_cases s <;> grind [ladderCloseFun]
  · fin_cases l <;> grind [ladderCloseFun]

/-- The pairing of the closed ladder has no fixed point. -/
theorem ladderCloseFun_ne (k : ℕ) (x : HalfEdge (LadderVertex k) (Fin 3)) :
    ladderCloseFun k x ≠ x := by
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> grind [ladderCloseFun]
  · fin_cases s <;> grind [ladderCloseFun]
  · fin_cases s <;> grind [ladderCloseFun]
  · fin_cases l <;> grind [ladderCloseFun]

/-- The closed ladder with `k` rungs: the upper vertices form a path from the leg `2` and the
lower vertices a path from the leg `0`, the rung `i` joins the upper vertex `i` to the lower
vertex `i`, and the two paths end at the top vertex, which carries the leg `1`. Without rungs it
is a tripod. -/
def ladderClose (k : ℕ) : Diagram (LadderVertex k) (Fin 3) where
  pair := (ladderCloseFun_involutive k).toPerm
  pair_pair := ladderCloseFun_involutive k
  pair_ne := ladderCloseFun_ne k

/-- The pairing of the closed ladder, applied to a half-edge. -/
theorem ladderClose_pair (k : ℕ) (x : HalfEdge (LadderVertex k) (Fin 3)) :
    (ladderClose k).pair x = ladderCloseFun k x := rfl

/-- Moving the top vertex of the ladder with a loop onto the leg `1` gives the closed ladder. -/
theorem ladderLoop_conj_swap_one (k : ℕ) :
    (ladderLoop k).conj (swap (Sum.inr 1) (Sum.inl (.apex, 2))) = ladderClose (k + 1) := by
  refine Diagram.ext fun x => ?_
  simp only [map_pair, symm_swap, ladderLoop_pair, ladderClose_pair]
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, ladderCloseFun]
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, ladderCloseFun] <;> grind
  · fin_cases s <;> simp [swap_apply_def, ladderLoopFun, ladderCloseFun] <;> grind
  · fin_cases l <;> simp [swap_apply_def, ladderLoopFun, ladderCloseFun]

/-! ### The Kirchhoff relation -/

/-- The Kirchhoff relation between the ladder, its twisted closure and the closed ladder: the
three graphs obtained by moving the top vertex of the ladder with a loop onto the legs `2`, `0`
and `1` have classes with sum zero. -/
theorem cls_vogelLadder_add_twist_add_close (k : ℕ) :
    (vogelLadder (k + 1)).cls ℚ + (ladderTwist k).cls ℚ + (ladderClose (k + 1)).cls ℚ =
      0 := by
  have h := kirchhoff_legs (R := ℚ) (ladderLoop k) (n := LadderVertex.apex) rfl
  rw [Fin.sum_univ_three, ladderLoop_conj_swap_zero, ladderLoop_conj_swap_one,
    ladderLoop_conj_swap_two, cls_swap_slots _ _ (by decide), cls_swap_slots _ _ (by decide),
    neg_neg] at h
  rw [← h]
  abel

/-! ### The symmetry of the twisted closure -/

/-- The path of the twisted closure read backwards, on the vertices: the top vertex stays, and
the upper vertex `i` and the lower vertex `k - 1 - i` are exchanged. -/
def ladderTurn (k : ℕ) : LadderVertex k ≃ LadderVertex k where
  toFun
    | .apex => .apex
    | .upper i => .lower i.rev
    | .lower i => .upper i.rev
  invFun
    | .apex => .apex
    | .upper i => .lower i.rev
    | .lower i => .upper i.rev
  left_inv := by rintro (_ | i | i) <;> simp
  right_inv := by rintro (_ | i | i) <;> simp

/-- The path of the twisted closure read backwards, on the half-edges: the vertices are turned,
the slots `0` and `2` of the top vertex are exchanged, and so are the legs `1` and `2`. -/
def ladderTurnFun (k : ℕ) :
    HalfEdge (LadderVertex k) (Fin 3) → HalfEdge (LadderVertex k) (Fin 3)
  | Sum.inl (.apex, 0) => Sum.inl (.apex, 2)
  | Sum.inl (.apex, 1) => Sum.inl (.apex, 1)
  | Sum.inl (.apex, 2) => Sum.inl (.apex, 0)
  | Sum.inl (.upper i, s) => Sum.inl (.lower i.rev, s)
  | Sum.inl (.lower i, s) => Sum.inl (.upper i.rev, s)
  | Sum.inr 0 => Sum.inr 0
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inr 1

/-- Reading the path backwards carries the pairing of the twisted closure to itself. -/
theorem ladderTwistFun_turn (k : ℕ) (x : HalfEdge (LadderVertex (k + 1)) (Fin 3)) :
    ladderTwistFun k (ladderTurnFun (k + 1) x) = ladderTurnFun (k + 1) (ladderTwistFun k x) := by
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> simp [ladderTwistFun, ladderTurnFun, Fin.rev]
  · fin_cases s <;> simp [ladderTwistFun, ladderTurnFun, Fin.rev] <;> grind
  · fin_cases s <;> simp [ladderTwistFun, ladderTurnFun, Fin.rev] <;> grind
  · fin_cases l <;> simp [ladderTwistFun, ladderTurnFun, Fin.rev]

/-- The twisted closure with its last two legs exchanged is, after the turn of its vertices, the
twisted closure with the slots `0` and `2` of its top vertex exchanged. -/
theorem ladderTwist_relabelLegs_swap (k : ℕ) :
    ((ladderTwist k).relabelLegs (swap 1 2)).relabel (ladderTurn (k + 1)) =
      (ladderTwist k).conj (swap (Sum.inl (.apex, 0)) (Sum.inl (.apex, 2))) := by
  have ha : ∀ y : HalfEdge (LadderVertex (k + 1)) (Fin 3),
      (legEquiv (LadderVertex (k + 1)) (swap (1 : Fin 3) 2)).symm
        ((vertexEquiv (Fin 3) (ladderTurn (k + 1))).symm
          (swap (Sum.inl (.apex, 0)) (Sum.inl (.apex, 2)) y)) = ladderTurnFun (k + 1) y := by
    rintro (⟨v, s⟩ | l)
    · rcases v with _ | i | i <;> fin_cases s <;>
        simp [swap_apply_def, ladderTurnFun, ladderTurn, legEquiv]
    · fin_cases l <;> simp [swap_apply_def, ladderTurnFun, ladderTurn, legEquiv]
  have hb : ∀ z : HalfEdge (LadderVertex (k + 1)) (Fin 3),
      vertexEquiv (Fin 3) (ladderTurn (k + 1))
        (legEquiv (LadderVertex (k + 1)) (swap (1 : Fin 3) 2) (ladderTurnFun (k + 1) z)) =
          swap (Sum.inl (.apex, 0)) (Sum.inl (.apex, 2)) z := by
    intro z
    rw [← ha z, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Diagram.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (swap (Sum.inl (LadderVertex.apex (k := k + 1), (0 : Fin 3)))
    (Sum.inl (.apex, 2)) : Perm (HalfEdge (LadderVertex (k + 1)) (Fin 3))).surjective x
  rw [relabel, relabelLegs, map_pair, map_pair, map_pair, Equiv.symm_apply_apply, ha]
  change vertexEquiv _ _ (legEquiv _ _ (ladderTwistFun k (ladderTurnFun (k + 1) y))) =
    swap _ _ (ladderTwistFun k y)
  rw [ladderTwistFun_turn, hb]

/-- Exchanging the last two legs changes the sign of the class of the twisted closure: reading
its path backwards reverses the cyclic order at the top vertex only. -/
theorem relabelLegs_swap_cls_ladderTwist (k : ℕ) :
    Space.relabelLegs ℚ (swap 1 2) ((ladderTwist k).cls ℚ) = -(ladderTwist k).cls ℚ := by
  rw [← cls_relabelLegs, ← cls_relabel _ (ladderTurn (k + 1)), ladderTwist_relabelLegs_swap,
    cls_swap_slots _ _ (by decide)]

/-! ### The closed ladder with one more rung -/

/-- The vertices of the closed ladder with a triangle inserted at its top vertex, as the
vertices of the closed ladder with one more rung: the corners `0`, `1`, `2` of the triangle are
the last upper vertex, the top vertex and the last lower vertex. -/
def ladderCloseEquiv (k : ℕ) :
    Fin 3 ⊕ {u : LadderVertex k // u ≠ .apex} ≃ LadderVertex (k + 1) where
  toFun
    | Sum.inl w => ![.upper (Fin.last k), .apex, .lower (Fin.last k)] w
    | Sum.inr ⟨.upper i, _⟩ => .upper i.castSucc
    | Sum.inr ⟨.lower i, _⟩ => .lower i.castSucc
    | Sum.inr ⟨.apex, h⟩ => absurd rfl h
  invFun
    | .apex => Sum.inl 1
    | .upper i => if h : (i : ℕ) < k then Sum.inr ⟨.upper ⟨i, h⟩, by simp⟩ else Sum.inl 0
    | .lower i => if h : (i : ℕ) < k then Sum.inr ⟨.lower ⟨i, h⟩, by simp⟩ else Sum.inl 2
  left_inv := by
    rintro (w | ⟨_ | i | i, h⟩)
    · fin_cases w <;> simp
    · exact absurd rfl h
    · simp
    · simp
  right_inv := by
    rintro (_ | i | i)
    · simp
    · by_cases h : (i : ℕ) < k
      · simp [h]
      · have : i = Fin.last k := Fin.ext (by simp; omega)
        simp [this]
    · by_cases h : (i : ℕ) < k
      · simp [h]
      · have : i = Fin.last k := Fin.ext (by simp; omega)
        simp [this]

/-- The half-edges of the closed ladder with a triangle inserted at its top vertex, as the
half-edges of the closed ladder with one more rung: the half-edges of the rungs and of the legs
keep their places, the legs `0`, `1`, `2` of the triangle are the slots `2`, `1`, `1` of its
corners in the new ladder, and the edges of the triangle are the two last edges of the rails
and the last rung. -/
def ladderCloseHalf (k : ℕ) :
    HalfEdge (Fin 3 ⊕ {u : LadderVertex k // u ≠ .apex}) (Fin 3) →
      HalfEdge (LadderVertex (k + 1)) (Fin 3)
  | Sum.inl (Sum.inl 0, 0) => Sum.inl (.upper (Fin.last k), 2)
  | Sum.inl (Sum.inl 0, 1) => Sum.inl (.upper (Fin.last k), 1)
  | Sum.inl (Sum.inl 0, 2) => Sum.inl (.upper (Fin.last k), 0)
  | Sum.inl (Sum.inl 1, 0) => Sum.inl (.apex, 1)
  | Sum.inl (Sum.inl 1, 1) => Sum.inl (.apex, 2)
  | Sum.inl (Sum.inl 1, 2) => Sum.inl (.apex, 0)
  | Sum.inl (Sum.inl 2, 0) => Sum.inl (.lower (Fin.last k), 1)
  | Sum.inl (Sum.inl 2, 1) => Sum.inl (.lower (Fin.last k), 0)
  | Sum.inl (Sum.inl 2, 2) => Sum.inl (.lower (Fin.last k), 2)
  | Sum.inl (Sum.inr ⟨.upper i, _⟩, s) => Sum.inl (.upper i.castSucc, s)
  | Sum.inl (Sum.inr ⟨.lower i, _⟩, s) => Sum.inl (.lower i.castSucc, s)
  | Sum.inl (Sum.inr ⟨.apex, h⟩, _) => absurd rfl h
  | Sum.inr l => Sum.inr l

/-- The pairing of the triangle, applied to a half-edge. -/
theorem triangle_pair_apply (x : HalfEdge (Fin 3) (Fin 3)) : triangle.pair x = triangleFun x := rfl

/-- The pairing of the closed ladder with a triangle inserted at its top vertex is carried to
the pairing of the closed ladder with one more rung. -/
theorem ladderCloseFun_insert (k : ℕ)
    (z : HalfEdge (Fin 3 ⊕ {u : LadderVertex k // u ≠ .apex}) (Fin 3)) :
    ladderCloseHalf k (replaceVertexFun (ladderClose k) .apex triangle z) =
      ladderCloseFun (k + 1) (ladderCloseHalf k z) := by
  have e1 : (0 : Fin 3) - 1 = 2 := rfl
  have e3 : (2 : Fin 3) - 1 = 1 := rfl
  have e4 : (2 : Fin 3) + 1 = 0 := rfl
  have e5 : (1 : Fin 3) + 1 = 2 := rfl
  have e6 : (0 : Fin 3) + 1 = 1 := rfl
  rcases z with ⟨w | ⟨_ | i | i, hu⟩, s⟩ | l
  · by_cases hk : 0 < k <;> fin_cases w <;> fin_cases s <;>
      simp [replaceVertexFun, replaceVertexEnd, triangle_pair_apply, triangleFun, ladderClose_pair,
        ladderCloseFun, ladderCloseHalf, hk, Fin.last, e1, e3, e4, e5, e6]
  · exact absurd rfl hu
  · by_cases h1 : (i : ℕ) + 1 < k <;> by_cases h2 : 0 < (i : ℕ) <;> fin_cases s <;>
      simp [replaceVertexFun, replaceVertexEnd, triangle_pair_apply, triangleFun, ladderClose_pair,
        ladderCloseFun, ladderCloseHalf, h1, h2, Fin.last] <;>
      omega
  · by_cases h1 : (i : ℕ) + 1 < k <;> by_cases h2 : 0 < (i : ℕ) <;> fin_cases s <;>
      simp [replaceVertexFun, replaceVertexEnd, triangle_pair_apply, triangleFun, ladderClose_pair,
        ladderCloseFun, ladderCloseHalf, h1, h2, Fin.last] <;>
      omega
  · by_cases hk : 0 < k <;> fin_cases l <;>
      simp [replaceVertexFun, replaceVertexEnd, triangle_pair_apply, triangleFun, ladderClose_pair,
        ladderCloseFun, ladderCloseHalf, hk, Fin.last] <;>
      omega

/-- The permutations of the slots that carry the closed ladder with a triangle inserted at its
top vertex to the closed ladder with one more rung: a cyclic permutation at the top vertex and a
transposition at each of the two last vertices of the rails. -/
def ladderCloseSlots (k : ℕ) : LadderVertex (k + 1) → Perm (Fin 3)
  | .apex => swap 0 1 * swap 1 2
  | .upper i => if (i : ℕ) = k then swap 0 2 else 1
  | .lower i => if (i : ℕ) = k then swap 0 1 else 1

/-- The map of the half-edges is the renaming of the vertices followed by the permutations of
the slots. -/
theorem ladderCloseHalf_eq (k : ℕ)
    (z : HalfEdge (Fin 3 ⊕ {u : LadderVertex k // u ≠ .apex}) (Fin 3)) :
    ladderCloseHalf k z =
      slotsPerm (Fin 3) (ladderCloseSlots k) (vertexEquiv (Fin 3) (ladderCloseEquiv k) z) := by
  rcases z with ⟨w | ⟨_ | i | i, hu⟩, s⟩ | l
  · fin_cases w <;> fin_cases s <;>
      simp [ladderCloseHalf, ladderCloseSlots, ladderCloseEquiv, swap_apply_def]
  · exact absurd rfl hu
  · simp [ladderCloseHalf, ladderCloseSlots, ladderCloseEquiv, i.2.ne]
  · simp [ladderCloseHalf, ladderCloseSlots, ladderCloseEquiv, i.2.ne]
  · rfl

/-- The signs of the permutations of the slots have product `1`. -/
theorem prod_sign_ladderCloseSlots (k : ℕ) :
    ∏ v, Perm.sign (ladderCloseSlots k v) = 1 := by
  have hu : ∏ i : Fin (k + 1), Perm.sign (ladderCloseSlots k (.upper i)) = -1 := by
    have h : ∀ i : Fin k, Perm.sign (ladderCloseSlots k (.upper i.castSucc)) = 1 := fun i => by
      simp [ladderCloseSlots, i.2.ne]
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one fun i _ => h i, one_mul]
    simp [ladderCloseSlots]
  have hl : ∏ i : Fin (k + 1), Perm.sign (ladderCloseSlots k (.lower i)) = -1 := by
    have h : ∀ i : Fin k, Perm.sign (ladderCloseSlots k (.lower i.castSucc)) = 1 := fun i => by
      simp [ladderCloseSlots, i.2.ne]
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one fun i _ => h i, one_mul]
    simp [ladderCloseSlots]
  have ha : Perm.sign (ladderCloseSlots k .apex) = 1 := by
    simp [ladderCloseSlots]
  rw [Fintype.prod_option, Fintype.prod_sum_type]
  change Perm.sign (ladderCloseSlots k .apex) *
    ((∏ i : Fin (k + 1), Perm.sign (ladderCloseSlots k (.upper i))) *
      ∏ i : Fin (k + 1), Perm.sign (ladderCloseSlots k (.lower i))) = 1
  rw [ha, hu, hl]
  rfl

/-- The closed ladder with one more rung is the closed ladder with a triangle inserted at its
top vertex, with its vertices renamed and the slots permuted at three of them. -/
theorem ladderClose_succ (k : ℕ) :
    (((ladderClose k).replaceVertex .apex triangle triangle_legsOnVertices).relabel
      (ladderCloseEquiv k)).conj (slotsPerm (Fin 3) (ladderCloseSlots k)) =
        ladderClose (k + 1) := by
  refine Diagram.ext fun x => ?_
  obtain ⟨z, rfl⟩ : ∃ z, x = slotsPerm (Fin 3) (ladderCloseSlots k)
      (vertexEquiv (Fin 3) (ladderCloseEquiv k) z) :=
    ⟨(vertexEquiv (Fin 3) (ladderCloseEquiv k)).symm
      ((slotsPerm (Fin 3) (ladderCloseSlots k)).symm x),
      by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  rw [conj, map_pair, Equiv.symm_apply_apply, relabel, map_pair, Equiv.symm_apply_apply,
    replaceVertex_pair, ← ladderCloseHalf_eq, ← ladderCloseHalf_eq, ladderCloseFun_insert,
    ladderClose_pair]

/-- The class of the closed ladder with one more rung is the class of the closed ladder with a
triangle inserted at its top vertex. -/
theorem cls_ladderClose_succ (k : ℕ) :
    (ladderClose (k + 1)).cls ℚ =
      ((ladderClose k).replaceVertex .apex triangle triangle_legsOnVertices).cls ℚ := by
  rw [← ladderClose_succ, cls_conj_slotsPerm_of_sign (prod_sign_ladderCloseSlots k), cls_relabel]


/-! ### The closed ladders are powers of the triangle -/

section conj

variable {V L : Type*}

/-- A permutation of the half-edges that keeps every half-edge at its vertex splits no
component. -/
theorem Linked.conj_of_vertexOf {D : Diagram V L} {g : Perm (HalfEdge V L)}
    (hg : ∀ x, vertexOf (g x) = vertexOf x) {p q : V ⊕ L} (h : D.Linked p q) :
    (D.conj g).Linked p q := by
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq p
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq q
  rw [← hg x, ← hg y]
  refine Linked.map g (fun z => map_pair_apply _ _ _) (fun z z' hz => ?_) h x y rfl rfl
  rw [hg, hg, hz]
  exact Linked.refl _ _

/-- Permuting the slots of the vertices of a connected diagram gives a connected diagram. -/
theorem Connected.conj_slotsPerm {D : Diagram V L} (h : D.Connected) (σ : V → Perm (Fin 3)) :
    (D.conj (slotsPerm L σ)).Connected :=
  ⟨h.1, fun a b => (h.2 a b).conj_of_vertexOf (by rintro (⟨v, i⟩ | l) <;> rfl)⟩

end conj

/-- The one vertex of the closed ladder without rungs, numbered. -/
def ladderZeroEquiv : LadderVertex 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := .apex
  left_inv := by decide
  right_inv := by decide

/-- The closed ladder without rungs is the tripod with its legs `0` and `2` exchanged. -/
theorem ladderClose_zero :
    (ladderClose 0).relabel ladderZeroEquiv = tripod.relabelLegs (swap 0 2) := by
  have key : ∀ x : HalfEdge (Fin 1) (Fin 3),
      ((ladderClose 0).relabel ladderZeroEquiv).pair x =
        (tripod.relabelLegs (swap 0 2)).pair x := by
    decide
  exact Diagram.ext key

/-- The closed ladders are connected. -/
theorem ladderClose_connected (k : ℕ) : (ladderClose k).Connected := by
  induction k with
  | zero =>
    rw [← connected_relabel_iff ladderZeroEquiv, ladderClose_zero]
    exact tripod_connected.relabelLegs _
  | succ k ih =>
    rw [← ladderClose_succ]
    exact ((ih.replaceVertex .apex triangle_connected).relabel _).conj_slotsPerm _

/-- The class of the closed ladder with `k` rungs is an element of `Λ`: up to sign it is the
`k`-th power of the triangle. -/
theorem cls_ladderClose_mem_lambda (k : ℕ) : (ladderClose k).cls ℚ ∈ Lambda := by
  induction k with
  | zero =>
    rw [← cls_relabel _ ladderZeroEquiv, ladderClose_zero, cls_relabelLegs,
      tripod_cls_mem_lambda.2, Perm.sign_swap (by decide), Units.neg_smul, one_smul]
    exact Lambda.neg_mem tripod_cls_mem_lambda
  | succ k ih =>
    have h : Lambda.val (⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ : Lambda) =
        triangle.cls ℚ := rfl
    have h' : Lambda.val (⟨(ladderClose k).cls ℚ, ih⟩ : Lambda) = (ladderClose k).cls ℚ :=
      rfl
    have e : Lambda.val ((⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ : Lambda) *
        ⟨(ladderClose k).cls ℚ, ih⟩) = (ladderClose (k + 1)).cls ℚ := by
      rw [Lambda.val_mul, h', Lambda.act_cls _ (ladderClose k) (ladderClose_connected k) .apex, h,
        insertAt_cls, insertCls_of_legsOnVertices _ _ triangle_legsOnVertices,
        ← cls_ladderClose_succ]
    rw [← e]
    exact ((⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ : Lambda) *
      ⟨(ladderClose k).cls ℚ, ih⟩).2

/-! ### The ladders are elements of `Λ` -/

/-- Exchanging the last two legs changes the sign of the class of every ladder: by the Kirchhoff
relation the class is minus the sum of the classes of the twisted closure and of the closed
ladder, and both change sign. -/
theorem relabelLegs_swap_one_two_cls_vogelLadder (k : ℕ) :
    Space.relabelLegs ℚ (swap 1 2) ((vogelLadder k).cls ℚ) = -(vogelLadder k).cls ℚ := by
  cases k with
  | zero => rw [cls_vogelLadder_zero, map_zero, neg_zero]
  | succ k =>
    have h : (vogelLadder (k + 1)).cls ℚ =
        -(ladderTwist k).cls ℚ - (ladderClose (k + 1)).cls ℚ := by
      rw [← sub_eq_zero, ← cls_vogelLadder_add_twist_add_close k]
      abel
    have hc := (cls_ladderClose_mem_lambda (k + 1)).2 (swap 1 2)
    rw [Perm.sign_swap (by decide), Units.neg_smul, one_smul] at hc
    rw [h, map_sub, map_neg, relabelLegs_swap_cls_ladderTwist, hc]
    abel

end Diagram

/-- The class `x_k` of the ladder with `k` rungs is an element of Vogel's algebra `Λ`: it
changes sign under every transposition of its three legs. -/
theorem vogelX_mem_lambda (k : ℕ) : (vogelX k : Space ℚ (Fin 3)) ∈ Lambda := by
  have h01 := Diagram.relabelLegs_swap_cls_vogelLadder k
  have h12 := Diagram.relabelLegs_swap_one_two_cls_vogelLadder k
  have h02 : Space.relabelLegs ℚ (swap 0 2) ((Diagram.vogelLadder k).cls ℚ) =
      -(Diagram.vogelLadder k).cls ℚ := by
    have e : swap (0 : Fin 3) 2 = ((swap 0 1).trans (swap 1 2)).trans (swap 0 1) := by decide
    rw [e, ← Space.relabelLegs_relabelLegs, ← Space.relabelLegs_relabelLegs, h01, map_neg, h12,
      neg_neg, h01]
  refine ⟨Diagram.cls_vogelLadder_mem k, Space.relabelLegs_eq_sign_smul fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h01
    | exact h12
    | exact h02
    | (rw [swap_comm]; first | exact h01 | exact h12 | exact h02)

end Jacobi
