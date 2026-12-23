/-
A disc in the three-sphere with a ring of squares along its rim, and a string round the rim.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A long rim

A disc in the three-sphere is cut into a polygon and a ring of `n + 3` squares around it, one in
each row. The rest of the sphere is a ball. A string can wind round the rim of the disc and pass
through every square once.

A row has two vertices `(j, false)`, on the rim, and `(j, true)`, on the polygon, with three legs
each. The legs `0` lead to each other, the others to the rows before and after. The curves of the
two-cells lie in the top sheet. A guide curve runs along the rim, on both sides of the squares and
below it.

All that has to be checked concerns the points of one row and the numbers of rows between
neighbours, so it is settled by computation for all lengths at once.
-/

namespace FurtherTheorems.WalkerWang.Rim

open CombinatorialMapB LatticeConjectures

/-! ### The lattice -/

/-- The legs `(t, k)` of one row: the legs `k` of the vertices `t`. -/
abbrev Leg : Type := Bool × Fin 3

/-- The `k`-th leg after `d` at the same vertex. -/
abbrev turn (k : Fin 3) (d : Leg) : Leg := (d.1, d.2 + k)

/-- The leg at the other end of an edge. -/
abbrev across (d : Leg) : Leg := (xor d.1 (d.2 = 0), -d.2)

/-- How many rows further the other end of an edge is. -/
abbrev shift (d : Leg) : ℤ := if d.2 = 0 then 0 else bif xor d.1 (d.2 = 2) then -1 else 1

/-- The edge of a leg: between the two vertices, on the rim or on the polygon. -/
abbrev edgeOf (d : Leg) : Fin 3 := if d.2 = 0 then 0 else bif d.1 then 2 else 1

/-- How many rows further the edge starts. -/
abbrev edgeShift (d : Leg) : ℤ := if shift d = -1 then -1 else 0

variable (n : ℕ)

/-- The darts are the legs of all rows. -/
abbrev Dart : Type := ZMod (n + 3) × Leg

/-- The next leg at the same vertex. -/
def rot : Equiv.Perm (Dart n) where
  toFun := Prod.map id (turn 1)
  invFun := Prod.map id (turn 2)
  left_inv d := Prod.ext rfl ((by decide : ∀ d, turn 2 (turn 1 d) = d) d.2)
  right_inv d := Prod.ext rfl ((by decide : ∀ d, turn 1 (turn 2 d) = d) d.2)

/-- The other end of an edge. -/
def flipDart (d : Dart n) : Dart n := (d.1 + shift d.2, across d.2)

/-- An edge has two ends. -/
theorem flipDart_flipDart (d : Dart n) : flipDart n (flipDart n d) = d := by
  obtain ⟨j, d⟩ := d
  have h : ∀ d : Leg, shift d + shift (across d) = 0 ∧ across (across d) = d := by decide
  refine Prod.ext ?_ (h d).2
  show j + (shift d : ZMod (n + 3)) + (shift (across d) : ZMod (n + 3)) = j
  rw [add_assoc, ← Int.cast_add, (h d).1, Int.cast_zero, add_zero]

/-- Two legs have the same edge if and only if they are its ends. -/
theorem edge_eq_iff (d d' : Dart n) :
    (d.1 + (edgeShift d.2 : ZMod (n + 3)), edgeOf d.2) = (d'.1 + ↑(edgeShift d'.2), edgeOf d'.2) ↔
      d' = d ∨ d' = flipDart n d := by
  obtain ⟨j, d⟩ := d
  obtain ⟨j', d'⟩ := d'
  constructor
  · intro h
    have h₁ : j + (edgeShift d : ZMod (n + 3)) = j' + (edgeShift d' : ZMod (n + 3)) :=
      congrArg Prod.fst h
    obtain rfl | ⟨rfl, h₂⟩ := (by decide : ∀ d d' : Leg, edgeOf d = edgeOf d' → d' = d ∨
      d' = across d ∧ edgeShift d' + shift d = edgeShift d) d d' (congrArg Prod.snd h)
    · exact Or.inl (Prod.ext (add_right_cancel h₁).symm rfl)
    · refine Or.inr (Prod.ext ?_ rfl)
      rw [← h₂, Int.cast_add, add_left_comm, add_comm j', add_right_inj] at h₁
      exact h₁.symm
  · rintro (h | h)
    · rw [h]
    · obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
      subst h₁
      obtain ⟨h₂, h₃⟩ := (by decide : ∀ d : Leg, shift d + edgeShift (across d) = edgeShift d ∧
        edgeOf (across d) = edgeOf d) d
      refine Prod.ext ?_ h₃.symm
      show j + (edgeShift d : ZMod (n + 3)) = j + (shift d : ZMod (n + 3)) + _
      rw [← h₂, Int.cast_add, add_assoc]

/-- The flip of the darts. -/
def flip : Equiv.Perm (Dart n) where
  toFun := flipDart n
  invFun := flipDart n
  left_inv := flipDart_flipDart n
  right_inv := flipDart_flipDart n

/-- The one-skeleton of the disc. -/
def skeleton : CombinatorialMapB (Dart n) (ZMod (n + 3) × Bool) (ZMod (n + 3) × Fin 3)
    (Quotient (Equiv.Perm.SameCycle.setoid ((rot n)⁻¹ * flip n))) where
  rot := rot n
  flip := flip n
  vert d := (d.1, d.2.1)
  edge d := (d.1 + edgeShift d.2, edgeOf d.2)
  face := Quotient.mk _
  flip_flip := flipDart_flipDart n
  flip_ne d h := (by decide : ∀ d, across d ≠ d) d.2 (congrArg Prod.snd h)
  vert_surjective v := ⟨(v.1, v.2, 0), rfl⟩
  edge_surjective e := by
    obtain ⟨d, h₁, h₂⟩ := (by decide : ∀ e, ∃ d, edgeOf d = e ∧ edgeShift d = 0) e.2
    exact ⟨(e.1, d), Prod.ext (by simp [h₂]) h₁⟩
  face_surjective := Quotient.mk_surjective
  vert_eq_iff d d' := by
    constructor
    · intro h
      obtain ⟨j, d⟩ := d
      obtain ⟨j', d'⟩ := d'
      obtain rfl : j = j' := congrArg Prod.fst h
      obtain rfl | rfl | rfl := (by decide : ∀ d d' : Leg, d.1 = d'.1 →
        d' = d ∨ d' = turn 1 d ∨ d' = turn 2 d) d d' (congrArg Prod.snd h)
      · exact .refl _ _
      · exact ⟨1, rfl⟩
      · exact ⟨-1, rfl⟩
    · exact apply_eq_of_sameCycle (f := rot n) (g := fun d => (d.1, d.2.1)) fun _ => rfl
  edge_eq_iff := edge_eq_iff n
  face_eq_iff _ _ := Quotient.eq

/-- Three edges end at every vertex. -/
theorem isTrivalent_skeleton : (skeleton n).IsTrivalent := fun d =>
  ⟨Prod.ext rfl ((by decide : ∀ d, turn 1 (turn 1 (turn 1 d)) = d) d.2),
    fun h => (by decide : ∀ d, turn 1 d ≠ d) d.2 (congrArg Prod.snd h)⟩

/-- The leg at which an edge starts: the edges on the rim and on the polygon lead to the next row,
those between them inwards. -/
abbrev tail (e : Fin 3) : Leg := (e = 2, e)

/-- An edge starts at its tail. -/
theorem edge_tail (e : ZMod (n + 3) × Fin 3) : (skeleton n).edge (e.1, tail e.2) = e := by
  obtain ⟨h₁, h₂⟩ := (by decide : ∀ e, edgeShift (tail e) = 0 ∧ edgeOf (tail e) = e) e.2
  refine Prod.ext ?_ h₂
  show e.1 + (edgeShift (tail e.2) : ZMod (n + 3)) = e.1
  rw [h₁, Int.cast_zero, add_zero]

/-- No vertex is a source or a sink. -/
def branching : {dir : ZMod (n + 3) × Fin 3 → Dart n // (skeleton n).IsBranching dir} :=
  ⟨fun e => (e.1, tail e.2), edge_tail n, fun v => by
    obtain ⟨d, h, h'⟩ := (by decide : ∀ t : Bool, ∃ d, d.1 = t ∧ tail (edgeOf d) ≠ d) v.2
    refine ⟨⟨(v.1, tail (bif v.2 then 2 else 1)), ?_, congrArg (fun e => (e.1, tail e.2))
      (edge_tail n (v.1, bif v.2 then 2 else 1))⟩, (v.1, d), Prod.ext rfl h,
      fun e => h' (congrArg Prod.snd e)⟩
    exact Prod.ext rfl ((by decide : ∀ t : Bool, (tail (bif t then 2 else 1)).1 = t) v.2)⟩

/-! ### The points and chords of one row

The value of `str` says whether the guide curve is there. -/

/-- The points on the middle of an edge. On the rim there is a point of the square, with the guide
curve there is one more outside and two inside. -/
abbrev pointsOn (str : Bool) (e : Fin 3) (top : Bool) : ℕ :=
  bif top then if e = 1 then bif str then 4 else 1 else 2 else 0

/-- The points on the corner after a leg. -/
abbrev cornerOf (str : Bool) (d : Leg) : ℕ := if str = true ∧ d.1 = false ∧ d.2 ≠ 0 then 2 else 0

/-- The points of one row. -/
abbrev Point (str : Bool) : Type :=
  Σ d : Leg, Σ c : Bool, Σ top : Bool,
    Fin (bif c then cornerOf str d else pointsOn str (edgeOf d) top)

/-- The side and the number of the other end of the chord at a point. -/
def partnerIndex (str : Bool) (d : Leg) (c top : Bool) (i : ℕ) : Leg × Bool × ℕ :=
  if d.1 = true then (turn (if i = 0 then 2 else 1) d, false, 1 - i)
  else bif str then
    match d.2, c, top, i with
    | 0, _, _, 0 => ((false, 2), false, 1)
    | 0, _, _, _ => ((false, 1), false, 2)
    | 1, false, _, 0 => ((false, 1), false, 1)
    | 1, false, _, 1 => ((false, 1), false, 0)
    | 1, false, _, 2 => ((false, 0), false, 1)
    | 1, false, _, _ => ((false, 1), true, 0)
    | 1, true, true, 0 => ((false, 1), false, 3)
    | 1, true, true, _ => ((false, 2), false, 0)
    | 1, true, false, i => ((false, 2), true, 1 - i)
    | 2, false, _, 0 => ((false, 1), true, 1)
    | 2, false, _, 1 => ((false, 0), false, 0)
    | 2, false, _, 2 => ((false, 2), true, 1)
    | 2, false, _, _ => ((false, 2), true, 0)
    | 2, true, true, 0 => ((false, 2), false, 3)
    | 2, true, true, _ => ((false, 2), false, 2)
    | 2, true, false, i => ((false, 1), true, 1 - i)
  else
    match d.2, i with
    | 0, 0 => ((false, 2), false, 0)
    | 0, _ => ((false, 1), false, 0)
    | 1, _ => ((false, 0), false, 1)
    | 2, _ => ((false, 0), false, 0)

/-- The other end of each chord is a point of its side. -/
theorem partnerIndex_lt (str : Bool) : ∀ x : Point str,
    let y := partnerIndex str x.1 x.2.1 x.2.2.1 x.2.2.2
    y.2.2 < bif y.2.1 then cornerOf str y.1 else pointsOn str (edgeOf y.1) x.2.2.1 := by
  revert str
  decide +kernel

/-- The other end of the chord at a point. -/
def partner (str : Bool) (x : Point str) : Point str :=
  ⟨(partnerIndex str x.1 x.2.1 x.2.2.1 x.2.2.2).1, (partnerIndex str x.1 x.2.1 x.2.2.1 x.2.2.2).2.1,
    x.2.2.1, ⟨_, partnerIndex_lt str x⟩⟩

/-- A chord has two ends. -/
theorem partner_partner (str : Bool) : ∀ x, partner str (partner str x) = x := by
  revert str
  decide +kernel

/-- The number of legs passed on the way counterclockwise from one point to another. -/
def legs {str : Bool} (x y : Point str) : ℕ :=
  if x.1 = y.1 then if toLex (y.2.1, (y.2.2.2 : ℕ)) < toLex (x.2.1, (x.2.2.2 : ℕ)) then 3 else 0
  else if turn 1 x.1 = y.1 then 1 else 2

/-- The position of a point as seen from another one. -/
def arc {str : Bool} (x y : Point str) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (legs x y, toLex (y.2.1, (y.2.2.2 : ℕ)))

set_option synthInstance.maxSize 4000 in
/-- The chords of a hexagon do not cross. -/
theorem noncrossing_partner (str : Bool) : ∀ x z : Point str, z.1.1 = x.1.1 →
    z.2.2.1 = x.2.2.1 → z ≠ x → arc x z < arc x (partner str x) →
      arc x (partner str z) < arc x (partner str x) := by
  revert str
  decide +kernel

/-- The point of the next hexagon, its row left aside. -/
def join {str : Bool} : Point str → Point str
  | ⟨d, false, top, i⟩ => ⟨across d, false, top, Fin.cast (congrArg (fun e => pointsOn str e top)
      ((by decide : ∀ d, edgeOf d = edgeOf (across d)) d)) i.rev⟩
  | ⟨d, true, top, i⟩ => ⟨d, true, !top, i⟩

/-- The next point of a curve, with its row. -/
def step {str : Bool} (x : ℤ × Point str) : ℤ × Point str :=
  (x.1 + bif (partner str x.2).2.1 then 0 else shift (partner str x.2).1, join (partner str x.2))

/-- The curve of a point: a square, `0`, the polygon, `1`, or the guide curve, `2`. -/
def colour {str : Bool} (x : Point str) : Fin 3 :=
  if x.1.1 = true then if x.1.2 = 1 ∧ (x.2.2.2 : ℕ) = 1 ∨ x.1.2 = 2 ∧ (x.2.2.2 : ℕ) = 0 then 1 else 0
  else if x.2.1 = false ∧ (x.1.2 = 0 ∨ str = false ∨
    (x.2.2.2 : ℕ) = if x.1.2 = 1 then 2 else 1) then 0 else 2

/-- How many rows further the square of a point is. -/
def rows {str : Bool} (x : Point str) : ℤ :=
  if x.1.2 = (bif x.1.1 then 1 else 2) ∨ x.1.2 = 0 ∧ (x.2.2.2 : ℕ) = bif x.1.1 then 1 else 0 then -1
  else 0

/-- The point at which a square starts. -/
def squareStart (str : Bool) : Point str :=
  ⟨(false, 1), false, true, ⟨bif str then 2 else 0, by revert str; decide⟩⟩

/-- The point at which the polygon starts. -/
def polygonStart (str : Bool) : Point str := ⟨(true, 1), false, true, ⟨1, by revert str; decide⟩⟩

/-- The point at which the guide curve starts. -/
def guideStart : Point true := ⟨(false, 2), false, true, ⟨2, by decide⟩⟩

/-- A chord belongs to one curve. -/
theorem colour_partner (str : Bool) : ∀ x : Point str, colour (partner str x) = colour x ∧
    (colour x = 0 → rows (partner str x) = rows x) := by
  revert str
  decide +kernel

/-- A curve goes on as the same curve. -/
theorem colour_step (str : Bool) : ∀ x : Point str, colour (step (0, x)).2 = colour x ∧
    (colour x = 0 → (step (0, x)).1 + rows (step (0, x)).2 = rows x) := by
  revert str
  decide +kernel

/-- The squares and the polygon start at their points. -/
theorem colour_start (str : Bool) : colour (squareStart str) = 0 ∧ rows (squareStart str) = 0 ∧
    colour (polygonStart str) = 1 := by
  revert str
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A square passes all its points within four steps. -/
theorem exists_step_square (str : Bool) : ∀ x : Point str, colour x = 0 → ∃ m < 4,
    step^[m] (rows x, squareStart str) = (0, x) ∨
      step^[m] (rows x, squareStart str) = (0, partner str x) := by
  revert str
  decide +kernel

/-- The polygon has one chord in every row. -/
theorem eq_polygonStart (str : Bool) : ∀ x : Point str, colour x = 1 →
    polygonStart str = x ∨ polygonStart str = partner str x := by
  revert str
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The guide curve passes all its points within seven steps. -/
theorem exists_step_guide : ∀ x : Point true, colour x = 2 → ∃ m < 7,
    ∃ r ∈ [(0 : ℤ), -1], step^[m] (r, guideStart) = (0, x) ∨
      step^[m] (r, guideStart) = (0, partner true x) := by
  decide +kernel

/-- The polygon and the guide curve go to the next row. -/
theorem step_long (str : Bool) : step^[1] (0, polygonStart str) = (1, polygonStart str) ∧
    step^[7] (0, guideStart) = (1, guideStart) := by
  revert str
  decide +kernel

/-! ### The curves -/

/-- The points on the middle of an edge, which do not depend on its row. -/
abbrev mid (str : Bool) (e : ZMod (n + 3) × Fin 3) (top : Bool) : ℕ := pointsOn str e.2 top

/-- The points on a corner, which do not depend on its row. -/
abbrev corner (str : Bool) (d : Dart n) : ℕ := cornerOf str d.2

/-- The points of all rows. -/
abbrev Side (str : Bool) : Type := (skeleton n).SidePoint (mid n str) (corner n str)

variable {n} {str : Bool}

/-- The point `x` of the row `j`. -/
def place (j : ZMod (n + 3)) (x : Point str) : Side n str := ⟨(j, x.1), x.2⟩

/-- A point in its row. -/
def inRow (x : Side n str) : Point str := ⟨x.1.2, x.2⟩

/-- The point `x` of a row that is counted from the row `j`. -/
def spot (j : ZMod (n + 3)) (x : ℤ × Point str) : Side n str := place (j + x.1) x.2

/-- No row further is the same row. -/
theorem spot_zero (j : ZMod (n + 3)) (x : Point str) : spot j (0, x) = place j x := by
  rw [spot, Int.cast_zero, add_zero]

variable (n str) in
/-- The chords of all rows. -/
def chords : Equiv.Perm (Side n str) :=
  Function.Involutive.toPerm (fun x => place x.1.1 (partner str (inRow x))) fun x =>
    congrArg (place x.1.1) (partner_partner str (inRow x))

/-- A chord joins different points at one vertex. -/
theorem chords_spec (x : Side n str) :
    chords n str x ≠ x ∧ (skeleton n).vert (chords n str x).1 = (skeleton n).vert x.1 := by
  have h : ∀ (str : Bool) (x : Point str), partner str x ≠ x ∧ (partner str x).1.1 = x.1.1 := by
    decide +kernel
  exact ⟨fun h' => (h str (inRow x)).1 (congrArg inRow h'), Prod.ext rfl (h str (inRow x)).2⟩

/-- The position of a point of a row as seen from another one is that in the row. -/
theorem arcPosition_place (j : ZMod (n + 3)) (x y : Point str) :
    arcPosition (place j x) (place j y) = arc x y := by
  have h : ∀ a b : Leg, ((j, a) = (j, b)) = (a = b) := fun a b => by simp
  have h' : ((skeleton n).rot (place j x).1 = (place j y).1) = (turn 1 x.1 = y.1) := h _ _
  have h'' : ((place j x).1 = (place j y).1) = (x.1 = y.1) := h _ _
  unfold arcPosition legsPassed
  simp only [h', h'']
  rfl

/-- The chords do not cross. -/
theorem noncrossing (x z : Side n str)
    (hv : (skeleton n).vert z.1 = (skeleton n).vert x.1) (hs : z.2.2.1 = x.2.2.1) (hne : z ≠ x)
    (h : arcPosition x z < arcPosition x (chords n str x)) :
    arcPosition x (chords n str z) < arcPosition x (chords n str x) := by
  obtain ⟨⟨j, a⟩, x⟩ := x
  obtain ⟨⟨j', c⟩, z⟩ := z
  obtain rfl : j' = j := congrArg Prod.fst hv
  have h₁ := arcPosition_place j' (str := str) ⟨a, x⟩
  have := noncrossing_partner str ⟨a, x⟩ ⟨c, z⟩ (congrArg Prod.snd hv) hs (fun h => hne ?_) ?_
  · exact (h₁ _).trans_lt (this.trans_eq (h₁ _).symm)
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    rw [eq_of_heq h]
  · exact (h₁ _).symm.trans_lt (h.trans_eq (h₁ _))

/-- The point of the next hexagon, with its row. -/
theorem joinPoint_place (j : ZMod (n + 3)) (x : Point str) : joinPoint (place j x) =
    place (j + ((bif x.2.1 then 0 else shift x.1 : ℤ) : ZMod (n + 3))) (join x) := by
  obtain ⟨d, _ | _, top, i⟩ := x
  · rfl
  · have h : j = j + ((0 : ℤ) : ZMod (n + 3)) := by rw [Int.cast_zero, add_zero]
    exact congrArg (fun j => place j (⟨d, true, !top, i⟩ : Point str)) h

/-- The steps of a curve are those in the rows. -/
theorem semiconj_spot (j : ZMod (n + 3)) :
    Function.Semiconj (spot (str := str) j) step fun x => joinPoint (chords n str x) := fun x => by
  show _ = joinPoint (place _ _)
  rw [joinPoint_place, spot, step, Int.cast_add, ← add_assoc]
  rfl

/-- The next point of a curve is found in the row. -/
theorem next_eq_spot (x : Side n str) :
    joinPoint (chords n str x) = spot x.1.1 (step (0, inRow x)) := by
  rw [semiconj_spot x.1.1, spot_zero]
  rfl

/-- A curve that comes to the next row goes to all rows. -/
theorem exists_iterate_of_step {k : ℕ} {s : Point str} (h : step^[k] (0, s) = (1, s))
    (j : ZMod (n + 3)) :
    (fun y => joinPoint (chords n str y))^[k * j.val] (place 0 s) = place j s := by
  have key : ∀ l : ℕ, (fun y => joinPoint (chords n str y))^[k * l] (place 0 s) = place l s := by
    intro l
    induction l with
    | zero => rw [Nat.cast_zero]; rfl
    | succ l ih =>
      have hs := (semiconj_spot (str := str) (l : ZMod (n + 3))).iterate_right k (0, s)
      rw [show k * (l + 1) = k + k * l by ring, Function.iterate_add_apply, ih, ← spot_zero, ← hs,
        h, spot, Int.cast_one, Nat.cast_succ]
  rw [key, ZMod.natCast_zmod_val]

/-- The curve of a point: a square with its row, the polygon, or the guide curve, `none`. -/
def label (x : Side n str) : Option (Option (ZMod (n + 3))) :=
  if colour (inRow x) = 0 then some (some (x.1.1 + rows (inRow x)))
  else if colour (inRow x) = 1 then some none else none

/-- What the curve says about a point. -/
theorem of_label_eq {x : Side n str} {p : Option (ZMod (n + 3))} (h : label x = some p) :
    colour (inRow x) = p.elim 1 (fun _ => 0) ∧
      ∀ j ∈ p, x.1.1 + (rows (inRow x) : ZMod (n + 3)) = j := by
  rw [label] at h
  split_ifs at h with h₀ h₁ <;> obtain rfl := Option.some.inj h
  · exact ⟨h₀, fun j hj => Option.some.inj hj⟩
  · exact ⟨h₁, fun j hj => absurd hj (Option.not_mem_none j)⟩

/-- The point at which the curve of a two-cell starts. -/
def start (str : Bool) : Option (ZMod (n + 3)) → Side n str
  | some j => place j (squareStart str)
  | none => place 0 (polygonStart str)

/-- Each curve starts at one of its points. -/
theorem label_start (p : Option (ZMod (n + 3))) : label (start str p) = some p := by
  obtain ⟨h₁, h₂, h₃⟩ := colour_start str
  rcases p with _ | j
  · exact (if_neg (by rw [show colour (inRow (start str none)) = _ from h₃]; decide)).trans
      (if_pos h₃)
  · refine (if_pos h₁).trans ?_
    show some (some (j + (rows (squareStart str) : ZMod (n + 3)))) = _
    rw [h₂, Int.cast_zero, add_zero]

/-- A chord belongs to one curve. -/
theorem label_chords (x : Side n str) : label (chords n str x) = label x := by
  obtain ⟨h₁, h₂⟩ := colour_partner str (inRow x)
  show (if colour (partner str (inRow x)) = 0 then
    some (some (x.1.1 + (rows (partner str (inRow x)) : ZMod (n + 3)))) else
      if colour (partner str (inRow x)) = 1 then some none else none) = _
  rw [h₁, label]
  split_ifs with h
  · rw [h₂ h]
  · rfl
  · rfl

/-- A curve goes on as the same curve. -/
theorem label_next (x : Side n str) : label (joinPoint (chords n str x)) = label x := by
  obtain ⟨h₁, h₂⟩ := colour_step str (inRow x)
  rw [next_eq_spot]
  show (if colour (step (0, inRow x)).2 = 0 then some (some (x.1.1 +
    ((step (0, inRow x)).1 : ZMod (n + 3)) + (rows (step (0, inRow x)).2 : ZMod (n + 3)))) else
      if colour (step (0, inRow x)).2 = 1 then some none else none) = _
  rw [h₁, label]
  split_ifs with h
  · rw [← h₂ h, Int.cast_add, ← add_assoc]
  · rfl
  · rfl

/-- The points and chords that a curve passes belong to it. -/
theorem label_eq_of_iterate {m : ℕ} {x y : Side n str}
    (h : (fun y => joinPoint (chords n str y))^[m] y = x ∨
      (fun y => joinPoint (chords n str y))^[m] y = chords n str x) : label x = label y := by
  have key : ∀ m, label ((fun y => joinPoint (chords n str y))^[m] y) = label y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', label_next, ih]
  rw [← key m]
  obtain h | h := h
  · rw [h]
  · rw [h, label_chords]

/-- The curve of a two-cell passes all its chords. -/
theorem exists_iterate {x : Side n str} {p : Option (ZMod (n + 3))} (hp : label x = some p) :
    ∃ m, (fun y => joinPoint (chords n str y))^[m] (start str p) = x ∨
      (fun y => joinPoint (chords n str y))^[m] (start str p) = chords n str x := by
  rw [label] at hp
  split_ifs at hp with h₀ h₁
  · obtain rfl := Option.some.inj hp
    obtain ⟨m, -, h⟩ := exists_step_square str (inRow x) h₀
    have hs := (semiconj_spot (str := str) x.1.1).iterate_right m (rows (inRow x), squareStart str)
    refine ⟨m, h.imp (fun h => ?_) fun h => ?_⟩ <;>
    · refine hs.symm.trans ?_
      rw [h, spot_zero]
      rfl
  · obtain rfl := Option.some.inj hp
    have h := exists_iterate_of_step (n := n) (step_long str).1 x.1.1
    exact ⟨_, (eq_polygonStart str (inRow x) h₁).imp (fun e => h.trans (congrArg (place x.1.1) e))
      fun e => h.trans (congrArg (place x.1.1) e)⟩

/-- The guide curve passes all its chords. -/
theorem exists_iterate_guideStart {x : Side n true} (hx : label x = none) :
    ∃ m, (fun y => joinPoint (chords n true y))^[m] (place 0 guideStart) = x ∨
      (fun y => joinPoint (chords n true y))^[m] (place 0 guideStart) = chords n true x := by
  have h₂ : colour (inRow x) = 2 := by
    rw [label] at hx
    split_ifs at hx with h₀ h₁
    exact (by decide : ∀ q : Fin 3, q ≠ 0 → q ≠ 1 → q = 2) _ h₀ h₁
  obtain ⟨m, -, r, -, h⟩ := exists_step_guide (inRow x) h₂
  have hr := exists_iterate_of_step (n := n) (step_long true).2 (x.1.1 + r)
  have hs := (semiconj_spot (str := true) x.1.1).iterate_right m (r, guideStart)
  refine ⟨m + 7 * (x.1.1 + r : ZMod (n + 3)).val, h.imp (fun h => ?_) fun h => ?_⟩ <;>
  · rw [Function.iterate_add_apply, hr]
    refine hs.symm.trans ?_
    rw [h, spot_zero]
    rfl

/-- The closed curves with the points and chords of all rows, given by their starts. -/
def curves {I : Type} (s : I → Side n str) (hm : ∀ i, (s i).2.1 = false)
    (hc : ∀ x, ∃! i, ∃ m, (fun y => joinPoint (chords n str y))^[m] (s i) = x ∨
      (fun y => joinPoint (chords n str y))^[m] (s i) = chords n str x) :
    PlaquetteCurves (skeleton n) I where
  trivalent := isTrivalent_skeleton n
  mid := mid n str
  corner := corner n str
  chord := chords n str
  start := s
  chord_chord := (chords n str).left_inv
  chord_ne x := (chords_spec x).1
  chord_vert x := (chords_spec x).2
  chord_sheet _ := rfl
  noncrossing := noncrossing
  start_mid := hm
  cover := hc

variable (n)

/-- The squares and the polygon. -/
def cells : PlaquetteCurves (skeleton n) (Option (ZMod (n + 3))) :=
  curves (start false) (by rintro (_ | _) <;> rfl) fun x => by
    obtain ⟨p, hp⟩ : ∃ p, label x = some p := by
      have h := (by decide +kernel : ∀ x : Point false, colour x ≠ 2) (inRow x)
      rw [label]
      split_ifs with h₀ h₁
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd ((by decide : ∀ q : Fin 3, q ≠ 0 → q ≠ 1 → q = 2) _ h₀ h₁) h
    refine ⟨p, exists_iterate hp, ?_⟩
    rintro q ⟨m, h⟩
    exact Option.some.inj ((label_start q).symm.trans ((label_eq_of_iterate h).symm.trans hp))

/-- The squares, the polygon and the guide curve. -/
def cellsAndGuide : PlaquetteCurves (skeleton n) (Option (ZMod (n + 3)) ⊕ Unit) :=
  curves (Sum.elim (start true) fun _ => place 0 guideStart) (by rintro ((_ | _) | _) <;> rfl)
    fun x => by
      have hl : ∀ i : Option (ZMod (n + 3)) ⊕ Unit, label (n := n)
          (Sum.elim (start true) (fun _ => place 0 guideStart) i) = i.elim some fun _ => none := by
        rintro (p | _)
        · exact label_start p
        · exact (if_neg (by decide +kernel : colour guideStart ≠ 0)).trans
            (if_neg (by decide +kernel : colour guideStart ≠ 1))
      rcases h : label x with _ | p
      · refine ⟨Sum.inr (), exists_iterate_guideStart h, ?_⟩
        rintro (q | _) ⟨m, hm⟩
        · exact absurd ((label_start q).symm.trans ((label_eq_of_iterate hm).symm.trans h))
            (Option.some_ne_none q)
        · rfl
      · refine ⟨Sum.inl p, exists_iterate h, ?_⟩
        rintro q ⟨m, hm⟩
        have := (hl q).symm.trans ((label_eq_of_iterate hm).symm.trans h)
        rcases q with q | _
        · exact congrArg Sum.inl (Option.some.inj this)
        · exact absurd this.symm (Option.some_ne_none p)

end FurtherTheorems.WalkerWang.Rim
