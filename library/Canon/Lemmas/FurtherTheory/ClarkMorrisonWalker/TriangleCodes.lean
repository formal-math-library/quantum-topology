/-
The courses of the curves in the hole of a third move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCurves
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleSides
import Canon.Lemmas.Logic.Numerals
import Canon.Lemmas.Logic.QuickDecide
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractForm

/-!
# Codes of curves in the hole of a third move

A state of one side of a third move and a state of the other that shows the same picture are joined
by seams on the strands, and so are the straight state and the state with the circle of either side.
The sides of these seams, with the arcs of the two pictures, make curves.  Up to the heights of the
strands there are 72 and 48 cases; in each a number to the base `16` says by its digits which marks
the seams join and on which curve each arc lies.

## Main definitions and results

* `FurtherTheory.TriangleCode.slideCodes`, `FurtherTheory.TriangleCode.circleCodes`: the numbers.
* `FurtherTheory.TriangleCode.exists_mem_slideCodes`: any two states with one picture have one.
* `FurtherTheory.TriangleCode.exists_mem_circleCodes`: the straight state has one on either side.
-/

noncomputable section

namespace FurtherTheory.TriangleCode

open BarNatan _root_.ClarkMorrisonWalker _root_.ClarkMorrisonWalker.Triangle Sum
open BarNatan.OrientedTangleDiagram (triangleStart)
open Numerals
attribute [local instance 5000] QuickDecide.forallBool QuickDecide.forallFin
  QuickDecide.forallFunSucc QuickDecide.forallFunZero QuickDecide.forallLt QuickDecide.forallMem
  QuickDecide.forallSigma QuickDecide.forallSum

/-- A point of the triangle below, `false`, or above. -/
abbrev SidePoint := Bool × ArcEnd (Fin 3) (fun _ => 4) 6

/-- A mark of the triangle below or above. -/
abbrev SideMark := Bool × Fin 3 × Bool

/-- A point handed on with numerals for its parts. -/
def pointThen {α : Type} (x : SidePoint) (k : SidePoint → α) : α :=
  match x with
  | (false, inl q) => finThen q fun q => k (false, inl q)
  | (true, inl q) => finThen q fun q => k (true, inl q)
  | (false, inr ⟨c, p⟩) => finThen c fun c => finThen (n := 4) p fun p => k (false, inr ⟨c, p⟩)
  | (true, inr ⟨c, p⟩) => finThen c fun c => finThen (n := 4) p fun p => k (true, inr ⟨c, p⟩)

@[simp]
theorem pointThen_eq {α : Type} (x : SidePoint) (k : SidePoint → α) : pointThen x k = k x := by
  rcases x with ⟨_ | _, _ | ⟨_, _⟩⟩ <;> simp [pointThen]

/-- A digit to the base `16`. -/
def digit (n i : ℕ) : ℕ := (n.shiftRight (.mul 4 i)).land 15

/-- A binary digit. -/
def bit (n i : ℕ) : Bool := ((n.shiftRight i).land 1).beq 1

/-- The number of the arc at a point of a triangle. -/
def arcNo (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) : ℕ :=
  digit (bif i then 0x548783267610543210 else 0x872156804376543210)
    (x.elim Fin.val fun y => 6 + 4 * y.1.val + y.2.val)

theorem arcNo_pair : ∀ i x, arcNo i ((sideArcs i).pair x) = arcNo i x := by
  decide +kernel

/-- The dart whose direction is not `t` and whose next dart has the direction `s`, if the first two
darts of a crossing have the directions `s₀` and `s₁`. -/
def dartOf (s₀ s₁ t s : Bool) : Fin 4 :=
  bif t ^^ s₀ ^^ s ^^ s₁ then bif t ^^ s₀ then 0 else 2 else bif t ^^ s₁ then 1 else 3

/-- The mark at the other end of the seam from a mark, by the digits `0` to `11`. -/
def codeMate (n : ℕ) (m : SideMark) : SideMark :=
  let j := digit n (6 * m.1.toNat + 2 * m.2.1 + m.2.2.toNat)
  (Nat.ble 6 j, Fin.ofNat 3 (j / 2), bit j 0)

/-- The marks of a crossing are present: seams join them to others. -/
def codeMarked (n : ℕ) (i : Bool) (k : Fin 3) : Bool :=
  !(digit n (6 * i.toNat + 2 * k)).beq (6 * i.toNat + 2 * k)

/-- The triangle below is that before the move; the triangle above may be either. -/
def codeSide (n : ℕ) (i : Bool) : Bool := i && !bit n 249

/-- The number of the curve through a point, by the digits `12` to `29`. -/
def codeCurve (n : ℕ) (x : SidePoint) : ℕ :=
  digit n (12 + 9 * x.1.toNat + arcNo (codeSide n x.1) x.2)

/-- The distance of an arc from the base of its curve, by the digits `30` to `47`. -/
def codeDist (n : ℕ) (x : SidePoint) : ℕ :=
  digit n (30 + 9 * x.1.toNat + arcNo (codeSide n x.1) x.2)

/-- The base of a closed curve; the digit `48` is the number of these curves. -/
def codeClosed (n j : ℕ) : SidePoint :=
  (Nat.ble 3 (digit n (49 + 2 * j)),
    inr ⟨Fin.ofNat 3 (digit n (49 + 2 * j)), Fin.ofNat 4 (digit n (50 + 2 * j))⟩)

/-- The base of a curve: an end if it has one. -/
def codeBase (n j : ℕ) : SidePoint :=
  bif Nat.ble 6 j then codeClosed n (j - 6)
    else (!(codeCurve n (false, inl (Fin.ofNat 6 j))).beq j, inl (Fin.ofNat 6 j))

/-- The direction of a dart. -/
def codeStart (n : ℕ) (k : Fin 3) (p : Fin 4) : Bool := bit n (228 + 4 * k + p)

/-- The states of the two triangles. -/
def codeState (n : ℕ) (i : Bool) (k : Fin 3) : Bool := bit n (240 + 3 * i.toNat + k)

/-- The directions of the three strands. -/
def codeDirection (n : ℕ) (k : Fin 3) : Bool := bit n (246 + k)

/-- The dart of a mark on one of its sides. -/
def markDart (n : ℕ) (m : SideMark) (s : Bool) : SidePoint :=
  (m.1, inr ⟨m.2.1, dartOf (codeStart n m.2.1 0) (codeStart n m.2.1 1) m.2.2 s⟩)

/-- The dart after one of a crossing on a curve. -/
def codeCross (n : ℕ) (i : Bool) (k : Fin 3) (p : Fin 4) : SidePoint :=
  bif codeMarked n i k then
    markDart n (codeMate n (i, k, !codeStart n k p)) (codeStart n k (p + 1))
  else (i, inr ⟨k, turn (codeState n i k) p⟩)

/-- The other end of the curve from an end, if it turns back. -/
def codeTurn (n : ℕ) (i : Bool) (q : Fin 6) : Fin 6 :=
  (([0, 1, 2, 3, 4, 5] : List (Fin 6)).find? fun p => !(p.val.beq q) &&
    (codeCurve n (i, inl p)).beq (codeCurve n (i, inl q))).getD q

/-- The next arc along a strand of the two pictures glued at their ends. -/
def codeStrand (n : ℕ) (x : SidePoint) : SidePoint :=
  ((sideArcs (codeSide n x.1)).pair x.2).elim (fun q => (!x.1, inl q))
    fun y => (x.1, inr ⟨y.1, turn (codeState n x.1 y.1) y.2⟩)

/-- A mark lies at one of the next arcs along a strand. -/
def codeReaches (n : ℕ) (m : SideMark) : ℕ → SidePoint → Bool
  | 0, _ => false
  | k + 1, x => x.2.elim (fun _ => false) (fun y => x.1 == m.1 && y.1.val.beq m.2.1 &&
      codeStart n y.1 y.2 == !m.2.2) || pointThen (codeStrand n x) (codeReaches n m k)

/-! ### Points by numbers

The tables below are checked with the numbers of the points, in a form that the kernel runs fast. -/

/-- The number of a point of a triangle: the ends come first. -/
def spot (x : ArcEnd (Fin 3) (fun _ => 4) 6) : ℕ :=
  x.elim Fin.val fun y => 6 + 4 * y.1.val + y.2.val

theorem spot_injective : ∀ x y, spot x = spot y → x = y := by
  decide +kernel

theorem spot_turn : ∀ (k : Fin 3) (p : Fin 4) (u : Bool),
    Nat.add 6 (Nat.xor (Nat.add (Nat.mul 4 k) p) (Bool.rec 1 3 u)) = spot (inr ⟨k, turn u p⟩) := by
  decide +kernel

theorem blt_spot_inl (q : Fin 6) : Nat.blt (spot (inl q)) 6 = true := by
  rw [Nat.blt_eq]
  exact q.2

theorem spot_inr : ∀ (k : Fin 3) (p : Fin 4), Nat.blt (spot (inr ⟨k, p⟩)) 6 = false ∧
    Nat.div (Nat.sub (spot (inr ⟨k, p⟩)) 6) 4 = k ∧ Nat.mod (Nat.sub (spot (inr ⟨k, p⟩)) 6) 4 = p ∧
      Nat.sub (spot (inr ⟨k, p⟩)) 6 = Nat.add (Nat.mul 4 k) p ∧
      Nat.add 222 (spot (inr ⟨k, p⟩)) = 228 + 4 * k + p := by
  decide +kernel

/-- The place of the digit for the arc at a point, the digits of the arcs beginning at `s`. -/
def arcAt (n s : ℕ) (i : Bool) (P : ℕ) : ℕ :=
  Bool.rec (Nat.add s (digit 0x872156804376543210 P)) (Nat.add (Nat.add s 9)
    (digit (Bool.rec 0x548783267610543210 0x872156804376543210 (bit n 249)) P)) i

theorem arcAt_spot (n s : ℕ) (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    arcAt n s i (spot x) = s + 9 * i.toNat + arcNo (codeSide n i) x := by
  cases i
  · rfl
  · unfold arcAt codeSide arcNo
    cases bit n 249 <;> rfl

/-- The number of the curve through a point. -/
def curveAt (n : ℕ) (i : Bool) (P : ℕ) : ℕ := digit n (arcAt n 12 i P)

theorem curveAt_spot (n : ℕ) (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    curveAt n i (spot x) = codeCurve n (i, x) :=
  congrArg (digit n) (arcAt_spot n 12 i x)

/-- The distance of an arc from the base of its curve. -/
def distAt (n : ℕ) (i : Bool) (P : ℕ) : ℕ := digit n (arcAt n 30 i P)

theorem distAt_spot (n : ℕ) (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    distAt n i (spot x) = codeDist n (i, x) :=
  congrArg (digit n) (arcAt_spot n 30 i x)

/-- The dart of a mark on one of its sides. -/
def dartAt (n k : ℕ) (t s : Bool) : ℕ :=
  Nat.add (Nat.add 6 (Nat.mul 4 k)) (dartOf (bit n (Nat.add 228 (Nat.mul 4 k)))
    (bit n (Nat.succ (Nat.add 228 (Nat.mul 4 k)))) t s).val

/-- The dart after one of a crossing on a curve, handed on by its side and its number. -/
def crossThen {α : Type} (n : ℕ) (i : Bool) (k p : ℕ) (f : Bool → ℕ → α) : α :=
  numeralThen (Nat.add (Bool.rec 0 6 i) (Nat.mul 2 k)) fun m => Bool.rec
    (numeralThen (digit n (Nat.add m
        (Bool.rec 1 0 (bit n (Nat.add (Nat.add 228 (Nat.mul 4 k)) p))))) fun j =>
      numeralThen (dartAt n (Nat.mod (Nat.div j 2) 3) (bit j 0)
        (bit n (Nat.add (Nat.add 228 (Nat.mul 4 k)) (Nat.mod (Nat.add p 1) 4)))) (f (Nat.ble 6 j)))
    (numeralThen (Nat.add 6 (Nat.xor (Nat.add (Nat.mul 4 k) p)
      (Bool.rec 1 3 (bit n (Nat.add (Nat.add 240 (Bool.rec 0 3 i)) k))))) (f i))
    ((digit n m).beq m)

theorem crossThen_eq {α : Type} (n : ℕ) (i : Bool) (k : Fin 3) (p : Fin 4) (f : Bool → ℕ → α) :
    crossThen n i k p f = f (codeCross n i k p).1 (spot (codeCross n i k p).2) := by
  have hm : Nat.add (Bool.rec 0 6 i) (Nat.mul 2 k) = 6 * i.toNat + 2 * k := by cases i <;> rfl
  have hs : Nat.add (Nat.add 240 (Bool.rec 0 3 i)) k = 240 + 3 * i.toNat + k := by cases i <;> rfl
  have hb : ∀ b : Bool, (Bool.rec 1 0 b : ℕ) = (!b).toNat := by decide
  unfold crossThen codeCross codeMarked
  simp only [numeralThen_eq, hm, hs, hb]
  cases (digit n (6 * i.toNat + 2 * k)).beq (6 * i.toNat + 2 * k)
  · rfl
  · exact congrArg (f i) (spot_turn k p _)

/-- The point at the other end of an arc. -/
def acrossAt (s : Bool) (P : ℕ) : ℕ :=
  (Nat.shiftRight (Bool.rec 0xb070201050611000403100c0d09080f0e0a
    0x5040d090f0302080e0a010011100c0b0706 s) (Nat.mul 8 P)).land 255

theorem acrossAt_spot : ∀ s x, acrossAt s (spot x) = spot ((sideArcs s).pair x) := by
  decide +kernel

/-- The next arc along a strand, handed on by its side and its number. -/
def strandThen {α : Type} (n : ℕ) (i : Bool) (P : ℕ) (f : Bool → ℕ → α) : α :=
  numeralThen (acrossAt (codeSide n i) P) fun Q => Bool.rec
    (numeralThen (Nat.add 6 (Nat.xor (Nat.sub Q 6) (Bool.rec 1 3 (bit n
      (Nat.add (Nat.add 240 (Bool.rec 0 3 i)) (Nat.div (Nat.sub Q 6) 4)))))) (f i))
    (f (!i) Q) (Nat.blt Q 6)

theorem strandThen_eq {α : Type} (n : ℕ) (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6)
    (f : Bool → ℕ → α) :
    strandThen n i (spot x) f = f (codeStrand n (i, x)).1 (spot (codeStrand n (i, x)).2) := by
  have hs : ∀ k : ℕ, Nat.add (Nat.add 240 (Bool.rec 0 3 i)) k = 240 + 3 * i.toNat + k := fun k => by
    cases i <;> rfl
  unfold strandThen codeStrand
  simp only [numeralThen_eq, acrossAt_spot, hs]
  rcases (sideArcs (codeSide n i)).pair x with q | ⟨k, p⟩
  · rw [blt_spot_inl]
    rfl
  · obtain ⟨h₁, h₂, -, h₃, -⟩ := spot_inr k p
    rw [h₁, h₂, h₃]
    exact congrArg (f i) (spot_turn k p _)

/-- A mark lies at one of the next arcs along a strand. -/
def reachesAt (n : ℕ) (i : Bool) (k : ℕ) (t : Bool) (l : ℕ) : Bool → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ r j P => Bool.rec (strandThen n j P r) true
    ((Nat.div (Nat.sub P 6) 4).beq k && !Nat.blt P 6 && j == i && bit n (Nat.add 222 P) == !t)) l

theorem reachesAt_spot (n : ℕ) (m : SideMark) (l : ℕ) : ∀ i x,
    reachesAt n m.1 m.2.1 m.2.2 l i (spot x) = codeReaches n m l (i, x) := by
  induction l with
  | zero => exact fun _ _ => rfl
  | succ l ih =>
    intro i x
    have e : ∀ a b : Bool, (Bool.rec a true b : Bool) = (b || a) := by decide
    rw [codeReaches, pointThen_eq]
    refine (e _ _).trans (congrArg₂ (· || ·) ?_ ((strandThen_eq n i x _).trans (ih _ _)))
    rcases x with q | ⟨k, p⟩
    · simp [blt_spot_inl]
    · obtain ⟨h₁, h₂, -, -, h₃⟩ := spot_inr k p
      rw [h₁, h₂, h₃]
      simp [codeStart, Bool.and_comm, Bool.and_assoc]

/-- The base of a curve, handed on by its side and its number. -/
def baseThen {α : Type} (n c : ℕ) (f : Bool → ℕ → α) : α :=
  Bool.rec (f (!(curveAt n false (Nat.mod c 6)).beq c) (Nat.mod c 6))
    (f (Nat.ble 3 (digit n (49 + 2 * (c - 6)))) (6 + 4 * Nat.mod (digit n (49 + 2 * (c - 6))) 3 +
      Nat.mod (digit n (50 + 2 * (c - 6))) 4)) (Nat.ble 6 c)

theorem baseThen_eq {α : Type} (n c : ℕ) (f : Bool → ℕ → α) :
    baseThen n c f = f (codeBase n c).1 (spot (codeBase n c).2) := by
  unfold baseThen codeBase
  cases Nat.ble 6 c
  · rw [← curveAt_spot]
    rfl
  · rfl

/-- The dart after one of a crossing has the distance `d`. -/
def stepsDown (n : ℕ) (i : Bool) (d P : ℕ) : Bool :=
  Bool.rec (crossThen n i (Nat.div (Nat.sub P 6) 4) (Nat.mod (Nat.sub P 6) 4) fun j Q =>
    (distAt n j Q).beq d) false (Nat.blt P 6)

theorem stepsDown_spot (n : ℕ) (i : Bool) (d : ℕ) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    stepsDown n i d (spot x) = x.elim (fun _ => false) fun z =>
      (codeDist n (codeCross n i z.1 z.2) + 1).beq (d + 1) := by
  rcases x with q | ⟨k, p⟩
  · rw [stepsDown, blt_spot_inl]
    rfl
  · obtain ⟨h₁, h₂, h₃, -⟩ := spot_inr k p
    rw [stepsDown, h₁, h₂, h₃]
    exact (crossThen_eq n i k p _).trans (congrArg (Nat.beq · d) (distAt_spot _ _ _))

/-- The other end of the curve from an end, if it turns back. -/
def turnAt (n : ℕ) (i : Bool) (q : ℕ) : ℕ :=
  numeralThen (curveAt n i q) fun c => List.rec q
    (fun p _ r => Bool.rec r (Bool.rec p r (p.beq q)) ((curveAt n i p).beq c)) [0, 1, 2, 3, 4, 5]

theorem turnAt_eq (n : ℕ) (i : Bool) (q : Fin 6) : turnAt n i q = (codeTurn n i q).val := by
  have hc : ∀ p : Fin 6, curveAt n i p = codeCurve n (i, inl p) := fun p => curveAt_spot n i (inl p)
  have key : ∀ L : List (Fin 6), (List.rec q.val (fun p _ r => Bool.rec r (Bool.rec p r (p.beq q))
      ((curveAt n i p).beq (curveAt n i q))) (L.map Fin.val) : ℕ) =
      ((L.find? fun p => !(p.val.beq q) &&
        (codeCurve n (i, inl p)).beq (codeCurve n (i, inl q))).getD q).val := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.find?_cons, List.map_cons]
      change (Bool.rec _ (Bool.rec _ _ _) _ : ℕ) = _
      rw [ih, hc, hc]
      cases p.val.beq q <;> cases (codeCurve n (i, inl p)).beq (codeCurve n (i, inl q)) <;> rfl
  rw [turnAt, numeralThen_eq]
  exact key [0, 1, 2, 3, 4, 5]

/-! ### The codes -/

/-- The codes of the curves for all pictures of a slide and all directions. -/
def slideCodes : List ℕ := [
  0x28333000010002111021122100100000451543215676043210ba1476082395,
  0x1289930000000001312120241210001003025432200055431101098765432ba,
  0xa863934332300400000101111011010098754422566603311069a78b542310,
  0x1a8c99000000000131402212121010000452544210055533210ba9854763210,
  0x68366000000000131402212121010000452544210055533210ba9854763210,
  0x1689c6343323004000001011110110100987544225666033110876ba9542310,
  0xe866c0000000001312120241210001003025432200055431101098765432ba,
  0x1e8ccc000010002111021122100100000451543215676043210ba5076912348,
  0x24333000000001111221221110000000456543210126543210ba1032547698,
  0x1249930000001011112122121010000003625432100655432101098547632ba,
  0xa463934231100401000110101011001098854451176623320089ab76234510,
  0x1a4c99000000000112002301112310020455544511022233200ba9876543210,
  0x64366000000000112002301112310020455544511022233200ba9876543210,
  0x1649c634231100401000110101011001098854451176623320089ab76234510,
  0xe466c0000001011112122121010000003625432100655432101098547632ba,
  0x1e4ccc000000001111221221110000000456543210126543210ba1032547698,
  0x2e333000000000113021242112100000451543215121043210ba1076543298,
  0x12e993000010002111112022100000100302543220776543110129876450ab3,
  0xae63934332300400000101111011010098754422566603311069a78b453210,
  0x1aec99000000000113202421112010000452544210122533210ba9832547610,
  0x6e366000000000113202421112010000452544210122533210ba9832547610,
  0x16e9c6343323004000001011110110100987544225666033110876ba9453210,
  0xee66c00001000211111202210000010030254322077654311030987645b12a,
  0x1eeccc000000000113021242112100000451543215121043210ba1076543298,
  0x933300000011111112212201100000060154321063454321032547698ba10,
  0x109993000000000121010023121203100332553223004440110ba9876543210,
  0x89639332310004100010011100101100998553223776440110ba6789540123,
  0x189c990000001011112122121010000003625432100655432101098547632ba,
  0x493660000001011112122121010000003625432100655432101098547632ba,
  0x1499c6332310004100010011100101100998553223776440110ba6789540123,
  0xc966c000000000121010023121203100332553223004440110ba9876543210,
  0x1c9ccc00000011111112212201100000060154321063454321032547698ba10,
  0x53330000332321001201211110020006765433101245422103789a254b610,
  0x105993000000000321014212111200000332553210034443210ba9854763210,
  0x85639231110004110010101000101010999553311876442200ba8976210543,
  0x185c990000000001232124011110000203225432110255432001098765432ba,
  0x453660000000001232124011110000203225432110255432001098765432ba,
  0x1459c6231110004110010101000101010999553311876442200ba8976034125,
  0xc566c000000000321014212111200000332553210034443210ba9854763210,
  0x1c5ccc00003323210012012111100200067654331012454221062893b547a10,
  0x35333000000000312240121111002000454543310124542210ba9832547610,
  0x135993000033232100012112111200000776553210034443210ab5784963210,
  0xb5639231110004110010101000101010999553311876442200ab9876210543,
  0x1b5c99000000000132421201111000020455543211025543200ba1076543298,
  0x75366000000000132421201111000020455543211025543200ba1076543298,
  0x1759c6231110004110010101000101010999553311876442200ab9876034125,
  0xf566c000033232100012112111200000776553210034443210ab6459783210,
  0x1f5ccc000000000312240121111002000454543310124542210ba9832547610,
  0x1d33300000000021312014211100200010154331012454221032987654ba10,
  0x11d993000000000231012124111200000001553210034443210ba5476983210,
  0x9d639231110004110010101000101010999553311876442200ba9867210543,
  0x19dc99000034232010211201111000020766543211025543200801b6754329a,
  0x5d36600003423201021120111100002076654321102554320019a0675432b8,
  0x15d9c6231110004110010101000101010999553311876442200ba9867034125,
  0xdd66c000000000231012124111200000001553210034443210ba5476983210,
  0x1ddccc00000000021312014211100200010154331012454221032987654ba10,
  0x2b333000000000311042122211100000451543215434043210ba5476983210,
  0x12b99300000000031112402221100010030254322033454311032987654ba10,
  0xab63934332300400000101111011010098754422566603311069a78b543201,
  0x1abc99000011002111202211010010000452544210766533210ba9852734601,
  0x6b366000011002111202211010010000452544210766533210ba9834267501,
  0x16b9c6343323004000001011110110100987544225666033110876ba9543201,
  0xeb66c00000000031112402221100010030254322033454311032987654ba10,
  0x1ebccc000000000311042122211100000451543215434043210ba5476983210,
  0x3f333000000000112000132112132000454543345121012210ba9876543210,
  0x13f99300000011111112212201100000060154321063454321032547698ba10,
  0xbf6393323100041000001111001110008985433456760122106798ab013245,
  0x1bfc99000000001111221221110000000456543210126543210ba1032547698,
  0x7f366000000001111221221110000000456543210126543210ba1032547698,
  0x17f9c63323100041000001111001110008985433456760122106798ab013245,
  0xff66c00000011111112212201100000060154321063454321032547698ba10,
  0x1ffccc000000000112000132112132000454543345121012210ba9876543210]

/-- The codes of the curves from a straight state to a state with the circle. -/
def circleCodes : List ℕ := [
  0x21433300001303210001123111210000067654321512104321060981b54237a,
  0x314993000013032100211013121000100776543220005543110ba6019453278,
  0x294639000003002110001011110110100777544225666033110ba9876452310,
  0x394c9900001403201000110111231002076654451102223320089ab76543210,
  0x25436600001403201000110111231002076654451102223320089ab76543210,
  0x3549c6000003002110001011110110100777544225666033110ba9876452310,
  0x2d466c000013032100211013121000100776543220005543110ba1780453296,
  0x3d4ccc0000130321000112311121000006765432151210432101798a05423b6,
  0x2173330000130321000001111121320006765433451210122106798ab543210,
  0x317993000013032100123011211000100776543220334543110ba6239457810,
  0x297639000003002110001011110110100777544225666033110ba9876453201,
  0x397c9900001403201010132111201000076654421012253321039a27654b801,
  0x257366000014032010101321112010000766544210122533210823b76549a01,
  0x3579c6000003002110001011110110100777544225666033110ba9876453201,
  0x2d766c000013032100123011211000100776543220334543110ba3782459610,
  0x3d7ccc0000130321000001111121320006765433451210122106798ab543210,
  0x21133300001303210003211121110000067654321543404321064985b7a2310,
  0x311993000013032100010011121203100776553223004440110ba6789543210,
  0x291639000003002110001011110110100777544225666033110ba9876542301,
  0x391c9900001403201030111212101000076654421005553321059a476b83201,
  0x251366000014032010301112121010000766544210055533210845b769a3201,
  0x3519c6000003002110001011110110100777544225666033110ba9876542301,
  0x2d166c000013032100010011121203100776553223004440110ba6789543210,
  0x3d1ccc0000130321000321112111000006765432154340432105798a4b62310,
  0x143330000332321001201211110020006765433101245422103798a254b601,
  0x114993000033232100012112111200000776553210034443210ba5784963201,
  0x94639002311003110010101010101010888553311766244200ba9876234510,
  0x194c9900003423201000110111231002076654451102223320089ab76543210,
  0x5436600003423201000110111231002076654451102223320089ab76543210,
  0x1549c6002311003110010101010101010888553311766244200ba9876234510,
  0xd466c000033232100012112111200000776553210034443210ba6459783201,
  0x1d4ccc00003323210012012111100200067654331012454221062983b547a01,
  0x173330000332321000001111121320006765433451210122106798ab543210,
  0x117993000033232100012112111200000776553210034443210ba5784962310,
  0x97639002310003110010101100101010888553311676042240ba9876013245,
  0x197c99000034232010211201111000020766543211025543200801b7654239a,
  0x5736600003423201021120111100002076654321102554320019a0765423b8,
  0x1579c6002310003110010101100101010888553311676042240ba9876013245,
  0xd766c000033232100012112111200000776553210034443210ba6459782310,
  0x1d7ccc0000332321000001111121320006765433451210122106798ab543210,
  0x113330000332321001201211110020006765433101245422103798a245b610,
  0x111993000033232100010011121203100776553223004440110ba6789543210,
  0x91639002310003110010101100101010888553311776440220ba9876540123,
  0x191c99000034232010211201111000020766543211025543200801b7645329a,
  0x5136600003423201021120111100002076654321102554320019a0764532b8,
  0x1519c6002310003110010101100101010888553311776440220ba9876540123,
  0xd166c000033232100010011121203100776553223004440110ba6789543210,
  0x1d1ccc00003323210012012111100200067654331012454221062983b457a10]

/-- All codes. -/
abbrev curveCodes : List ℕ := slideCodes ++ circleCodes

set_option maxRecDepth 10000

theorem codeStart_eq : ∀ n ∈ curveCodes, ∀ k p, codeStart n k p =
    triangleStart (codeDirection n 0) (codeDirection n 1) (codeDirection n 2) (inr ⟨k, p⟩) := by
  have h : ∀ n ∈ curveCodes, (boolThen (codeDirection n 0) fun a => boolThen (codeDirection n 1)
      fun b => boolThen (codeDirection n 2) fun c =>
        decide (∀ k p, codeStart n k p = triangleStart a b c (inr ⟨k, p⟩))) = true := by
    decide +kernel
  simpa only [boolThen_eq, decide_eq_true_eq] using h

theorem codeMarked_eq : ∀ n ∈ curveCodes, ∀ i k, codeMarked n i k =
    isAgainst (codeDirection n 0) (codeDirection n 1) (codeDirection n 2) (codeState n i) k := by
  have h : ∀ n ∈ curveCodes, (boolThen (codeDirection n 0) fun a => boolThen (codeDirection n 1)
      fun b => boolThen (codeDirection n 2) fun c => decide (∀ i k, codeMarked n i k =
        boolThen (codeState n i k) fun v => isAgainst a b c (fun _ => v) k)) = true := by
    decide +kernel
  simp only [boolThen_eq, decide_eq_true_eq] at h
  exact h

theorem codeMate_codeMate : ∀ n ∈ curveCodes, ∀ i k t, codeMarked n i k = true →
    let m := codeMate n (i, k, t)
    codeMarked n m.1 m.2.1 = true ∧ codeMate n m = (i, k, t) ∧ (m.1 ^^ m.2.2) = !(i ^^ t) := by
  decide +kernel

/-- The strand from the dart of a mark reaches the mark at the other end of the seam. -/
def reachCheck (n : ℕ) (i : Bool) (k : ℕ) (t s : Bool) : Bool :=
  numeralThen (Nat.add (Bool.rec 0 6 i) (Nat.mul 2 k)) fun m => Bool.rec
    (numeralThen (digit n (Nat.add m t.toNat)) fun j =>
      numeralThen (Nat.mod (Nat.div j 2) 3) fun l =>
        numeralThen (dartAt n k t s) (reachesAt n (Nat.ble 6 j) l (bit j 0) 18 i)) true
    ((digit n m).beq m)

theorem codeReaches_codeMate : ∀ n ∈ curveCodes, ∀ i k t, codeMarked n i k = true →
    ∀ s, codeReaches n (codeMate n (i, k, t)) 18 (markDart n (i, k, t) s) = true := by
  have h : ∀ n ∈ curveCodes, ∀ i, ∀ k < 3, ∀ t s, reachCheck n i k t s = true := by
    decide +kernel
  intro n hn i k t hm s
  have hr := h n hn i k k.2 t s
  have e : Nat.add (Bool.rec 0 6 i) (Nat.mul 2 k) = 6 * i.toNat + 2 * k := by cases i <;> rfl
  rw [codeMarked, Bool.not_eq_true'] at hm
  simp only [reachCheck, numeralThen_eq, e, hm] at hr
  exact (reachesAt_spot n (codeMate n (i, k, t)) 18 i (markDart n (i, k, t) s).2).symm.trans hr

theorem codeCurve_codeCross : ∀ n ∈ curveCodes, ∀ i k p,
    codeCurve n (codeCross n i k p) = codeCurve n (i, inr ⟨k, p⟩) := by
  have h : ∀ n ∈ curveCodes, ∀ i, ∀ k < 3, ∀ p < 4, (crossThen n i k p fun j P =>
      (curveAt n j P).beq (curveAt n i (Nat.add (Nat.add 6 (Nat.mul 4 k)) p))) = true := by
    decide +kernel
  intro n hn i k p
  have := h n hn i k k.2 p p.2
  rw [crossThen_eq, curveAt_spot] at this
  exact (Nat.eq_of_beq_eq_true this).trans (curveAt_spot n i (inr ⟨k, p⟩))

/-- The ends of curves are paired. -/
def turnCheck (n : ℕ) (i : Bool) (q : ℕ) : Bool :=
  numeralThen (turnAt n i q) fun t => numeralThen (curveAt n i q) fun c =>
    (turnAt n i t).beq q && t.beq q == (turnAt n (!i) q).beq q &&
      Bool.rec ((curveAt n i t).beq c) ((curveAt n (!i) q).beq c) (t.beq q) && (c.beq q || c.beq t)

theorem codeTurn_codeTurn : ∀ n ∈ curveCodes, ∀ i q, let t := codeTurn n i q
    codeTurn n i t = q ∧ (t = q ↔ codeTurn n (!i) q = q) ∧
      (if t = q then codeCurve n (!i, inl q) = codeCurve n (i, inl q) else
        codeCurve n (i, inl t) = codeCurve n (i, inl q)) ∧
      (codeCurve n (i, inl q) = q ∨ codeCurve n (i, inl q) = t) := by
  have h : ∀ n ∈ curveCodes, ∀ i, ∀ q < 6, turnCheck n i q = true := by
    decide +kernel
  intro n hn i q
  have hq := h n hn i q q.2
  have hc : ∀ i (p : Fin 6), curveAt n i p = codeCurve n (i, inl p) :=
    fun i p => curveAt_spot n i (inl p)
  simp only [turnCheck, numeralThen_eq, turnAt_eq, hc, Bool.and_eq_true, Bool.or_eq_true,
    Nat.beq_eq, beq_iff_eq, Bool.eq_iff_iff (b := Nat.beq _ _), Fin.val_inj] at hq
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hq
  refine ⟨h₁, h₂, ?_, h₄⟩
  by_cases ht : codeTurn n i q = q
  · rw [if_pos ht]
    rw [show (codeTurn n i q).val.beq q = true by rw [ht]; exact Nat.beq_refl _] at h₃
    exact Nat.eq_of_beq_eq_true h₃
  · rw [if_neg ht]
    rw [show (codeTurn n i q).val.beq q = false from
      Bool.eq_false_iff.2 fun e => ht (Fin.ext (Nat.eq_of_beq_eq_true e))] at h₃
    exact Nat.eq_of_beq_eq_true h₃

/-- An arc is the base of its curve, or the next arc on one of its sides is nearer to the base. -/
def distCheck (n : ℕ) (i : Bool) (P : ℕ) : Bool :=
  numeralThen (curveAt n i P) fun c => numeralThen (distAt n i P) fun d =>
    numeralThen (acrossAt (codeSide n i) P) fun Q => Nat.blt c (Nat.add 6 (digit n 48)) &&
      Nat.rec (baseThen n c fun j R => j == i && (R.beq P || R.beq Q))
        (fun d _ => stepsDown n i d P || stepsDown n i d Q) d

theorem codeDist_eq : ∀ n ∈ curveCodes, ∀ i x, codeCurve n (i, x) < 6 + digit n 48 ∧
    let y := (sideArcs (codeSide n i)).pair x
    if codeDist n (i, x) = 0 then
      codeBase n (codeCurve n (i, x)) = (i, x) ∨ codeBase n (codeCurve n (i, x)) = (i, y)
    else (x.elim (fun _ => false) fun z =>
        (codeDist n (codeCross n i z.1 z.2) + 1).beq (codeDist n (i, x))) ||
      (y.elim (fun _ => false) fun z =>
        (codeDist n (codeCross n i z.1 z.2) + 1).beq (codeDist n (i, x))) := by
  have h : ∀ n ∈ curveCodes, ∀ i, ∀ P < 18, distCheck n i P = true := by
    decide +kernel
  intro n hn i x
  have hx := h n hn i (spot x) (by revert x; decide)
  simp only [distCheck, numeralThen_eq, curveAt_spot, distAt_spot, acrossAt_spot, baseThen_eq,
    Bool.and_eq_true, Nat.blt_eq] at hx
  refine ⟨hx.1, ?_⟩
  replace hx := hx.2
  generalize codeDist n (i, x) = d at hx ⊢
  cases d with
  | zero =>
    change (_ && (_ || _)) = true at hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.beq_eq] at hx
    exact hx.2.imp (fun e => Prod.ext hx.1 (spot_injective _ _ e))
      fun e => Prod.ext hx.1 (spot_injective _ _ e)
  | succ d =>
    change (stepsDown n i d _ || stepsDown n i d _) = true at hx
    rw [if_neg d.succ_ne_zero]
    simpa only [stepsDown_spot] using hx

theorem codeCurve_codeClosed : ∀ n ∈ curveCodes, ∀ j < digit n 48,
    codeCurve n (codeClosed n j) = 6 + j := by
  decide +kernel

/-- The number of ends of curves and of sides of closed ones, with twice the number of crossings
smoothed against the directions. -/
def codeCounts (n : ℕ) : ℕ × ℕ :=
  (2 * ((Finset.univ.filter fun k => codeMarked n false k = true).card +
      (Finset.univ.filter fun k => codeMarked n true k = true).card),
    (Finset.univ.filter fun q => codeTurn n false q = q).card + 2 * digit n 48)

theorem codeSide_eq : ∀ n ∈ slideCodes, codeSide n true = true := by
  decide +kernel

theorem codeCounts_le : ∀ n ∈ slideCodes, (∀ q, codeTurn n true q = codeTurn n false q) ∧
    (codeCounts n).1 ≤ (codeCounts n).2 := by
  decide +kernel

theorem codeCounts_le_or : ∀ n ∈ circleCodes, (∀ q, codeTurn n true q = codeTurn n false q) ∧
      (codeCounts n).1 ≤ (codeCounts n).2 ∨
    IsSaddle (codeTurn n false) (codeTurn n true) ∧ IsSaddle (codeTurn n true) (codeTurn n false) ∧
      (codeCounts n).1 + 2 ≤ (codeCounts n).2 := by
  decide +kernel

/-- Any two states of the two triangles, the odd strands over, that show one picture have a
code. -/
theorem exists_mem_slideCodes : ∀ u u' : Fin 3 → Bool,
    (∀ q, (triModelL u).pair q = (triModelR u').pair q) → Fintype.card (triModelL u).Loop = 0 →
      Fintype.card (triModelR u').Loop = 0 → ∀ a b c, ∃ n ∈ slideCodes,
        (codeDirection n 0 = a ∧ codeDirection n 1 = b ∧ codeDirection n 2 = c) ∧
          ∀ k, codeState n false k = u k ∧ codeState n true k = u' k := by
  decide +kernel

/-- The states of two triangles, the odd strands over, at the straight state before the move and
the state with the circle before or after it. -/
def circleSides (h : Equiv.Perm (Fin 3)) (i j : Bool) : Fin 3 → Bool :=
  cond j (cond i ((TangleDiagram.triangle' h).overState (triangleCircle (heights h)))
      ((TangleDiagram.triangle h).overState (triangleCircle (heights h))))
    ((TangleDiagram.triangle h).overState (straightState h))

/-- The straight state and the state with the circle have a code, on either side of the move. -/
theorem exists_mem_circleCodes : ∀ h i a b c, ∃ n ∈ circleCodes, codeSide n true = i ∧
    (codeDirection n 0 = a ∧ codeDirection n 1 = b ∧ codeDirection n 2 = c) ∧
      ∀ j k, codeState n j k = circleSides h i j k := by
  decide +kernel

end FurtherTheory.TriangleCode
