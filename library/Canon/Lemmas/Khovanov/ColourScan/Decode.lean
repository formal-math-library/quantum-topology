/-
Stages and steps of a scan written as numbers.
-/
import Canon.Lemmas.Khovanov.ColourScan.Step

/-!
# Stages and steps written as numbers

A list of digits to the base `128` is written as numbers with `48` digits each, from the lowest,
and read as one number.  The numbers of a generator of a stage are the pairs of its transpositions
after those common to the stage and its entries; an entry has its index with the power of `64` of
its coefficients, the chains of points of its saddles, and its monomials with coefficients shifted
by `64`.  The readers are written with the eliminators, which the kernel evaluates fastest.

* `KhovanovB.ColourScan.readStage`: a stage.
* `KhovanovB.ColourScan.readKept`, `KhovanovB.ColourScan.readPivot`: parts of a step.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle

variable {β : Type}

/-- Numbers of `48` digits as one number. -/
def joinNums (ns : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun n _ ih => Nat.add n (Nat.shiftLeft ih 336)) ns

/-- The digits to the base `128` of a number, from the lowest. -/
def digits (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih A => force (Nat.mod A 128) fun d => force (Nat.div A 128) fun A' =>
      List.rec (motive := fun _ => List ℕ) [d] (fun x r _ => d :: x :: r) (ih A')) k

/-- Hand a counted list and the others to a continuation. -/
def readCounted (A : ℕ) (c : List ℕ → ℕ → β) : β :=
  Nat.rec (motive := fun _ => β) (force (Nat.div A 128) fun A' => c [] A')
    (fun k _ => force (Nat.mul 7 (Nat.add k 2)) fun w =>
      force (Nat.div (Nat.mod A (Nat.shiftLeft 1 w)) 128) fun D =>
        force (Nat.shiftRight A w) fun A' => c (digits (Nat.succ k) D) A')
    (Nat.mod A 128)

/-- Consecutive pairs of a list, before another list. -/
def chainPairs (l : List ℕ) (f : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) f
    (fun a r ih => List.rec (motive := fun _ => List (ℕ × ℕ)) f (fun b _ _ => (a, b) :: ih) r) l

/-- Every two entries of a list as a pair. -/
def twoByTwo (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => Option ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun a _ ih prev => Option.rec (ih (some a)) (fun p => (p, a) :: ih none) prev) l none

/-- Hand the saddles of a number of chains and the other digits to a continuation. -/
def readSaddles (k : ℕ) : ℕ → (List (ℕ × ℕ) → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (ℕ × ℕ) → ℕ → β) → β) (fun A c => c [] A)
    (fun _ ih A c => readCounted A fun l A' => ih A' fun f A'' => c (chainPairs l f) A'') k

/-- An integer shifted by `64`, times a power of `64`. -/
def readScaled (p d : ℕ) : ℤ :=
  force (Nat.pow 64 p) fun m =>
    Bool.rec (force (Nat.mul m (Nat.sub 64 d)) fun a => Int.neg (Int.ofNat a))
      (force (Nat.mul m (Nat.sub d 64)) Int.ofNat) (Nat.ble 64 d)

/-- Hand a number of monomials with coefficients and the other digits to a continuation. -/
def readMonomials (p k : ℕ) : ℕ → (List (ℤ × List ℕ) → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (ℤ × List ℕ) → ℕ → β) → β) (fun A c => c [] A)
    (fun _ ih A c => force (Nat.mod A 128) fun d => readCounted (Nat.div A 128) fun S A₂ =>
      ih A₂ fun ts A₃ => c ((readScaled p d, S) :: ts) A₃) k

/-- A number of entries, each with its index and the power of `64` in one number. -/
def readEntriesFrom (k : ℕ) : ℕ → List (ℕ × Coefficient) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × Coefficient)) (fun _ => [])
    (fun _ ih A => force (Nat.mod A 4096) fun j => force (Nat.mod (Nat.div A 4096) 4) fun p =>
      force (Nat.mod (Nat.div A 16384) 128) fun k => readSaddles k (Nat.div A 2097152) fun f A₄ =>
        force (Nat.mod A₄ 128) fun m => readMonomials p m (Nat.div A₄ 128) fun ts A₆ =>
          (j, ⟨f, ts⟩) :: ih A₆) k

/-- A counted list of entries. -/
def readEntries (ns : List ℕ) : List (ℕ × Coefficient) :=
  force (joinNums ns) fun A => readEntriesFrom (Nat.mod A 16384) (Nat.div A 16384)

/-- A counted list of pairs of points. -/
def readPairs (ns : List ℕ) : List (ℕ × ℕ) :=
  readCounted (joinNums ns) fun t _ => twoByTwo t

/-- A generator with numbers for its transpositions and for its entries, a height and a degree
shifted by `128`. -/
def readGen (moves : List ℕ) (height deg : ℕ) (out : List ℕ) : Gen :=
  ⟨readPairs moves, height, Int.subNatNat deg 128, readEntries out⟩

/-- A stage with common moves and stored generators. -/
noncomputable def readStage (pos size : ℕ) (delta : ℤ) (dead : List ℕ) (base : List (ℕ × ℕ))
    (store : Store Gen) : Stage where
  pos := pos
  size := size
  delta := delta
  dead := dead
  gen g := Gen.rec (fun moves height deg out => ⟨cat base moves, height, deg, out⟩) (store.get g)

/-- A kept slot. -/
def readKept (slot : ℕ) (scale : ℤ) (into : List ℕ) : Kept := ⟨slot, scale, readEntries into⟩

/-- A pivot, with the scalar at its target put into its boundary. -/
def readPivot (src tgt : ℕ) (srcScale scalar : ℤ) (corr image : List ℕ) : Pivot :=
  ⟨src, tgt, srcScale, scalar, readEntries corr,
    (tgt, scalarCoefficient scalar) :: readEntries image⟩

/-- A part of a slot written as three times its index plus its kind. -/
def readRole (m : ℕ) : Role :=
  force (Nat.div m 3) fun q => force (Nat.mod m 3) fun r =>
    Bool.rec (Bool.rec (Role.target q) (Role.source q) (Nat.beq r 1)) (Role.keep q) (Nat.beq r 0)

/-- An origin of a slot written as sixteen times the row plus the number there. -/
def readOrigin (m : ℕ) : ℕ × ℕ := (Nat.div m 16, Nat.mod m 16)

end ColourScan

end KhovanovB
