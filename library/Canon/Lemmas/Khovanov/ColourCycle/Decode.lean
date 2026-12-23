/-
Generators of reduced complexes written as numbers.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Piece

/-!
# Generators written as numbers

A generator is written with its height, its degree shifted by `128`, and three lists of numbers
holding digits to the base `128`, `48` in each number, from the lowest: the pairs of its table,
the entries of its expansion and those of its boundary.  An entry has the chains of points of
its saddles and its monomials, whose coefficients are shifted by `64`.

* `KhovanovB.ColourCycle.readGenerator`: the generator of a list of numbers.
-/

namespace KhovanovB

namespace ColourCycle

/-- The lowest digits of a number to the base `128`, before another list. -/
def digitsOnto : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, n, acc => force (n % 128) fun d => force (n / 128) fun m => d :: digitsOnto k m acc

/-- The digits of several numbers, `48` from each.  Short numbers keep the kernel fast. -/
def digits128 (ns : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun n _ ih => digitsOnto 48 n ih) ns

variable {β : Type}

/-- Hand the first entries of a list and the rest to a continuation. -/
def takeWith : ℕ → List ℕ → (List ℕ → List ℕ → β) → β
  | k + 1, d :: r, c => takeWith k r fun l r' => c (d :: l) r'
  | _, r, c => c [] r

/-- Hand a counted list and the rest to a continuation. -/
def readList : List ℕ → (List ℕ → List ℕ → β) → β
  | [], c => c [] []
  | k :: r, c => takeWith k r c

/-- Consecutive pairs of a list, before another list. -/
def consecutive : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | a :: b :: l, f => (a, b) :: consecutive (b :: l) f
  | _, f => f

/-- Every two digits of a list as a pair. -/
def pairUp : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: pairUp l
  | _ => []

/-- The saddles of a number of chains. -/
def readChains : ℕ → List ℕ → (List (ℕ × ℕ) → List ℕ → β) → β
  | 0, r, c => c [] r
  | k + 1, r, c => readList r fun l r₁ => readChains k r₁ fun f r₂ => c (consecutive l f) r₂

/-- An integer shifted by `64`. -/
def readInt (d : ℕ) : ℤ :=
  Bool.rec (force (Nat.sub 63 d) Int.negSucc) (force (Nat.sub d 64) Int.ofNat) (Nat.ble 64 d)

/-- A number of monomials with coefficients. -/
def readTerms : ℕ → List ℕ → (List (ℤ × List ℕ) → List ℕ → β) → β
  | k + 1, d :: r, c =>
    readList r fun S r₁ => readTerms k r₁ fun ts r₂ => c ((readInt d, S) :: ts) r₂
  | _, r, c => c [] r

/-- A coefficient. -/
def readCoefficient : List ℕ → (Coefficient → List ℕ → β) → β
  | k :: r, c => readChains k r fun f r₁ =>
    match r₁ with
    | m :: r₂ => readTerms m r₂ fun ts r₃ => c ⟨f, ts⟩ r₃
    | [] => c ⟨f, []⟩ []
  | [], c => c ⟨[], []⟩ []

/-- A number of entries of an expansion. -/
def readExpansion : ℕ → List ℕ → (List (ℕ × ℕ × Coefficient) → List ℕ → β) → β
  | k + 1, a :: a' :: b :: b' :: r, c =>
    force (a + 128 * a') fun i => force (b + 128 * b') fun j =>
      readCoefficient r fun E r₁ => readExpansion k r₁ fun es r₂ => c ((i, j, E) :: es) r₂
  | _, r, c => c [] r

/-- A number of entries of a boundary. -/
def readBoundary : ℕ → List ℕ → (List (ℕ × Coefficient) → List ℕ → β) → β
  | k + 1, a :: a' :: r, c =>
    force (a + 128 * a') fun i =>
      readCoefficient r fun E r₁ => readBoundary k r₁ fun es r₂ => c ((i, E) :: es) r₂
  | _, r, c => c [] r

/-- The counted entries of an expansion. -/
def readInc : List ℕ → List (ℕ × ℕ × Coefficient)
  | i :: i' :: r => readExpansion (i + 128 * i') r fun es _ => es
  | _ => []

/-- The counted entries of a boundary. -/
def readBd : List ℕ → List (ℕ × Coefficient)
  | i :: i' :: r => readBoundary (i + 128 * i') r fun es _ => es
  | _ => []

/-- The generator with a height, a shifted degree, and numbers for the table, for the expansion
and for the boundary.  Each part is read only when it is used. -/
def readGenerator (tab : List ℕ) (o q : ℕ) (inc bd : List ℕ) : Generator :=
  ⟨readList (digits128 tab) fun t _ => pairUp t, o, (q : ℤ) - 128, readInc (digits128 inc),
    readBd (digits128 bd)⟩

end ColourCycle

end KhovanovB
