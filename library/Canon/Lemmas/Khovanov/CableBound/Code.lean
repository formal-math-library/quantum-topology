/-
Diagrams in Morse position as words, read into crossings with named arcs.
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Nat.Bits

/-!
# Words of diagrams in Morse position

A diagram in Morse position is a word of pieces read from the top: a crossing of two
neighbouring strands, a new pair of neighbouring strands, or two neighbouring strands joined.
The strands in even places run downwards and those in odd places upwards, so at every crossing
the arcs that enter it are opposite.  A reading names the arcs: the word, the names at the top,
the names given along the way and the crossings met determine the names at the bottom.

## Main definitions and results

* `KhovanovB.PlatWord.Piece`: the pieces `cross`, `peak` and `valley`.
* `KhovanovB.PlatWord.Reads`: readings, with `Reads.map`, `Reads.unique`, `reads_append`.
* `KhovanovB.PlatWord.reads_shift`: readings of a word moved to the right.
-/

namespace KhovanovB

namespace PlatWord

/-- The pieces of a diagram in Morse position, each at a place counted from the left. -/
inductive Piece
  /-- Two neighbouring strands cross; the flag says whether the smoothing `0` is vertical. -/
  | cross (i : ℕ) (v : Bool)
  /-- A new pair of neighbouring strands. -/
  | peak (i : ℕ)
  /-- Two neighbouring strands are joined. -/
  | valley (i : ℕ)
  deriving DecidableEq

/-- The place of a piece moved to the right. -/
def Piece.shift (k : ℕ) : Piece → Piece
  | .cross i v => .cross (k + i) v
  | .peak i => .peak (k + i)
  | .valley i => .valley (k + i)

theorem Piece.shift_zero : ∀ p : Piece, p.shift 0 = p
  | .cross i v => by simp [Piece.shift]
  | .peak i => by simp [Piece.shift]
  | .valley i => by simp [Piece.shift]

theorem Piece.shift_shift (j k : ℕ) : ∀ p : Piece, (p.shift k).shift j = p.shift (j + k)
  | .cross i v => by simp [Piece.shift, Nat.add_assoc]
  | .peak i => by simp [Piece.shift, Nat.add_assoc]
  | .valley i => by simp [Piece.shift, Nat.add_assoc]

variable {α β : Type*}

/-- A crossing with named arcs: the two arcs that enter it, each with its successor in the
smoothing `0`. -/
abbrev Quad (α : Type*) : Type _ := Sym2 (α × α)

/-- Renaming the arcs of a crossing. -/
def Quad.map (f : α → β) : Quad α → Quad β := Sym2.map (Prod.map f f)

@[simp]
theorem Quad.map_mk (f : α → β) (e e' : α × α) :
    Quad.map f s(e, e') = s(Prod.map f f e, Prod.map f f e') :=
  rfl

/-- The crossing of the strands `a`, `b` that leave below as `c`, `d`; `o` says whether the left
strand is in an odd place, `v` whether the smoothing `0` is vertical. -/
def quadOf (o v : Bool) (a b c d : α) : Quad α :=
  bif o then (bif v then s((b, d), (c, a)) else s((b, a), (c, d)))
  else (bif v then s((a, c), (d, b)) else s((a, b), (d, c)))

theorem map_quadOf (f : α → β) (o v : Bool) (a b c d : α) :
    Quad.map f (quadOf o v a b c d) = quadOf o v (f a) (f b) (f c) (f d) := by
  cases o <;> cases v <;> rfl

/-- One piece read at the top names `l`: the new names, the crossings and the bottom names. -/
def Step : Bool → Piece → List α → List α → Multiset (Quad α) → List α → Prop
  | o, .cross 0 v, l, N, C, m =>
    ∃ a b c d B, l = a :: b :: B ∧ N = [c, d] ∧ C = {quadOf o v a b c d} ∧ m = c :: d :: B
  | _, .peak 0, l, N, C, m => ∃ x, N = [x] ∧ C = 0 ∧ m = x :: x :: l
  | _, .valley 0, l, N, C, m => ∃ x, N = [] ∧ C = 0 ∧ l = x :: x :: m
  | o, .cross (i + 1) v, l, N, C, m =>
    ∃ a l' m', l = a :: l' ∧ m = a :: m' ∧ Step (!o) (.cross i v) l' N C m'
  | o, .peak (i + 1), l, N, C, m =>
    ∃ a l' m', l = a :: l' ∧ m = a :: m' ∧ Step (!o) (.peak i) l' N C m'
  | o, .valley (i + 1), l, N, C, m =>
    ∃ a l' m', l = a :: l' ∧ m = a :: m' ∧ Step (!o) (.valley i) l' N C m'

/-- A piece moved one place to the right leaves the first strand alone. -/
theorem step_succ (o : Bool) (p : Piece) (l N : List α) (C : Multiset (Quad α)) (m : List α) :
    Step o (p.shift 1) l N C m ↔
      ∃ a l' m', l = a :: l' ∧ m = a :: m' ∧ Step (!o) p l' N C m' := by
  cases p <;> simp only [Piece.shift, Nat.add_comm 1] <;> simp only [Step]

/-- Every piece is a piece in the leftmost place or a piece moved one place to the right. -/
theorem Piece.induction {P : Piece → Prop} (cross : ∀ v, P (.cross 0 v)) (peak : P (.peak 0))
    (valley : P (.valley 0)) (succ : ∀ p : Piece, P p → P (p.shift 1)) : ∀ p, P p := by
  have h : ∀ i, (∀ v, P (.cross i v)) ∧ P (.peak i) ∧ P (.valley i) := by
    intro i
    induction i with
    | zero => exact ⟨cross, peak, valley⟩
    | succ i ih =>
      exact ⟨fun v => by simpa [Piece.shift, Nat.add_comm] using succ _ (ih.1 v),
        by simpa [Piece.shift, Nat.add_comm] using succ _ ih.2.1,
        by simpa [Piece.shift, Nat.add_comm] using succ _ ih.2.2⟩
  intro p
  cases p with
  | cross i v => exact (h i).1 v
  | peak i => exact (h i).2.1
  | valley i => exact (h i).2.2

@[simp]
theorem step_cross_zero {o v : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Step o (.cross 0 v) l N C m ↔ ∃ a b c d B,
      l = a :: b :: B ∧ N = [c, d] ∧ C = {quadOf o v a b c d} ∧ m = c :: d :: B := by
  rw [Step]

@[simp]
theorem step_peak_zero {o : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Step o (.peak 0) l N C m ↔ ∃ x, N = [x] ∧ C = 0 ∧ m = x :: x :: l := by
  rw [Step]

@[simp]
theorem step_valley_zero {o : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Step o (.valley 0) l N C m ↔ ∃ x, N = [] ∧ C = 0 ∧ l = x :: x :: m := by
  rw [Step]

/-- Readings of a word from the top names `l` to the bottom names `m`. -/
def Reads : Bool → List Piece → List α → List α → Multiset (Quad α) → List α → Prop
  | _, [], l, N, C, m => N = [] ∧ C = 0 ∧ l = m
  | o, p :: w, l, N, C, m =>
    ∃ N₁ C₁ k N₂ C₂, Step o p l N₁ C₁ k ∧ Reads o w k N₂ C₂ m ∧ N = N₁ ++ N₂ ∧ C = C₁ + C₂

@[simp]
theorem reads_nil {o : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [] l N C m ↔ N = [] ∧ C = 0 ∧ l = m :=
  Iff.rfl

theorem reads_singleton {o : Bool} {p : Piece} {l N : List α} {C : Multiset (Quad α)}
    {m : List α} : Reads o [p] l N C m ↔ Step o p l N C m := by
  constructor
  · rintro ⟨N₁, C₁, k, N₂, C₂, h, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    simpa using h
  · exact fun h => ⟨N, C, m, [], 0, h, ⟨rfl, rfl, rfl⟩, (List.append_nil N).symm,
      (add_zero C).symm⟩

/-- A reading of a composed word is composed of readings. -/
theorem reads_append {o : Bool} {w w' : List Piece} :
    ∀ {l N : List α} {C : Multiset (Quad α)} {m : List α},
      Reads o (w ++ w') l N C m ↔
        ∃ N₁ C₁ k N₂ C₂, Reads o w l N₁ C₁ k ∧ Reads o w' k N₂ C₂ m ∧
          N = N₁ ++ N₂ ∧ C = C₁ + C₂ := by
  induction w with
  | nil =>
    intro l N C m
    constructor
    · exact fun h => ⟨[], 0, l, N, C, ⟨rfl, rfl, rfl⟩, h, rfl, (zero_add C).symm⟩
    · rintro ⟨N₁, C₁, k, N₂, C₂, ⟨rfl, rfl, rfl⟩, h, rfl, rfl⟩
      simpa using h
  | cons p w ih =>
    intro l N C m
    constructor
    · rintro ⟨N₁, C₁, k, N₂, C₂, hp, hw, rfl, rfl⟩
      obtain ⟨N₃, C₃, k', N₄, C₄, h3, h4, rfl, rfl⟩ := ih.1 hw
      exact ⟨N₁ ++ N₃, C₁ + C₃, k', N₄, C₄, ⟨N₁, C₁, k, N₃, C₃, hp, h3, rfl, rfl⟩, h4,
        (List.append_assoc ..).symm, (add_assoc ..).symm⟩
    · rintro ⟨N', C', k', N₄, C₄, ⟨N₁, C₁, k, N₃, C₃, hp, h3, rfl, rfl⟩, h4, rfl, rfl⟩
      exact ⟨N₁, C₁, k, N₃ ++ N₄, C₃ + C₄, hp, ih.2 ⟨N₃, C₃, k', N₄, C₄, h3, h4, rfl, rfl⟩,
        List.append_assoc .., add_assoc ..⟩

/-- Renaming a reading of a piece. -/
theorem Step.map (f : α → β) {o : Bool} {p : Piece} {l N : List α} {C : Multiset (Quad α)}
    {m : List α} (h : Step o p l N C m) :
    Step o p (l.map f) (N.map f) (C.map (Quad.map f)) (m.map f) := by
  induction p using Piece.induction generalizing o l m with
  | cross v =>
    obtain ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 h
    exact step_cross_zero.2 ⟨f a, f b, f c, f d, B.map f, rfl, rfl, by simp [map_quadOf], rfl⟩
  | peak =>
    obtain ⟨x, rfl, rfl, rfl⟩ := step_peak_zero.1 h
    exact step_peak_zero.2 ⟨f x, rfl, rfl, rfl⟩
  | valley =>
    obtain ⟨x, rfl, rfl, rfl⟩ := step_valley_zero.1 h
    exact step_valley_zero.2 ⟨f x, rfl, rfl, rfl⟩
  | succ p ih =>
    obtain ⟨a, l', m', rfl, rfl, hs⟩ := (step_succ ..).1 h
    exact (step_succ ..).2 ⟨f a, l'.map f, m'.map f, rfl, rfl, ih hs⟩

/-- Renaming a reading. -/
theorem Reads.map (f : α → β) {o : Bool} {w : List Piece} : ∀ {l N : List α}
    {C : Multiset (Quad α)} {m : List α}, Reads o w l N C m →
      Reads o w (l.map f) (N.map f) (C.map (Quad.map f)) (m.map f) := by
  induction w with
  | nil => rintro l N C m ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | cons p w ih =>
    rintro l N C m ⟨N₁, C₁, k, N₂, C₂, hp, hw, rfl, rfl⟩
    exact ⟨_, _, _, _, _, hp.map f, ih hw, List.map_append, Multiset.map_add ..⟩

/-- The new names of a piece are as many in every reading from as many strands, and so are the
strands below it. -/
theorem Step.lengths {o : Bool} {p : Piece} {l N : List α} {C : Multiset (Quad α)}
    {m : List α} {l' N' : List β} {C' : Multiset (Quad β)} {m' : List β}
    (h : Step o p l N C m) (h' : Step o p l' N' C' m') (hl : l.length = l'.length) :
    N.length = N'.length ∧ m.length = m'.length := by
  induction p using Piece.induction generalizing o l m l' m' with
  | cross v =>
    obtain ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 h
    obtain ⟨a', b', c', d', B', rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 h'
    simpa using hl
  | peak =>
    obtain ⟨x, rfl, rfl, rfl⟩ := step_peak_zero.1 h
    obtain ⟨x', rfl, rfl, rfl⟩ := step_peak_zero.1 h'
    simpa using hl
  | valley =>
    obtain ⟨x, rfl, rfl, rfl⟩ := step_valley_zero.1 h
    obtain ⟨x', rfl, rfl, rfl⟩ := step_valley_zero.1 h'
    simpa using hl
  | succ p ih =>
    obtain ⟨a, l₁, m₁, rfl, rfl, hs⟩ := (step_succ ..).1 h
    obtain ⟨a', l₂, m₂, rfl, rfl, hs'⟩ := (step_succ ..).1 h'
    simpa using ih hs hs' (by simpa using hl)

/-- The names at the top and the new names determine the crossings and the names below. -/
theorem Step.unique {o : Bool} {p : Piece} {l N : List α} {C C' : Multiset (Quad α)}
    {m m' : List α} (h : Step o p l N C m) (h' : Step o p l N C' m') : C = C' ∧ m = m' := by
  induction p using Piece.induction generalizing o l m m' with
  | cross v =>
    obtain ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 h
    obtain ⟨a', b', c', d', B', h1, h2, rfl, rfl⟩ := step_cross_zero.1 h'
    simp only [List.cons.injEq, and_true] at h1 h2
    simp [h1, h2]
  | peak =>
    obtain ⟨x, rfl, rfl, rfl⟩ := step_peak_zero.1 h
    obtain ⟨x', h1, rfl, rfl⟩ := step_peak_zero.1 h'
    simp only [List.cons.injEq, and_true] at h1
    simp [h1]
  | valley =>
    obtain ⟨x, rfl, rfl, rfl⟩ := step_valley_zero.1 h
    obtain ⟨x', -, rfl, h1⟩ := step_valley_zero.1 h'
    simp only [List.cons.injEq] at h1
    simp [h1.2.2]
  | succ p ih =>
    obtain ⟨a, l₁, m₁, rfl, rfl, hs⟩ := (step_succ ..).1 h
    obtain ⟨a', l₂, m₂, h1, rfl, hs'⟩ := (step_succ ..).1 h'
    simp only [List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := ih hs hs'
    exact ⟨rfl, rfl⟩

/-- The new names and the bottom names are as many in all readings. -/
theorem Reads.lengths {o : Bool} {w : List Piece} : ∀ {l N : List α} {C : Multiset (Quad α)}
    {m : List α} {l' N' : List β} {C' : Multiset (Quad β)} {m' : List β},
      Reads o w l N C m → Reads o w l' N' C' m' → l.length = l'.length →
        N.length = N'.length ∧ m.length = m'.length := by
  induction w with
  | nil =>
    rintro l N C m l' N' C' m' ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ h
    exact ⟨rfl, h⟩
  | cons p w ih =>
    rintro l N C m l' N' C' m' ⟨N₁, C₁, k, N₂, C₂, hp, hw, rfl, rfl⟩
      ⟨N₁', C₁', k', N₂', C₂', hp', hw', rfl, rfl⟩ h
    obtain ⟨e1, e2⟩ := hp.lengths hp' h
    obtain ⟨e3, e4⟩ := ih hw hw' e2
    exact ⟨by simp [e1, e3], e4⟩

/-- The names at the top and the new names determine a reading. -/
theorem Reads.unique {o : Bool} {w : List Piece} : ∀ {l N : List α} {C C' : Multiset (Quad α)}
    {m m' : List α}, Reads o w l N C m → Reads o w l N C' m' → C = C' ∧ m = m' := by
  induction w with
  | nil => rintro l N C C' m m' ⟨rfl, rfl, rfl⟩ ⟨-, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons p w ih =>
    rintro l N C C' m m' ⟨N₁, C₁, k, N₂, C₂, hp, hw, rfl, rfl⟩
      ⟨N₁', C₁', k', N₂', C₂', hp', hw', hN, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj hN (hp.lengths hp' rfl).1
    obtain ⟨rfl, rfl⟩ := hp.unique hp'
    obtain ⟨rfl, rfl⟩ := ih hw hw'
    exact ⟨rfl, rfl⟩

/-- A name below a piece is above it or new. -/
theorem Step.mem_or_mem {o : Bool} {p : Piece} {l N : List α} {C : Multiset (Quad α)}
    {m : List α} (h : Step o p l N C m) {x : α} (hx : x ∈ m) : x ∈ l ∨ x ∈ N := by
  induction p using Piece.induction generalizing o l m with
  | cross v =>
    obtain ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx <;> simp [*]
  | peak =>
    obtain ⟨y, rfl, rfl, rfl⟩ := step_peak_zero.1 h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx <;> simp [*]
  | valley => obtain ⟨y, rfl, rfl, rfl⟩ := step_valley_zero.1 h; simp [hx]
  | succ p ih =>
    obtain ⟨a, l₁, m₁, rfl, rfl, hs⟩ := (step_succ ..).1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · rcases ih hs hx with h | h <;> simp [h]

/-- A name below a word is above it or new. -/
theorem Reads.mem_or_mem {o : Bool} {w : List Piece} : ∀ {l N : List α}
    {C : Multiset (Quad α)} {m : List α}, Reads o w l N C m → ∀ x ∈ m, x ∈ l ∨ x ∈ N := by
  induction w with
  | nil => rintro l N C m ⟨rfl, rfl, rfl⟩ x hx; exact Or.inl hx
  | cons p w ih =>
    rintro l N C m ⟨N₁, C₁, k, N₂, C₂, hp, hw, rfl, rfl⟩ x hx
    rcases ih hw x hx with h | h
    · rcases hp.mem_or_mem h with h | h <;> simp [h]
    · simp [h]

/-- **A word moved to the right** reads as the word, after the strands that it leaves alone. -/
theorem reads_shift (k : ℕ) {o : Bool} {w : List Piece} : ∀ {A l N : List α}
    {C : Multiset (Quad α)} {m : List α}, A.length = k →
      (Reads o (w.map (Piece.shift k)) (A ++ l) N C m ↔
        ∃ m', m = A ++ m' ∧ Reads (o ^^ k.bodd) w l N C m') := by
  induction w with
  | nil =>
    intro A l N C m _
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨l, rfl, rfl, rfl, rfl⟩
    · rintro ⟨m', rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | cons p w ih =>
    intro A l N C m hA
    have key : ∀ {k : ℕ} {o : Bool} {A l N : List α} {C : Multiset (Quad α)} {m : List α},
        A.length = k → (Step o (p.shift k) (A ++ l) N C m ↔
          ∃ m', m = A ++ m' ∧ Step (o ^^ k.bodd) p l N C m') := by
      intro k
      induction k with
      | zero =>
        intro o A l N C m hA
        rw [List.length_eq_zero_iff.1 hA, p.shift_zero]
        simp
      | succ k ihk =>
        intro o A l N C m hA
        obtain ⟨a, A, rfl⟩ : ∃ a A', A = a :: A' := by
          cases A with
          | nil => simp at hA
          | cons a A => exact ⟨a, A, rfl⟩
        have hA' : A.length = k := by simpa using hA
        rw [show p.shift (k + 1) = (p.shift k).shift 1 by rw [Piece.shift_shift, Nat.add_comm],
          step_succ]
        have hb : ((!o) ^^ k.bodd) = (o ^^ (k + 1).bodd) := by
          rw [Nat.bodd_succ]; cases o <;> cases k.bodd <;> rfl
        constructor
        · rintro ⟨a', l', m', h, rfl, hs⟩
          obtain ⟨rfl, rfl⟩ := List.cons.injEq .. ▸ h
          obtain ⟨m'', rfl, hs'⟩ := (ihk hA').1 hs
          exact ⟨m'', rfl, hb ▸ hs'⟩
        · rintro ⟨m', rfl, hs⟩
          exact ⟨a, A ++ l, A ++ m', rfl, rfl, (ihk hA').2 ⟨m', rfl, hb ▸ hs⟩⟩
    constructor
    · rintro ⟨N₁, C₁, k', N₂, C₂, hp, hw, rfl, rfl⟩
      obtain ⟨j, rfl, hj⟩ := (key hA).1 hp
      obtain ⟨m', rfl, hm⟩ := (ih hA).1 hw
      exact ⟨m', rfl, N₁, C₁, j, N₂, C₂, hj, hm, rfl, rfl⟩
    · rintro ⟨m', rfl, N₁, C₁, j, N₂, C₂, hj, hm, rfl, rfl⟩
      exact ⟨N₁, C₁, A ++ j, N₂, C₂, (key hA).2 ⟨j, rfl, hj⟩, (ih hA).2 ⟨m', rfl, hm⟩, rfl, rfl⟩

/-- A piece in a place to the right needs the strands to its left. -/
theorem Step.le_length {o : Bool} {p : Piece} : ∀ {k : ℕ} {l N : List α}
    {C : Multiset (Quad α)} {m : List α}, Step o (p.shift k) l N C m → k ≤ l.length := by
  intro k
  induction k generalizing o with
  | zero => intros; exact Nat.zero_le _
  | succ k ih =>
    intro l N C m h
    rw [show p.shift (k + 1) = (p.shift k).shift 1 by rw [Piece.shift_shift, Nat.add_comm],
      step_succ] at h
    obtain ⟨a, l', m', rfl, -, h⟩ := h
    simpa using ih h

/-- A word moved to the right needs the strands to its left. -/
theorem Reads.exists_eq_append {o : Bool} {p : Piece} {w : List Piece} {k : ℕ} {l N : List α}
    {C : Multiset (Quad α)} {m : List α}
    (h : Reads o ((p :: w).map (Piece.shift k)) l N C m) :
    ∃ A l', A.length = k ∧ l = A ++ l' := by
  obtain ⟨N₁, C₁, k', N₂, C₂, hp, -⟩ := h
  exact ⟨l.take k, l.drop k, by simp [hp.le_length], (List.take_append_drop k l).symm⟩

end PlatWord

end KhovanovB
