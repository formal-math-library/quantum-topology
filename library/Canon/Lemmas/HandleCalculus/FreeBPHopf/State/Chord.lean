/-
Chords on numbered positions and the data by which neighbouring heights are exchanged.
-/
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Common

/-!
# Chords with heights

A layout is a list of chords on numbered positions, the first chord being the highest; each chord
carries one factor of an element.  Exchanging the heights of two neighbours changes the element by
a morphism that depends only on the relative position of the two chords.

* `HandleCalculus.FreeBP.Good`: layouts whose chords are increasing pairs without common ends.
* `HandleCalculus.FreeBP.SwapData`: exchanges of neighbouring heights and flips of one factor.
-/

namespace HandleCalculus.FreeBP

/-- A chord, given by its left and its right end. -/
abbrev Chord : Type := ℕ × ℕ

/-- The chord `u` ends at the position `i`. -/
def Has (u : Chord) (i : ℕ) : Prop := u.1 = i ∨ u.2 = i

instance (u : Chord) (i : ℕ) : Decidable (Has u i) := by unfold Has; infer_instance

/-- Two chords without a common end. -/
def ChordApart (a b : Chord) : Prop := a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- Being apart is symmetric. -/
theorem ChordApart.symm {a b : Chord} (h : ChordApart a b) : ChordApart b a :=
  ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩

/-- Being apart, as a symmetric relation. -/
theorem ChordApart.symmetric : Std.Symm ChordApart :=
  ⟨fun _ _ => ChordApart.symm⟩

/-- Chords without a common end differ. -/
theorem ChordApart.ne {a b : Chord} (h : ChordApart a b) : a ≠ b :=
  fun e => h.1 (congrArg Prod.fst e)

/-- Chords without a common end do not both end at one position. -/
theorem ChordApart.not_has {a b : Chord} (h : ChordApart a b) {i : ℕ} (ha : Has a i) :
    ¬ Has b i := by
  unfold ChordApart Has at *; omega

/-- Two increasing pairs without a common end. -/
structure IsPair (a b : Chord) : Prop where
  left : a.1 < a.2
  right : b.1 < b.2
  apart : ChordApart a b

/-- A pair of chords may be read in either order. -/
theorem IsPair.symm {a b : Chord} (h : IsPair a b) : IsPair b a :=
  ⟨h.right, h.left, h.apart.symm⟩

/-- A layout: increasing pairs, no two with a common end. -/
structure Good (l : List Chord) : Prop where
  lt : ∀ u ∈ l, u.1 < u.2
  apart : l.Pairwise ChordApart

/-- A layout repeats no chord. -/
theorem Good.nodup {l : List Chord} (h : Good l) : l.Nodup :=
  h.apart.imp ChordApart.ne

/-- Two chords of a layout form a pair. -/
theorem Good.isPair {l : List Chord} (h : Good l) {u v : Chord} (hu : u ∈ l) (hv : v ∈ l)
    (huv : u ≠ v) : IsPair u v :=
  haveI := ChordApart.symmetric
  ⟨h.lt u hu, h.lt v hv, h.apart.forall hu hv huv⟩

/-- One chord of a layout ends at a given position. -/
theorem Good.eq_of_has {l : List Chord} (h : Good l) {u v : Chord} (hu : u ∈ l) (hv : v ∈ l)
    {i : ℕ} (hui : Has u i) (hvi : Has v i) : u = v :=
  Classical.byContradiction fun e => (h.isPair hu hv e).apart.not_has hui hvi

/-- Being a layout ignores the order of heights. -/
theorem Good.of_perm {l l' : List Chord} (h : Good l) (e : l.Perm l') : Good l' :=
  ⟨fun u hu => h.lt u (e.mem_iff.2 hu), e.pairwise h.apart fun h => h.symm⟩

/-- Two pairs of chords with the same relative position. -/
def SameConfig (a b a' b' : Chord) : Prop :=
  (b.1 < a.1 ↔ b'.1 < a'.1) ∧ (b.1 < a.2 ↔ b'.1 < a'.2) ∧
    (b.2 < a.1 ↔ b'.2 < a'.1) ∧ (b.2 < a.2 ↔ b'.2 < a'.2)

/-- The two chords with the neighbouring positions `i` and `i + 1` exchanged. -/
def relabel (i : ℕ) (u : Chord) : Chord :=
  (Equiv.swap i (i + 1) u.1, Equiv.swap i (i + 1) u.2)

/-- The exchange of two neighbouring positions, evaluated. -/
theorem swap_succ_apply (i p : ℕ) :
    Equiv.swap i (i + 1) p = if p = i then i + 1 else if p = i + 1 then i else p :=
  Equiv.swap_apply_def i (i + 1) p

/-- Relabelling twice does nothing. -/
theorem relabel_relabel (i : ℕ) (u : Chord) : relabel i (relabel i u) = u := by
  simp [relabel]

/-- Relabelling is injective. -/
theorem relabel_injective (i : ℕ) : Function.Injective (relabel i) :=
  Function.LeftInverse.injective (relabel_relabel i)

/-- Exchanges of the heights of neighbouring chords, and flips of a chord with neighbouring ends,
acting on elements which carry a number of factors.

`swap a b k` is applied when the chord `a` in place `k` descends below the chord `b` in place
`k + 1`; `flip true k` is the crossing of the two ends of the chord in place `k`. -/
structure SwapData (E : Type*) where
  /-- The number of factors. -/
  len : E → ℕ
  /-- The exchange of the places `k` and `k + 1`. -/
  swap : Chord → Chord → ℕ → E → E
  /-- The crossing, or the inverse crossing, of the ends of the chord in place `k`. -/
  flip : Bool → ℕ → E → E
  len_swap : ∀ a b k x, len (swap a b k x) = len x
  len_flip : ∀ o k x, len (flip o k x) = len x
  swap_congr : ∀ {a b a' b'}, IsPair a b → IsPair a' b' → SameConfig a b a' b' →
    swap a b = swap a' b'
  swap_swap : ∀ {a b k x}, IsPair a b → k + 2 ≤ len x → swap b a k (swap a b k x) = x
  swap_far : ∀ {a b c d j k x}, IsPair a b → IsPair c d → j + 2 ≤ k → k + 2 ≤ len x →
    swap a b j (swap c d k x) = swap c d k (swap a b j x)
  swap_braid : ∀ {a b c k x}, IsPair a b → IsPair a c → IsPair b c → k + 3 ≤ len x →
    swap b c k (swap a c (k + 1) (swap a b k x)) =
      swap a b (k + 1) (swap a c k (swap b c (k + 1) x))
  flip_flip : ∀ {o k x}, k + 1 ≤ len x → flip (!o) k (flip o k x) = x
  flip_comm : ∀ {o o' j k x}, j ≠ k → j + 1 ≤ len x → k + 1 ≤ len x →
    flip o j (flip o' k x) = flip o' k (flip o j x)
  flip_swap_far : ∀ {o a b j k x}, IsPair a b → j ≠ k → j ≠ k + 1 → j + 1 ≤ len x →
    k + 2 ≤ len x → flip o j (swap a b k x) = swap a b k (flip o j x)
  flip_swap : ∀ {o a b k x}, IsPair a b → a.2 = a.1 + 1 → k + 2 ≤ len x →
    flip o (k + 1) (swap a b k x) = swap a b k (flip o k x)
  flip_braid : ∀ {i b k x}, IsPair (i, i + 2) b → Has b (i + 1) → k + 2 ≤ len x →
    flip true (k + 1) (swap (relabel i (i, i + 2)) (relabel i b) k x) =
      swap (i, i + 2) b k (flip true k
        (swap (relabel (i + 1) b) (relabel (i + 1) (i, i + 2)) k (swap (i, i + 2) b k x)))
  swap_square : ∀ {a b i j k x}, IsPair a b → i + 2 ≤ j ∨ j + 2 ≤ i → Has a i →
    Has b (i + 1) →
    Has b j → Has a (j + 1) → k + 2 ≤ len x →
    swap (relabel i a) (relabel i b) k x =
      swap (relabel i (relabel j a)) (relabel i (relabel j b)) k
        (swap (relabel j b) (relabel j a) k (swap a b k x))

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- The flip passes an exchange in either direction. -/
theorem flip_swap' {o : Bool} {a b : Chord} {k : ℕ} {x : E} (h : IsPair a b)
    (ha : a.2 = a.1 + 1) (hk : k + 2 ≤ S.len x) :
    S.flip o k (S.swap b a k x) = S.swap b a k (S.flip o (k + 1) x) := by
  have hy : k + 2 ≤ S.len (S.swap b a k x) := (S.len_swap b a k x).symm ▸ hk
  have h2 := S.flip_swap (o := o) h ha hy
  rw [S.swap_swap h.symm hk] at h2
  rw [h2, S.swap_swap h]
  rwa [S.len_flip]

end SwapData

end HandleCalculus.FreeBP
