/-
The words of a one bridge braid in the solid torus on the outer side of the genus two splitting.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Words of one bridge braids in the solid torus

A segment of slope `c = a / n - ε` on the torus, for a small positive `ε`, winds `w` times around
and is closed by the tunnel.  At its `i`-th crossing with the meridian of the feet it passes
outside the tunnel when the residue of `i a` in `1, …, n` is below that of `w a`, and inside
otherwise.  In the free group on the inner pass `0` and the outer pass `1` this gives the word of
the knot and those of three loops of the surface off the knot.

## Main definitions

* `residue`, `letter`, `knotWord`, `loopBehind`, `loopAhead`, `loopFeet`: the words.
* `longitudeTurns`, `outerCrossings`, `surfaceSlope`: the framing of the knot by the surface.
* `IsBraidData w a n`: the knot word is primitive and the words of the loops generate.
-/

namespace FloerLinks.Greene.SolidTorusBraid

/-- The residue of `i a` in `1, …, n`. -/
def residue (a : ℤ) (n i : ℕ) : ℕ := ((i * a - 1) % (n : ℤ)).toNat + 1

/-- The pass of the segment at its `i`-th crossing. -/
def letter (w : ℕ) (a : ℤ) (n i : ℕ) : FreeGroup (Fin 2) :=
  if residue a n i < residue a n w then FreeGroup.of 1 else FreeGroup.of 0

/-- The product of the first `j` passes. -/
def letters (w : ℕ) (a : ℤ) (n j : ℕ) : FreeGroup (Fin 2) :=
  ((List.range j).map fun i => letter w a n (i + 1)).prod

/-- The word of the knot. -/
def knotWord (w : ℕ) (a : ℤ) (n : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * letters w a n (w - 1)

/-- The word of the loop along the strip just behind the start of the segment. -/
def loopBehind (w : ℕ) (a : ℤ) (n : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * letters w a n (w - 1 - n) * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

/-- The word of the loop along the strip just ahead of the start, for `q a ≡ 1` modulo `n`. -/
def loopAhead (w : ℕ) (a : ℤ) (n q : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * letters w a n (w - 1 - q)

/-- The word of the loop between the two feet, when they share a strip. -/
def loopFeet : FreeGroup (Fin 2) := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

/-- The words of the loops of the surface off the knot. -/
def loopWords (w : ℕ) (a : ℤ) (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {u | u = loopBehind w a n ∧ n < w ∨ u = loopFeet ∧ n = w ∨
    ∃ q, u = loopAhead w a n q ∧ 0 < q ∧ q < w ∧ w ≤ q + n ∧ (n : ℤ) ∣ (q * a - 1)}

/-- The whole turns of the segment about the meridian. -/
def longitudeTurns (w : ℕ) (a : ℤ) (n : ℕ) : ℤ := (w * a - residue a n w) / (n : ℤ)

/-- The number of outer passes. -/
def outerCrossings (w : ℕ) (a : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Ico 1 w).filter fun i => residue a n i < residue a n w).card

/-- The framing of the knot by the surface. -/
def surfaceSlope (w : ℕ) (a : ℤ) (n : ℕ) : ℤ :=
  longitudeTurns w a n * w + outerCrossings w a n

/-- The parameters give a knot with a primitive word on the outer side and enough loops off it. -/
structure IsBraidData (w : ℕ) (a : ℤ) (n : ℕ) : Prop where
  pos : 0 < w
  period_pos : 0 < n
  period_le : n ≤ w
  coprime : IsCoprime a (n : ℤ)
  primitive : ∃ v, Subgroup.closure {knotWord w a n, v} = ⊤
  generates : Subgroup.closure (insert (knotWord w a n) (loopWords w a n)) = ⊤

/-- The residues lie in `1, …, n`. -/
theorem residue_mem {n : ℕ} (hn : 0 < n) (a : ℤ) (i : ℕ) :
    0 < residue a n i ∧ residue a n i ≤ n := by
  refine ⟨Nat.succ_pos _, ?_⟩
  have h1 := Int.emod_lt_of_pos (i * a - 1) (show (0 : ℤ) < n by omega)
  have h2 := Int.emod_nonneg (i * a - 1) (show (n : ℤ) ≠ 0 by omega)
  unfold residue
  omega

/-- The residue is congruent to `i a`. -/
theorem dvd_sub_residue {n : ℕ} (hn : 0 < n) (a : ℤ) (i : ℕ) :
    (n : ℤ) ∣ i * a - residue a n i := by
  have h2 := Int.emod_nonneg (i * a - 1) (show (n : ℤ) ≠ 0 by omega)
  refine ⟨(i * a - 1) / (n : ℤ), ?_⟩
  rw [residue, Nat.cast_add, Int.toNat_of_nonneg h2, Int.emod_def]
  push_cast
  ring

/-- Turning the segment by whole meridians does not change the passes. -/
theorem residue_add_mul (a m : ℤ) (n i : ℕ) : residue (a + m * n) n i = residue a n i := by
  rw [residue, residue, show (i : ℤ) * (a + m * n) - 1 = i * a - 1 + (i * m) * n by ring,
    Int.add_mul_emod_self_right]

end FloerLinks.Greene.SolidTorusBraid
