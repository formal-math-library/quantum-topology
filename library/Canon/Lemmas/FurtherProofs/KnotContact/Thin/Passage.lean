/-
The passages of a thin knot through the letters of a braid word.
-/
import Canon.Lemmas.NgDGA.Relabel
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data

/-!
# Passages through the letters of a braid word

The discs of a step through a letter express the chords before the step in terms of those after it.
This is a twist over the integers.  The twist of a braid word in blocks is the product of those of
its steps, with a change of the numbers of the strands after each block.

## Main definitions

* `NgDGA.Twist.baseChange R t`: a twist over the integers as a twist over the ring `R`.
* `NgDGA.permTwist R π`: the change of the numbers of the strands.
* `NgDGA.signTwist R s`: the change of the signs of the cords.
* `KnotContact.Thin.StepCounts.IsPassage D k g t`: the twist `t` of the step `k` through `g`.
* `KnotContact.Thin.blockTwist τ q j g`: the twist of the block `j` with the letter `g`.
* `KnotContact.Thin.Blocks.twist τ q β`: the twist of the word in blocks `β`.
* `KnotContact.Thin.Blocks.passage τ q β l`: the twists of the steps of a thin knot.
-/

noncomputable section

namespace NgDGA

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A twist over the integers as a twist over another ring. -/
def Twist.baseChange : Twist ℤ ι →* Twist R ι where
  toFun t :=
    { φ := FreeAlgebra.lift R fun p =>
        FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (t.φ (FreeAlgebra.ι ℤ p))
      L := t.L.map (FreeAlgebra.lift ℤ (FreeAlgebra.ι R))
      R' := t.R'.map (FreeAlgebra.lift ℤ (FreeAlgebra.ι R)) }
  map_one' := by
    refine Twist.ext ?_ ?_ ?_
    · ext p
      simp
    all_goals simp [Matrix.map_one]
  map_mul' g h := by
    have key : ∀ x, FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (g.φ x) =
        FreeAlgebra.lift R (fun p => FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (g.φ (FreeAlgebra.ι ℤ p)))
          (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x) := fun x => by
      induction x using FreeAlgebra.induction with
      | grade0 r => simp
      | grade1 p => simp
      | mul a b ha hb => simp only [map_mul, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]
    refine Twist.ext (FreeAlgebra.hom_ext (funext fun p => ?_)) ?_ ?_
    · simpa using key (h.φ (FreeAlgebra.ι ℤ p))
    · ext i j
      simp only [Twist.mul_L, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [key]
    · ext i j
      simp only [Twist.mul_R', Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [key]

/-- The twist that gives the number `π i` to the strand `i`. -/
def permTwist : Equiv.Perm ι →* Twist R ι where
  toFun π :=
    { φ := rename R (pairMap π)
      L := Matrix.of fun i j => if π i = j then 1 else 0
      R' := Matrix.of fun i j => if i = π j then 1 else 0 }
  map_one' := by
    refine Twist.ext ?_ ?_ ?_
    · ext p
      simp [pairMap]
    all_goals
      ext i j
      by_cases h : i = j <;> simp [h]
  map_mul' π σ := by
    refine Twist.ext ?_ ?_ ?_
    · ext p
      simp [pairMap]
    · ext i j
      simp [Twist.mul_L, Matrix.mul_apply, apply_ite (rename R (pairMap π)), -mul_ite]
      rfl
    · ext i j
      simp [Twist.mul_R', Matrix.mul_apply, apply_ite (rename R (pairMap π)), -ite_mul]
      rfl

/-- The twist that changes the signs of the cords. -/
def signTwist (s : OffDiag ι → ℤˣ) : Twist R ι where
  φ := FreeAlgebra.lift R fun p => (s p : ℤ) • FreeAlgebra.ι R p
  L := 1
  R' := 1

end NgDGA

namespace KnotContact.Thin

open Braid NgDGA

variable {n m : ℕ}

/-- The twist `t` expresses the chords before the step `k` through the letter `g` in terms of those
after it, in the numbers of the strands before the step: with these values the words with short or
long chords in the differentials of the step vanish. -/
structure StepCounts.IsPassage (D : StepCounts n) (k : ℕ) (g : Fin (n - 1) × Bool)
    (t : Twist ℤ (Fin n)) : Prop where
  isUnit : IsUnit t
  short : ∀ p, FreeAlgebra.lift ℤ (fun a => if a.2 then FreeAlgebra.ι ℤ a.1 else
    t.φ (FreeAlgebra.ι ℤ a.1)) (D.short k g p) = 0
  L : ∀ j, t.L = 1 - Matrix.single (outer g) (inner g) (∑ u, ∑ v, D.finish k g j u v •
    if u then FreeAlgebra.ι ℤ (outward g) else t.φ (FreeAlgebra.ι ℤ (outward g)))
  R' : ∀ i, t.R' = 1 - Matrix.single (inner g) (outer g) (∑ u, ∑ v, D.start k g i u v •
    if v then FreeAlgebra.ι ℤ (inward g) else t.φ (FreeAlgebra.ι ℤ (inward g)))

/-- The twist of the block `j` with the letter `g`, if each block has `q` steps and `τ` are the
twists of the steps. -/
def blockTwist (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) (q j : ℕ)
    (g : Fin (n - 1) × Bool) : Twist ℤ (Fin n) :=
  permTwist ℤ (BraidGroup.adjSwap n g.1) *
    ((List.range q).map fun i => τ (j * q + i) g).reverse.prod

namespace Blocks

/-- The twist of the blocks `β`; the first one acts first. -/
def twist (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) (q : ℕ) (β : Blocks n) :
    Twist ℤ (Fin n) :=
  (β.mapIdx fun j x => x.elim 1 (blockTwist τ q j)).reverse.prod

/-- The twists of the steps of a thin knot that follows the blocks `β` and is cut on the strand `0`
in the step `1`. -/
def passage {R : Type*} [CommRing R] (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) (q : ℕ)
    (β : Blocks n) (l : Rˣ) (s : ZMod (2 * m)) : Twist R (Fin n) :=
  (β.letter q s).elim (if s = 1 then scaleTwist (firstScale l) else 1) fun g =>
    permTwist R (β.renumber q s) * Twist.baseChange R (τ s.val g)

end Blocks

end KnotContact.Thin
