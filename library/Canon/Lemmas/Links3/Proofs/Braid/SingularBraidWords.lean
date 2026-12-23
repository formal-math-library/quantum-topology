/-
Words for singular braids and the singular braids that they represent.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.Vassiliev
import Canon.Lemmas.Links3.Proofs.Braid.HorizontalChords
import Canon.Other.Proofs.FiniteType.BraidInvariant

/-!
# The permutation and the chord diagram of a singular braid word

A `Canon.SingularWord` is a word in the Artin generators, their inverses and double points.  It
represents an official singular braid, and every singular braid is represented by a word.  The
permutation of a word is that of the singular braid.  The chord diagram of a word names the strands
by their bottom ends and the official one by their top ends, so the two differ by the permutation of
the singular braid.

## Main results

* `Published3.Links.singularBraid_surjective`: words represent all singular braids.
* `Published3.Links.toPerm_singularBraid`, `Published3.Links.doublePoints_singularBraid`: the
  permutations and the numbers of double points agree.
* `Published3.Links.chordDiagram_singularBraid`: the chord diagrams agree after the change of names
  of the strands.
-/

open Braid ChordDiagram

noncomputable section

namespace Published3.Links

variable {m : ℕ}

/-- The singular braid of one letter: a positive crossing, a negative crossing or a double point. -/
def singularLetter : Fin (m - 1) × Option Bool → SingularBraidMonoid m
  | (i, some true) => SingularBraidMonoid.ofBraid m (BraidGroup.σ i)
  | (i, some false) => SingularBraidMonoid.ofBraid m (BraidGroup.σ i)⁻¹
  | (i, none) => SingularBraidMonoid.τ i

/-- The singular braid represented by a word, the product of its letters. -/
def singularBraid (w : Canon.SingularWord m) : SingularBraidMonoid m :=
  (w.map singularLetter).prod

/-- The empty word represents the trivial braid. -/
@[simp]
theorem singularBraid_nil : singularBraid ([] : Canon.SingularWord m) = 1 :=
  rfl

/-- The first letter of a word is the first factor of its singular braid. -/
@[simp]
theorem singularBraid_cons (l : Fin (m - 1) × Option Bool) (w : Canon.SingularWord m) :
    singularBraid (l :: w) = singularLetter l * singularBraid w :=
  List.prod_cons

/-- A concatenation of words represents the product. -/
theorem singularBraid_append (u w : Canon.SingularWord m) :
    singularBraid (u ++ w) = singularBraid u * singularBraid w := by
  simp [singularBraid]

/-- Every singular braid is represented by a word. -/
theorem singularBraid_surjective : Function.Surjective (singularBraid (m := m)) := fun x => by
  induction x using SingularBraidMonoid.induction_on with
  | one => exact ⟨[], rfl⟩
  | tau i x ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨(i, none) :: w, singularBraid_cons _ _⟩
  | braid b x ih =>
    obtain ⟨w, rfl⟩ := ih
    suffices h : ∃ u : Canon.SingularWord m, singularBraid u = SingularBraidMonoid.ofBraid m b by
      obtain ⟨u, hu⟩ := h
      exact ⟨u ++ w, by rw [singularBraid_append, hu]⟩
    obtain ⟨v, hv⟩ := Canon.BraidGroup.ofWord_surjective (Bridge.Braid.groupEquiv m b)
    refine ⟨v.map fun l => (l.1, some l.2), ?_⟩
    rw [← (Bridge.Braid.groupEquiv m).symm_apply_apply b, ← hv]
    clear hv
    induction v with
    | nil => simp
    | cons l v ih =>
      obtain ⟨i, s⟩ := l
      rw [List.map_cons, singularBraid_cons, ih, Canon.BraidGroup.ofWord_cons, map_mul, map_mul]
      cases s <;> simp [singularLetter]

/-- The permutation of a word is that of the singular braid it represents. -/
theorem toPerm_singularBraid (w : Canon.SingularWord m) :
    SingularBraidMonoid.toPerm m (singularBraid w) = w.permutation := by
  induction w with
  | nil => exact map_one _
  | cons l w ih =>
    rw [singularBraid_cons, map_mul, ih]
    obtain ⟨i, _ | _ | _⟩ := l
    · exact congrArg (· * _) ((SingularBraidMonoid.toPerm_τ i).trans
        (BraidGroup.toPerm_σ_eq_swap i))
    · exact congrArg (· * _) ((SingularBraidMonoid.toPerm_ofBraid _).trans
        (BraidGroup.toPerm_σ_inv i))
    · exact congrArg (· * _) ((SingularBraidMonoid.toPerm_ofBraid _).trans
        (BraidGroup.toPerm_σ_eq_swap i))

/-- A word and the singular braid it represents have the same number of double points. -/
theorem doublePoints_singularBraid (w : Canon.SingularWord m) :
    (singularBraid w).doublePoints = w.doublePoints := by
  induction w with
  | nil => exact SingularBraidMonoid.doublePoints_one
  | cons l w ih =>
    rw [singularBraid_cons, SingularBraidMonoid.doublePoints_mul, ih]
    obtain ⟨i, _ | _ | _⟩ := l <;>
      simp [singularLetter, Canon.SingularWord.doublePoints, Nat.add_comm]

/-- The chord diagram of a word is the official chord diagram of the singular braid it represents,
with the strands named by their bottom ends instead of their top ends: the permutation of the
singular braid sends the bottom end of a strand to its top end. -/
theorem chordDiagram_singularBraid (R : Type*) [CommRing R] (w : Canon.SingularWord m) :
    horizontalEquiv R m (HorizontalAlgebra.permute R
        (SingularBraidMonoid.toPerm m (singularBraid w))⁻¹
        (SingularBraidMonoid.chordDiagram R m (singularBraid w))) = w.chordDiagram R := by
  induction w with
  | nil => simp [Canon.SingularWord.chordDiagram]
  | cons l w ih =>
    rw [singularBraid_cons, SingularBraidMonoid.chordDiagram_mul, map_mul, map_mul, map_mul,
      mul_inv_rev, HorizontalAlgebra.permute_mul_apply,
      HorizontalAlgebra.permute_mul_apply, HorizontalAlgebra.permute_inv_apply, ih,
      toPerm_singularBraid]
    obtain ⟨i, _ | _ | _⟩ := l
    · have e : SingularBraidMonoid.toPerm m (singularLetter (i, none)) =
          Equiv.swap (Canon.BraidGroup.left i) (Canon.BraidGroup.right i) :=
        (SingularBraidMonoid.toPerm_τ i).trans (BraidGroup.toPerm_σ_eq_swap i)
      rw [Canon.SingularWord.chordDiagram, e, Equiv.swap_inv, singularLetter,
        SingularBraidMonoid.chordDiagram_τ, HorizontalAlgebra.permute_chord,
        HorizontalAlgebra.permute_chord, horizontalEquiv_chord, Canon.chord_comm]
      congr 2
      · exact congrArg _ (Equiv.swap_apply_right _ _)
      · exact congrArg _ (Equiv.swap_apply_left _ _)
    all_goals
      rw [Canon.SingularWord.chordDiagram, singularLetter,
        SingularBraidMonoid.chordDiagram_ofBraid, map_one, map_one, map_one, one_mul]

end Published3.Links
