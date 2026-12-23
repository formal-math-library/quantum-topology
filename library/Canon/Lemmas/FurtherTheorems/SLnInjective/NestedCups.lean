/-
The framed tangles that replace a sink next to a source.
-/
import Canon.Tangle.FramedRibbon

/-!
# Nested cups and the positive braids of permutations

A sink next to a source of valency `2` or `3` is a combination of framed tangles: nested cups
followed by the positive braids of the permutations on their left ends.

## Main definitions

* `FurtherTheorems.SLnInjective.nestedCups`: the nested cups.
* `FurtherTheorems.SLnInjective.permBraid`: the braid of a permutation.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The class of `n` nested cups, from the empty word to `n` letters `s` followed by `n` letters of
the opposite sign: one cup with the other ones inside it. -/
def nestedCups (s : Bool) :
    (n : ℕ) → (FT.of [] ⟶ FT.of (List.replicate n s ++ List.replicate n (!s)))
  | 0 => 𝟙 (FT.of [])
  | n + 1 => (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ≫
      FT.of [s] ◁ (nestedCups s n ▷ FT.of [!s]) ≫
        eqToHom (congrArg (List.cons s) (by
          simp only [List.append_assoc, ← List.replicate_succ', tensorObj]
          rfl))

/-- The class of the crossing of two strands of the sign `s`, the strand from the bottom left in
front. -/
abbrev fanCrossing (s : Bool) : FT.of [s, s] ⟶ FT.of [s, s] :=
  (β_ (FT.of [s]) (FT.of [s])).hom

/-- The class of the positive braid with fewest crossings in which, for two or three strands of
the sign `s`, the strand from the place `i` at the bottom ends at the place `σ i`. For other numbers
of strands, which are not used, it is the class of vertical strands. -/
def permBraid (s : Bool) : {n : ℕ} → Equiv.Perm (Fin n) →
    (FT.of (List.replicate n s) ⟶ FT.of (List.replicate n s))
  | 2, σ => if σ 0 < σ 1 then 𝟙 _ else fanCrossing s
  | 3, σ => (if σ 0 < σ 1 then 𝟙 _ else fanCrossing s ▷ FT.of [s]) ≫
      (if max (σ 0) (σ 1) < σ 2 then 𝟙 _ else FT.of [s] ◁ fanCrossing s) ≫
        if min (σ 0) (σ 1) < σ 2 then 𝟙 _ else fanCrossing s ▷ FT.of [s]
  | _, _ => 𝟙 _

/-- The outermost cup and the cups inside it, for words that are given letter by letter. -/
theorem nestedCups_succ (s : Bool) (n : ℕ)
    (h : FT.of [s] ⊗ (FT.of (List.replicate n s ++ List.replicate n (!s)) ⊗ FT.of [!s]) =
      FT.of (List.replicate (n + 1) s ++ List.replicate (n + 1) (!s))) :
    nestedCups s (n + 1) = (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ≫
      FT.of [s] ◁ (nestedCups s n ▷ FT.of [!s]) ≫ eqToHom h :=
  rfl

/-- One cup. -/
theorem nestedCups_one (s : Bool) :
    nestedCups s 1 = (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) := by
  have h : FT.of [s] ◁ (𝟙 (FT.of []) ▷ FT.of [!s]) ≫ 𝟙 (FT.of [s] ⊗ FT.of [!s]) =
      𝟙 (FT.of [s] ⊗ FT.of [!s]) := by simp
  rw [nestedCups_succ s 0 rfl]
  exact (congrArg ((FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ≫ ·) h).trans (Category.comp_id _)

/-- Two nested cups. -/
theorem nestedCups_two (s : Bool) :
    nestedCups s 2 = (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ≫
      FT.of [s] ◁ ((FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ▷ FT.of [!s]) := by
  rw [nestedCups_succ s 1 rfl, nestedCups_one]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- Three nested cups. -/
theorem nestedCups_three (s : Bool) :
    nestedCups s 3 = (FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ≫
      FT.of [s] ◁ (((FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ≫
        FT.of [s] ◁ ((FramedHom.cup s : FT.of [] ⟶ FT.of [s, !s]) ▷ FT.of [!s])) ▷
          FT.of [!s]) := by
  rw [nestedCups_succ s 2 rfl, nestedCups_two]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end FurtherTheorems.SLnInjective
