/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.Knot.CobordismReverse

/-!
# Annuli that die between parallels

The annulus that dies between two parallels of a cable is the annulus that is born between them,
read backwards in time.

## Main results

* `FoamCat.KirbyColour.isPairDeath_iff_isPairBirth_reverse`,
  `FoamCat.KirbyColour.isPairBirth_iff_isPairDeath_reverse`
-/

open scoped Manifold ContDiff

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- A set of points of space and time is read backwards by `t ↦ 1 - t`. -/
private theorem eq_backwards_iff {A B : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} :
    A = {q | (q.1, 1 - q.2) ∈ B} ↔ {q | (q.1, 1 - q.2) ∈ A} = B := by
  constructor <;> rintro rfl <;> ext q <;> simp

/-- **The annulus dying between parallels**, read backwards in time, is the one born there. -/
theorem isPairDeath_iff_isPairBirth_reverse
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)} :
    IsPairDeath T m i j S ↔ IsPairBirth T m i j S.reverse :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    eq_backwards_iff

/-- **The annulus born between parallels**, read backwards in time, is the one dying there. -/
theorem isPairBirth_iff_isPairDeath_reverse
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))} :
    IsPairBirth T m i j S ↔ IsPairDeath T m i j S.reverse := by
  have h : S.carrier = {q | (q.1, 1 - q.2) ∈ S.reverse.carrier} := eq_backwards_iff.2 rfl
  refine and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right
    fun _ => ?_
  rw [eq_backwards_iff, ← h]

end FoamCat.KirbyColour
