/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.MatchedMaps
import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# The degree of the map of a movie

The map of a movie of link diagrams on link homology is homogeneous: its degree is the Euler
characteristic of the cobordism that the movie shows, times `1 - n`.

## Main results

* `KhovanovRozansky.IsMovieMap.hasDegree`.
-/

namespace KhovanovRozansky

/-- **The degree of the map of a movie** is `(0, (1 - n) χ)`, where `χ` is the sum of the Euler
characteristics of the steps. -/
theorem IsMovieMap.hasDegree {n : ℕ} {X : Σ P : Diagram.PD, P.Orientation}
    {Z : Σ P : Diagram.PD, P.Orientation} {m : Knot.Movie X Z}
    {φ : homologyObject n X ⟶ homologyObject n Z} (h : IsMovieMap n m φ) :
    GradedModule.ProjCat.HasDegree φ ((0 : ℤ), (1 - (n : ℤ)) *
      @Quiver.Path.addWeight _ Knot.movieQuiver _ _
        (fun s : Knot.MovieStep _ _ => stepEulerCharacteristic s.kind) _ _ m) := by
  induction m with
  | nil =>
    have h' : GradedModule.IsHomogeneous (LinearMap.id (R := ℚ) (M := DirectSum (ℤ × ℤ) fun i =>
        linkHomology n X.1 X.2 i.1 i.2)) (0, 0) := fun i x => by
      rw [Prod.mk_zero_zero, add_zero]; exact ⟨x, rfl⟩
    refine ⟨⟨LinearMap.id, _, h'⟩, ?_, h⟩
    simpa using h'
  | cons m s ih =>
    obtain ⟨ψ, χ, hψ, ⟨-, L, -, ⟨g, f, -, hχ, hf, -⟩, -⟩, rfl⟩ := h
    have := hasDegree_comp n (ih hψ) (⟨f, hf, hχ⟩ :
      GradedModule.ProjCat.HasDegree χ (0, (1 - (n : ℤ)) * stepEulerCharacteristic s.kind))
    simpa [mul_add] using this

end KhovanovRozansky
