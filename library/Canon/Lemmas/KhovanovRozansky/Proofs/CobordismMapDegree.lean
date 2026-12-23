import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Lemmas.KhovanovRozansky.MovieDegree

/-!
# The degree of the map of a link cobordism

The Euler characteristics of the steps of a movie add up to that of the surface it presents.  So the
map of a link cobordism `S` on Khovanov-Rozansky homology keeps the cohomological degree and raises
the other one by `(1 - n) χ(S)`.

## Main results

* `KhovanovRozansky.eulerCharacteristic_eq_of_represents`: the surface that a movie presents.
* `KhovanovRozansky.IsCobordismMap.hasDegree`: the degree of the map of a link cobordism.
-/

open AlgebraicTopology (eulerCharacteristic)
open Knot (Frame LinkCobordism Movie MovieStep)

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- A cobordism that shows a step has the Euler characteristic of that step. -/
theorem eulerCharacteristic_eq_of_isShownBy {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsShownBy F G E) :
    eulerCharacteristic E.surface = stepEulerCharacteristic s.kind := by
  rw [h.eulerCharacteristic_eq fun _ _ _ hE => hE.eulerCharacteristic_eq]
  cases s.kind <;> rfl

/-- The Euler characteristic of a cobordism is the sum of those of the steps of a movie that
presents it. -/
theorem eulerCharacteristic_eq_of_represents {m : Movie X Y} {F : Frame X}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)} {G : Frame Y}
    {S : LinkCobordism F.link G.link} (h : m.Represents F J G S) :
    eulerCharacteristic S.surface = @Quiver.Path.addWeight _ Knot.movieQuiver _ _
      (fun s : MovieStep _ _ => stepEulerCharacteristic s.kind) _ _ m := by
  induction m generalizing J with
  | nil =>
    obtain ⟨-, rfl, hS⟩ := (Movie.represents_nil F G J S).1 h
    rw [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS,
      F.isPlanarIsotopy_cylinder_self.eulerCharacteristic_eq]
    simp
  | cons m s ih =>
    cases m with
    | nil =>
      rw [eulerCharacteristic_eq_of_isShownBy ((Movie.represents_single s F J G S).1 h).2]
      simp
    | cons m s' =>
      obtain ⟨J', H, S₁, E, -, h₁, hE, hS⟩ := (Movie.represents_snoc_snoc m s' s F J G S).1 h
      rw [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS,
        LinkCobordism.eulerCharacteristic_stack, ih h₁, eulerCharacteristic_eq_of_isShownBy hE]
      simp

/-- **The map of a link cobordism `S` has the degree `(0, (1 - n) χ(S))`.** -/
theorem IsCobordismMap.hasDegree {n : ℕ} {F : Frame X} {G : Frame Y}
    {S : LinkCobordism F.link G.link} {φ : homologyObject n X ⟶ homologyObject n Y}
    (h : IsCobordismMap n F G S φ) :
    GradedModule.ProjCat.HasDegree φ ((0 : ℤ), (1 - (n : ℤ)) * eulerCharacteristic S.surface) := by
  obtain ⟨⟨z, J, hz⟩, hφ⟩ := h
  rw [eulerCharacteristic_eq_of_represents hz]
  exact (hφ z J hz).hasDegree

end KhovanovRozansky
