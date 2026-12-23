import Canon.Bridge.Proofs.KhovanovRozansky.MovieExistence
import Canon.Lemmas.SharedLemmasB.Proofs.CobordismMap
import Canon.Lemmas.KhovanovRozansky.Proofs.FirstSecondMove
import Canon.Lemmas.KhovanovRozansky.Proofs.StepMap
import Canon.Lemmas.KhovanovRozansky.Proofs.ThirdMove

/-!
# The map of a link cobordism exists and is unique

A movie of a link cobordism has a map on Khovanov-Rozansky homology, the composite of the maps of
its steps, up to nonzero rational factors.  Every step has exactly one map, a third Reidemeister
move if it takes every dart of the first diagram to one of the second; and every cobordism has a
movie whose third moves do so.  Hence the map of the cobordism, which all its movies have in common,
is unique.

## Main definitions

* `KhovanovRozansky.CarriesDarts`, `KhovanovRozansky.AllCarryDarts`: third moves take every dart
  somewhere.

## Main results

* `KhovanovRozansky.existsUnique_isStepMap`: the map of a step.
* `KhovanovRozansky.exists_represents_allCarryDarts`: movies whose third moves take every dart
  somewhere.
* `KhovanovRozansky.existsUnique_isCobordismMap`: the map of a link cobordism.
-/

namespace KhovanovRozansky

open Knot (Movie MovieStep Frame LinkCobordism)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

/-- The step takes every dart somewhere if it is a Reidemeister move that keeps the number of
crossings. -/
def CarriesDarts (s : MovieStep X Y) : Prop :=
  s.kind = .reidemeister → X.1.numCrossings = Y.1.numCrossings → ∀ d, ∃ d', s.dart d d'

/-- So do all steps of the movie. -/
def AllCarryDarts : ∀ {Z : Σ P : Diagram.PD, P.Orientation}, Movie X Z → Prop
  | _, @Quiver.Path.nil _ Knot.movieQuiver _ => True
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s => AllCarryDarts m ∧ CarriesDarts s

theorem AllCarryDarts.comp {m : Movie X Y} (hm : AllCarryDarts m) :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} {m' : Movie Y Z}, AllCarryDarts m' →
      AllCarryDarts (@Quiver.Path.comp _ Knot.movieQuiver _ _ _ m m')
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, _ => hm
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m' _, h => ⟨hm.comp (m' := m') h.1, h.2⟩

/-- Every cobordism between frames is presented by a movie whose third moves take every dart
somewhere. -/
theorem exists_represents_allCarryDarts (F : Frame X) (G : Frame Y)
    (S : LinkCobordism F.link G.link) :
    ∃ (z : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)),
      z.Represents F J G S ∧ AllCarryDarts z := by
  have hP : Knot.IsMovieClosed (fun {X Y} (F : Frame X) (G : Frame Y)
      (S : LinkCobordism F.link G.link) => ∃ (z : Movie X Y)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)),
          z.Represents F J G S ∧ AllCarryDarts z) :=
    { isotopic := fun hS ⟨z, J, h, hz⟩ => ⟨z, J, h.of_isotopicB hS, hz⟩
      step := fun {X Y F G E s} h _ hs =>
        ⟨(Movie.nil X).snoc s, [],
          (Movie.represents_single s F [] G E).2 ⟨rfl, Knot.MovieStep.isShownBy_of_isRealizedBy h⟩,
          trivial, hs⟩
      stack := fun ⟨_, _, h, hz⟩ ⟨z', _, h', hz'⟩ =>
        let ⟨J'', hJ⟩ := h.comp z' h'
        ⟨_, J'', hJ, hz.comp hz'⟩ }
  exact hP.all F G S

/-- A step that takes every dart somewhere has one map at most. -/
theorem eq_of_isStepMap (hn : 0 < n) {s : MovieStep X Y} (hs : CarriesDarts s)
    {φ ψ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsStepMap n s φ)
    (hψ : IsStepMap n s ψ) : φ = ψ := by
  by_cases hc : s.kind = .reidemeister ∧ X.1.numCrossings ≠ Y.1.numCrossings
  · exact hφ.eq_of_numCrossings_ne hn hc.1 hc.2 hψ
  obtain ⟨F, G, E, h⟩ := hφ.1
  obtain ⟨χ, -, huniq⟩ := exists_isStepMap hn ((Movie.represents_single s F [] G E).1 h).2
  have key := huniq fun hk _ _ hL hL' => hasDiscOf_of_isShownBy
    ((Movie.represents_single s F [] G E).1 h).2 hk (by_contra fun h' => hc ⟨hk, h'⟩)
    (hs hk (by_contra fun h' => hc ⟨hk, h'⟩)) hL hL'
  exact (key φ hφ).trans (key ψ hψ).symm

/-- **The map of a step exists and is unique.**  For `0 < n` a step that a link cobordism shows has
exactly one map `KhovanovRozansky.IsStepMap`, if it takes every dart somewhere in case it is a third
Reidemeister move. -/
theorem existsUnique_isStepMap (hn : 0 < n) {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (h : s.IsShownBy F G E)
    (hs : CarriesDarts s) : ∃! φ, IsStepMap n s φ :=
  let ⟨φ, hφ, _⟩ := exists_isStepMap hn h
  ⟨φ, hφ, fun _ hψ => eq_of_isStepMap hn hs hψ hφ⟩

/-- A movie whose third moves take every dart somewhere has one map at most. -/
theorem eq_of_isMovieMap (hn : 0 < n) :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} {m : Movie X Z}, AllCarryDarts m →
      ∀ {φ ψ : homologyObject n X ⟶ homologyObject n Z}, IsMovieMap n m φ → IsMovieMap n m ψ →
        φ = ψ
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, _, _, _, h, h' => h.trans h'.symm
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s, hm, _, _, h, h' => by
    obtain ⟨φ, χ, h₁, h₂, rfl⟩ := h
    obtain ⟨φ', χ', h₁', h₂', rfl⟩ := h'
    rw [eq_of_isMovieMap hn (m := m) hm.1 h₁ h₁', eq_of_isStepMap hn hm.2 h₂ h₂']

/-- **The map of a link cobordism exists and is unique.** -/
theorem existsUnique_isCobordismMap (hn : 0 < n) (F : Frame X) (G : Frame Y)
    (S : LinkCobordism F.link G.link) : ∃! φ, IsCobordismMap n F G S φ := by
  obtain ⟨φ, hφ⟩ := Canon.LinkHomology.KhovanovRozansky.exists_isCobordismMap hn S.toSlab
    F.toDrawing G.toDrawing
  obtain ⟨z, J, hz, hs⟩ := exists_represents_allCarryDarts F G S
  have h := SharedLemmasB.CobordismMap.isCobordismMap_conj hn hφ
  exact ⟨_, h, fun ψ hψ => eq_of_isMovieMap hn hs (hψ.2 z J hz) (h.2 z J hz)⟩

end KhovanovRozansky
