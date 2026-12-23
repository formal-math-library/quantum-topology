import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Published3.Knot.MovieDegree

/-!
# The degree of a movie in the two parts of the library

`Canon.LinkHomology.Movie.degree` is the degree of a movie of diagrams drawn on the slices of a link
cobordism, and `Published3.movieDegree` that of a movie of codes.  Both add up the degrees of the
kinds of the steps, so they agree on movies with the same kinds of steps.  They also agree on all
movies of one cobordism, whatever their steps, since both are its Euler characteristic.

## Main results

* `Published3.Links.degree_eq_movieDegree_of_kinds`
* `Published3.Links.movieDegree_eq_eulerCharacteristic`
* `Published3.Links.degree_eq_movieDegree`
-/

noncomputable section

open Knot
open scoped Manifold

namespace Published3.Links

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The kinds of the steps of a movie of drawn diagrams, the last one first. -/
def kinds {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} :
    ∀ {D : Canon.LinkDiagram} {L : Canon.Link} {a : ℝ} {V : D.Drawing L} {D' : Canon.LinkDiagram}
      {L' : Canon.Link} {b : ℝ} {V' : D'.Drawing L'},
      Canon.LinkHomology.Movie T a V b V' → List MoveKind
  | _, _, _, _, _, _, _, _, .nil _ => []
  | _, _, _, _, _, _, _, _, .cons init step _ _ _ => step.codeKind :: kinds init

/-- The kinds of the steps of a movie of codes, the last one first. -/
def codeKinds : ∀ {Z : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Z → List MoveKind
  | _, @Quiver.Path.nil _ movieQuiver _ => []
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m s => s.kind :: codeKinds m

/-- The degree of a movie of codes is the sum of the degrees of the kinds of its steps. -/
theorem movieDegree_eq_sum : ∀ {Z : Σ P : Diagram.PD, P.Orientation} (m : Knot.Movie X Z),
    movieDegree m = ((codeKinds m).map MoveKind.degree).sum
  | _, @Quiver.Path.nil _ movieQuiver _ => rfl
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m s => by
    have h : ∀ k : MoveKind, KhovanovRozansky.stepEulerCharacteristic k = k.degree := fun k => by
      cases k <;> rfl
    show movieDegree m + KhovanovRozansky.stepEulerCharacteristic s.kind =
      s.kind.degree + ((codeKinds m).map MoveKind.degree).sum
    rw [movieDegree_eq_sum m, h, add_comm]

/-- **Degrees of movies.** A movie of drawn diagrams and a movie of codes with the same kinds of
steps have the same degree. -/
theorem degree_eq_movieDegree_of_kinds {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}
    {D D' : Canon.LinkDiagram} {L L' : Canon.Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    (M : Canon.LinkHomology.Movie T a V b V') (m : Knot.Movie X Y) (h : kinds M = codeKinds m) :
    M.degree = movieDegree m := by
  rw [movieDegree_eq_sum, ← h]
  clear h
  induction M with
  | nil V => simp [Canon.LinkHomology.Movie.degree, kinds]
  | cons init step _ _ _ ih =>
    simp [Canon.LinkHomology.Movie.degree, kinds, ih, degree_codeKind, add_comm]

/-- The degree of a movie of codes is the Euler characteristic of every cobordism that it
presents. -/
theorem movieDegree_eq_eulerCharacteristic : ∀ {Y : Σ P : Diagram.PD, P.Orientation}
    (m : Knot.Movie X Y) (F : Frame X) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z))
    (G : Frame Y) (S : LinkCobordism F.link G.link), m.Represents F J G S →
      movieDegree m = AlgebraicTopology.eulerCharacteristic S.surface
  | _, @Quiver.Path.nil _ movieQuiver _, F, J, G, S, h => by
    obtain ⟨-, rfl, hS⟩ := (Movie.represents_nil F G J S).1 h
    rw [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS,
      F.isPlanarIsotopy_cylinder_self.eulerCharacteristic_eq]
    rfl
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) s,
      F, J, G, S, h => by
    rw [((Movie.represents_single _ F J G S).1 h).2.eulerCharacteristic_eq
      fun _ _ _ hE => hE.eulerCharacteristic_eq, movieDegree_eq_sum]
    simp [codeKinds]
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ m s') s,
      F, J, G, S, h => by
    obtain ⟨J', H, S₁, E, -, h₁, hE, hS⟩ := (Movie.represents_snoc_snoc _ _ _ F J G S).1 h
    rw [LinkCobordism.eulerCharacteristic_eq_of_isotopicB hS,
      LinkCobordism.eulerCharacteristic_stack, ← movieDegree_eq_eulerCharacteristic
        (@Quiver.Path.cons _ movieQuiver _ _ _ m s') F J' H S₁ h₁,
      hE.eulerCharacteristic_eq fun _ _ _ hE => hE.eulerCharacteristic_eq, movieDegree_eq_sum,
      movieDegree_eq_sum]
    simp [codeKinds, add_comm]

/-- **Degrees of movies of one cobordism.** A movie of drawn diagrams and a movie of codes that
present the same link cobordism, up to isotopy, have the same degree. -/
theorem degree_eq_movieDegree {F : Frame X} {G : Frame Y} {S : LinkCobordism F.link G.link}
    {m : Knot.Movie X Y} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)}
    (hm : m.Represents F J G S)
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
    (hT : S.toSlab.IsIsotopicRelBoundary T) {D D' : Canon.LinkDiagram}
    {V : D.Drawing F.link.toPeriodOne} {V' : D'.Drawing G.link.toPeriodOne}
    (M : Canon.LinkHomology.Movie T 0 V 1 V') : M.degree = movieDegree m := by
  rw [movieDegree_eq_eulerCharacteristic m F J G S hm,
    ← LinkCobordism.eulerCharacteristic_toSlab]
  exact Canon.LinkCobordism.degree_eq_eulerCharacteristic hT M

end Published3.Links
