/-
Induction along the steps of a capping movie.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Induction along a capping movie

A property of cobordisms that isotopies relative to the boundary keep, and that is not lost when the
elementary cobordism of an isotopy or of a death is put on top, passes from the cobordisms presented
by a movie to those presented by that movie followed by a capping movie.

## Main results

* `FurtherNotions.HaydenSundberg.represents_comp_induction`.
-/

open Diagram Knot Knot.HaydenSundberg

namespace FurtherNotions.HaydenSundberg

variable {X Y Z : Σ P : PD, P.Orientation}

/-- A cobordism presented by a movie with a last step is cut before that step. -/
theorem exists_stack_of_represents_snoc {m : Knot.Movie X Y} {s : MovieStep Y Z} {F : Frame X}
    {J : List (Σ W : Σ P : PD, P.Orientation, Frame W)} {H : Frame Z}
    {S : LinkCobordism F.link H.link} (h : (m.snoc s).Represents F J H S) :
    ∃ (J' : List (Σ W : Σ P : PD, P.Orientation, Frame W)) (G : Frame Y)
      (T : LinkCobordism F.link G.link) (E : LinkCobordism G.link H.link),
      m.Represents F J' G T ∧ s.IsShownBy G H E ∧ S.IsotopicB (T.stack E) := by
  rcases m with _ | ⟨m, s'⟩
  · exact ⟨[], F, LinkCobordism.cylinder F.link, S,
      (Movie.represents_nil F F [] _).2 ⟨rfl, rfl, FurtherTheory.isotopicB_self _⟩,
      ((Movie.represents_single s F J H S).1 h).2, LinkCobordism.isotopic_cylinder_stack S⟩
  · obtain ⟨J', G, T, E, -, h₁, h₂, hiso⟩ := (Movie.represents_snoc_snoc m s' s F J H S).1 h
    exact ⟨J', G, T, E, h₁, h₂, hiso⟩

/-- **Induction along a capping movie** that follows some movie. -/
theorem represents_comp_induction {F : Frame X}
    {P : ∀ {W : Σ P : PD, P.Orientation} (G : Frame W), LinkCobordism F.link G.link → Prop}
    (isotopic : ∀ {W : Σ P : PD, P.Orientation} {G : Frame W} {S T : LinkCobordism F.link G.link},
      S.IsotopicB T → P G T → P G S)
    (step : ∀ {V W : Σ P : PD, P.Orientation} {G : Frame V} {H : Frame W}
      {S : LinkCobordism F.link G.link} {E : LinkCobordism G.link H.link} {s : MovieStep V W},
      s.kind = .isotopy ∨ s.kind = .reidemeister ∨ s.kind = .death → s.IsRealizedBy G H E →
        P G S → P H (S.stack E))
    {m : Knot.Movie X Y} (start : ∀ (J : List (Σ W : Σ P : PD, P.Orientation, Frame W))
      (G : Frame Y) (S : LinkCobordism F.link G.link), m.Represents F J G S → P G S)
    {m' : Knot.Movie Y Z} (hm' : IsCappingMovie m') :
    ∀ {J : List (Σ W : Σ P : PD, P.Orientation, Frame W)} {H : Frame Z}
      {S : LinkCobordism F.link H.link},
      Movie.Represents (@Quiver.Path.comp _ movieQuiver _ _ _ m m') F J H S → P H S := by
  induction m' with
  | nil => exact fun h => start _ _ _ h
  | cons m' s ih =>
    intro J H S h
    unfold IsCappingMovie at hm'
    obtain ⟨J', G, T, E, hT, ⟨F', G', I, E', I', hI, hE, hI', hEiso⟩, hiso⟩ :=
      exists_stack_of_represents_snoc h
    have planar : ∀ {W : Σ P : PD, P.Orientation} {G G' : Frame W}
        {S : LinkCobordism F.link G.link} {I : LinkCobordism G.link G'.link},
        IsPlanarIsotopy G G' I → P G S → P G' (S.stack I) :=
      step (s := (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)) (.inl rfl)
    refine isotopic ?_ (planar hI' (step hm'.2 hE (planar hI (ih hm'.1 hT))))
    exact FurtherTheory.isotopicB_compose (FurtherTheory.isotopicB_compose hiso
      (LinkCobordism.IsotopicB.stack_right T hEiso)) (FurtherTheory.isotopicB_compose
        (LinkCobordism.isotopic_stack_assoc T (I.stack E') I').symm
        (LinkCobordism.IsotopicB.stack_left (LinkCobordism.isotopic_stack_assoc T I E').symm I'))

end FurtherNotions.HaydenSundberg
