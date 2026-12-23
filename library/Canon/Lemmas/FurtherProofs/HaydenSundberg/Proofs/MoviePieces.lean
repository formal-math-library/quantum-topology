/-
Cobordisms presented by movies are cut between the steps.
-/
import Canon.Bridge.Proofs.Knot.Movie.RepresentsComp
import Canon.Knot.BallSurface.HaydenSundberg

/-!
# Cutting presented cobordisms

A cobordism presented by two movies one after the other is, up to an isotopy relative to the
boundary, a cobordism presented by the first one below a cobordism presented by the second one.
So what a capping movie presents has every property that products, planar isotopies, Reidemeister
moves and deaths have and that isotopies and stacks keep.

## Main results

* `FurtherProofs.HaydenSundberg.exists_of_represents_comp`;
* `FurtherProofs.HaydenSundberg.induction_of_isCappingMovie`.
-/

open Knot Knot.HaydenSundberg

namespace FurtherProofs.HaydenSundberg

variable {X Y Z : Σ P : Diagram.PD, P.Orientation}

/-- A cobordism presented by a movie with a last step is cut before that step. -/
theorem exists_of_represents_snoc {m : Knot.Movie X Y} {s : MovieStep Y Z} {F : Frame X}
    {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)} {H : Frame Z}
    {S : LinkCobordism F.link H.link} (h : (m.snoc s).Represents F J H S) :
    ∃ (J' : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)) (G : Frame Y)
      (S₁ : LinkCobordism F.link G.link) (E : LinkCobordism G.link H.link),
      m.Represents F J' G S₁ ∧ s.IsShownBy G H E ∧ S.IsotopicB (S₁.stack E) := by
  rcases m with _ | ⟨m, s'⟩
  · exact ⟨[], F, LinkCobordism.cylinder F.link, S,
      (Movie.represents_nil F F [] _).2 ⟨rfl, rfl, (LinkCobordism.isotopic_stack_cylinder _).comp
        (LinkCobordism.isotopic_stack_cylinder _).symm⟩,
      ((Movie.represents_single s F J H S).1 h).2, LinkCobordism.isotopic_cylinder_stack S⟩
  · obtain ⟨J', G, S₁, E, -, h₁, h₂, hiso⟩ := (Movie.represents_snoc_snoc m s' s F J H S).1 h
    exact ⟨J', G, S₁, E, h₁, h₂, hiso⟩

/-- A cobordism presented by two movies one after the other is cut between them. -/
theorem exists_of_represents_comp {m : Knot.Movie X Y} {F : Frame X} (m' : Knot.Movie Y Z) :
    ∀ {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)} {H : Frame Z}
      {S : LinkCobordism F.link H.link},
      Movie.Represents (@Quiver.Path.comp _ movieQuiver _ _ _ m m') F J H S →
      ∃ (J₁ J₂ : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)) (G : Frame Y)
        (S₁ : LinkCobordism F.link G.link) (S₂ : LinkCobordism G.link H.link),
        m.Represents F J₁ G S₁ ∧ m'.Represents G J₂ H S₂ ∧ S.IsotopicB (S₁.stack S₂) := by
  induction m' with
  | nil =>
    intro J H S h
    exact ⟨J, [], H, S, LinkCobordism.cylinder H.link, h,
      (Movie.represents_nil H H [] _).2 ⟨rfl, rfl, (LinkCobordism.isotopic_stack_cylinder _).comp
        (LinkCobordism.isotopic_stack_cylinder _).symm⟩, LinkCobordism.isotopic_stack_cylinder S⟩
  | cons m' s ih =>
    intro J H S h
    obtain ⟨J', K, A, E, hA, hE, hiso⟩ := exists_of_represents_snoc h
    obtain ⟨J₁, J₂, G, S₁, S₂, h₁, h₂, hiso'⟩ := ih hA
    obtain ⟨J₃, h₃⟩ := h₂.comp ((Movie.nil _).snoc s) ((Movie.represents_single s K [] H E).2
      ⟨rfl, hE⟩)
    exact ⟨J₁, J₃, G, S₁, S₂.stack E, h₁, h₃, hiso.comp
      ((hiso'.stack_left E).comp (LinkCobordism.isotopic_stack_assoc S₁ S₂ E))⟩

/-- **Induction along a capping movie.**  A property of cobordisms between frames that isotopies
relative to the boundary and stacks keep, and that the products and the elementary cobordisms of
planar isotopies, Reidemeister moves and deaths have, holds of what a capping movie presents. -/
theorem induction_of_isCappingMovie
    {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
      LinkCobordism F.link G.link → Prop}
    (product : ∀ {X : Σ P : Diagram.PD, P.Orientation} (F : Frame X),
      P F F (LinkCobordism.cylinder F.link))
    (step : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
      {E : LinkCobordism F.link G.link} {s : MovieStep X Y},
      s.kind = .isotopy ∨ s.kind = .reidemeister ∨ s.kind = .death → s.IsRealizedBy F G E →
        P F G E)
    (stack : ∀ {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}
      {S : LinkCobordism F.link G.link} {T : LinkCobordism G.link H.link},
      P F G S → P G H T → P F H (S.stack T))
    (isotopic : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
      {S T : LinkCobordism F.link G.link}, S.IsotopicB T → P F G T → P F G S)
    {m : Knot.Movie X Y} (hm : IsCappingMovie m) {F : Frame X} :
    ∀ {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)} {G : Frame Y}
      {S : LinkCobordism F.link G.link}, m.Represents F J G S → P F G S := by
  have planar : ∀ {W : Σ P : Diagram.PD, P.Orientation} {F G : Frame W}
      {I : LinkCobordism F.link G.link}, IsPlanarIsotopy F G I → P F G I := fun h =>
    step (s := (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False)) (.inl rfl) h
  induction m with
  | nil =>
    intro J G S h
    obtain ⟨-, rfl, hiso⟩ := (Movie.represents_nil F G J S).1 h
    exact isotopic hiso (product F)
  | cons m s ih =>
    intro J H S h
    unfold IsCappingMovie at hm
    obtain ⟨J', G, S₁, E, h₁, ⟨F', G', I, E', I', hI, hE, hI', hiso'⟩, hiso⟩ :=
      exists_of_represents_snoc h
    exact isotopic hiso (stack (ih hm.1 h₁) (isotopic hiso' (stack (stack (planar hI)
      (step hm.2 hE)) (planar hI'))))

end FurtherProofs.HaydenSundberg
