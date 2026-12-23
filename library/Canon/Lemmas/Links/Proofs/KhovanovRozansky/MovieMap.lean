import Canon.Lemmas.SharedLemmasB.Proofs.MovieMap

/-!
# The maps of a movie in `sl(n)` link homology in two versions

A movie of a link cobordism has a map in the link homology of Khovanov and Rozansky, the composite
of the maps of its steps, up to non-zero factors. `KhovanovRozansky.IsStepMap` and
`KhovanovRozansky.IsMovieMap` define these maps for steps that record which darts and free loops of
a code become which. `Canon.LinkHomology.KhovanovRozansky.IsStepMap` and
`Canon.LinkHomology.KhovanovRozansky.IsMovieMap` define them for the steps of a movie of diagrams
drawn on the slices of a cobordism. For a step and for a movie that present one and the same
cobordism the two agree, between the isomorphisms `Canon.Bridge.KhovanovRozansky.homologyIso` of the
two link homologies.

The relations of a Reidemeister step do not always tell in which disc the move takes place: for a
curl on a circle without other crossings both loops of the figure eight may be removed. The maps for
codes admit each of these discs, the maps for drawn diagrams are those of the disc where the move is
drawn. So every map for drawn diagrams is one for codes, and the converse holds for all steps that
determine their disc: isotopies, births, deaths, saddles and those Reidemeister moves for which the
relations leave one disc.

## Main definitions

* `Published.Links.MovieMap.HasOneDisc`: a step of codes determines its disc.
* `Published.Links.MovieMap.IsClassOf`: the morphisms of the link homologies of codes that are given
  by maps for drawn diagrams.

## Main results

* `Published.Links.MovieMap.isStepMap_iff`, `Published.Links.MovieMap.exists_isStepMap_iff`: the
  maps of a step.
* `Published.Links.MovieMap.isMovieMap_iff`, `Published.Links.MovieMap.exists_movie`: the maps of a
  movie.
-/

noncomputable section

namespace Published.Links.MovieMap

open CategoryTheory
open scoped Manifold
open _root_.KhovanovRozansky (DiscMatching IsStepMap IsMovieMap homologyObject frameClass
  IsDressedClass exists_frameClass_eq_of_isShownBy isDressedClass_frameClass_of_isSaddleStep
  isStepMap_of_isShownBy isMovieMap_conj_frameClass)
open Canon.Bridge.KhovanovRozansky (homologyIso)
open Canon.LinkHomology (DressedStep)
open Canon.LinkHomology.KhovanovRozansky (GradedMap exists_isStepMap exists_isStepMap_relabel
  exists_isMovieMap exists_isCobordismMap cobordismClass_eq_of_movie
  cobordismClass_eq_of_matched_sweptOut)

variable {n : ℕ} {X Y : Σ P : Diagram.PD, P.Orientation}

/-! ### Steps and movies that determine their discs -/

/-- The step of codes determines the disc in which it changes the diagram. Only a Reidemeister move
can fail to do so. -/
def HasOneDisc (s : Knot.MovieStep X Y) : Prop :=
  s.kind = .reidemeister → ∀ L L' : DiscMatching X Y, L.IsMadeBy s → L'.IsMadeBy s → L'.HasDiscOf L

/-- Every step of the movie determines its disc. -/
def HasOneDiscs : ∀ {Z : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Z → Prop
  | _, @Quiver.Path.nil _ Knot.movieQuiver _ => True
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s => HasOneDiscs m ∧ HasOneDisc s

/-- A step that determines its disc has one map at most. -/
theorem isStepMap_unique {s : Knot.MovieStep X Y} (hs : HasOneDisc s)
    {φ ψ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsStepMap n s φ)
    (hψ : IsStepMap n s ψ) : φ = ψ := by
  obtain ⟨-, L, hL, ⟨g, f, hg, rfl, -, hf⟩, -⟩ := hφ
  obtain ⟨-, L', hL', -, huniq⟩ := hψ
  exact (huniq L hL (fun h => hs h L' L hL' hL) g f hg hf).symm

/-- A movie all of whose steps determine their discs has one map at most. -/
theorem isMovieMap_unique : ∀ {Z : Σ P : Diagram.PD, P.Orientation} {m : Knot.Movie X Z},
    HasOneDiscs m → ∀ {φ ψ : homologyObject n X ⟶ homologyObject n Z}, IsMovieMap n m φ →
      IsMovieMap n m ψ → φ = ψ
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, _, _, _, h, h' => h.trans h'.symm
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s, hm, _, _, h, h' => by
    obtain ⟨φ, χ, h₁, h₂, rfl⟩ := h
    obtain ⟨φ', χ', h₁', h₂', rfl⟩ := h'
    rw [isMovieMap_unique (m := m) hm.1 h₁ h₁', isStepMap_unique hm.2 h₂ h₂']

/-! ### Morphisms given by maps for drawn diagrams -/

variable {D D' : Canon.LinkDiagram}

/-- The morphism `ψ` between the link homologies of two codes is given by a map `χ` with the
property `P` between the homologies of two drawn diagrams. Relabellings identify these diagrams with
those of the codes, and `ψ` is the class of `χ` between the maps of the relabellings and the
isomorphisms of the two link homologies. -/
def IsClassOf (e : (X.1.toLinkDiagram X.2).Relabelling D) (P : GradedMap n D D' → Prop)
    (e' : D'.Relabelling (Y.1.toLinkDiagram Y.2)) (ψ : homologyObject n X ⟶ homologyObject n Y) :
    Prop :=
  ∃ ρ χ ρ', Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel e) ρ ∧ P χ ∧
    Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel e') ρ' ∧
    ψ = (homologyIso n X).inv ≫ (ρ.toProjHom ≫ χ.toProjHom ≫ ρ'.toProjHom) ≫ (homologyIso n Y).hom

variable {F : Knot.Frame X} {G : Knot.Frame Y} (hn : 0 < n)

include hn in
/-- The morphism of a cobordism that shows a step is a map of the step. -/
theorem isStepMap_frameClass {s : Knot.MovieStep X Y} {E : Knot.LinkCobordism F.link G.link}
    (h : s.IsShownBy F G E) :
    IsStepMap n s ((homologyIso n X).inv ≫ frameClass hn F G E ≫ (homologyIso n Y).hom) :=
  isStepMap_of_isShownBy hn (fun _ _ _ _ hk hs =>
    isDressedClass_frameClass_of_isSaddleStep hn hk hs) s F G E h

variable {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
  {W : D.Drawing F.link.toPeriodOne} {W' : D'.Drawing G.link.toPeriodOne}
  {e : (X.1.toLinkDiagram X.2).Relabelling D} {e' : D'.Relabelling (Y.1.toLinkDiagram Y.2)}

/-! ### The maps of a step -/

include hn in
/-- **The maps of a step agree.** Let the step `s` of codes and the step `t` of drawn diagrams show
one cobordism, between diagrams that are the same up to their names. Then the maps of `t` by
`Canon.LinkHomology.KhovanovRozansky.IsStepMap`, carried over by the isomorphisms of the two link
homologies, are maps of `s` by `KhovanovRozansky.IsStepMap`, and they are all maps of `s` if `s`
determines its disc. -/
theorem isStepMap_iff {s : Knot.MovieStep X Y} {E : Knot.LinkCobordism F.link G.link}
    (hs : s.IsShownBy F G E) (hT : E.toSlab.IsIsotopicRelBoundary T)
    {t : Canon.LinkHomology.MovieStep D D'} (ht : t.IsSweptOut T 0 1 W W')
    (h : F.toDrawing.IsMatched W e.crossing e.circle)
    (h' : W'.IsMatched G.toDrawing e'.crossing e'.circle)
    (ψ : homologyObject n X ⟶ homologyObject n Y) :
    (IsClassOf e (Canon.LinkHomology.KhovanovRozansky.IsStepMap n t) e' ψ → IsStepMap n s ψ) ∧
      (HasOneDisc s → (IsStepMap n s ψ ↔
        IsClassOf e (Canon.LinkHomology.KhovanovRozansky.IsStepMap n t) e' ψ)) := by
  have key (ψ) (hψ : IsClassOf e (Canon.LinkHomology.KhovanovRozansky.IsStepMap n t) e' ψ) :
      IsStepMap n s ψ := by
    obtain ⟨ρ, χ, ρ', hρ, hχ, hρ', rfl⟩ := hψ
    rw [← cobordismClass_eq_of_matched_sweptOut hn hT h h' ht hχ hρ hρ']
    exact isStepMap_frameClass hn hs
  refine ⟨key ψ, fun hd => ⟨fun hψ => ?_, key ψ⟩⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n e
  obtain ⟨χ, hχ⟩ := exists_isStepMap hn t
  obtain ⟨ρ', hρ', -⟩ := exists_isStepMap_relabel n e'
  exact ⟨ρ, χ, ρ', hρ, hχ, hρ', isStepMap_unique hd hψ (key _ ⟨ρ, χ, ρ', hρ, hχ, hρ', rfl⟩)⟩

/-- The morphism of a cobordism that shows a step of codes is given by the maps of a step of drawn
diagrams with the same relations. -/
theorem exists_frameClass_eq {s : Knot.MovieStep X Y} {E : Knot.LinkCobordism F.link G.link}
    (hs : s.IsShownBy F G E) :
    ∃ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2), μ.UnderliesOffTriangle s ∧
      ∀ ρ χ ρ', Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.pre) ρ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step χ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.post) ρ' →
        frameClass hn F G E = ρ.toProjHom ≫ χ.toProjHom ≫ ρ'.toProjHom := by
  obtain ⟨F', G', E', hr, he⟩ := exists_frameClass_eq_of_isShownBy hn hs
  rw [he]
  unfold Knot.MovieStep.IsRealizedBy at hr
  have key (hf : IsDressedClass s (frameClass hn F' G' E')) :
      ∃ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2), μ.UnderliesOffTriangle s ∧
      ∀ ρ χ ρ', Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.pre) ρ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step χ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.post) ρ' →
        frameClass hn F' G' E' = ρ.toProjHom ≫ χ.toProjHom ≫ ρ'.toProjHom := by
    obtain ⟨μ, ⟨h₁, h₂, h₃⟩, h₄⟩ := hf
    exact ⟨μ, ⟨h₁, fun x y => (h₂ x y).1, fun x y a b _ => (h₂ x y).2 ⟨a, b⟩, h₃⟩, h₄⟩
  cases hk : s.kind <;> rw [hk] at hr
  · exact key (Knot.IsIsotopyStep.isDressedClass hn hk hr)
  · obtain ⟨μ, V, V', h₀, h₁, hw, hμ⟩ := hr.exists_dressedStep hk
    exact ⟨μ, hμ, fun ρ χ ρ' hρ hχ hρ' =>
      cobordismClass_eq_of_matched_sweptOut hn (.refl _) h₀ h₁ hw hχ hρ hρ'⟩
  · exact key (Knot.IsBirthStep.isDressedClass hn hk hr)
  · exact key (Knot.IsDeathStep.isDressedClass hn hk hr)
  · exact key (isDressedClass_frameClass_of_isSaddleStep hn hk hr)

include hn in
/-- **Every step of codes has the maps of a step of drawn diagrams.** For each step `s` of codes
that a cobordism shows there is a step of drawn diagrams, with relabellings before and after it, of
the same kind and with the same relations, at most the darts of the triangle of a third move being
related to nothing by `s`. The maps of that step by `Canon.LinkHomology.KhovanovRozansky.IsStepMap`
are maps of `s` by `KhovanovRozansky.IsStepMap`, and all of them if `s` determines its disc. -/
theorem exists_isStepMap_iff {s : Knot.MovieStep X Y} {E : Knot.LinkCobordism F.link G.link}
    (hs : s.IsShownBy F G E) :
    ∃ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2), μ.UnderliesOffTriangle s ∧
      ∀ ψ, (IsClassOf μ.pre (Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step) μ.post ψ →
          IsStepMap n s ψ) ∧
        (HasOneDisc s → (IsStepMap n s ψ ↔
          IsClassOf μ.pre (Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step) μ.post ψ)) := by
  obtain ⟨μ, hμ, hf⟩ := exists_frameClass_eq hn hs
  have key (ψ) (hψ : IsClassOf μ.pre (Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step)
      μ.post ψ) : IsStepMap n s ψ := by
    obtain ⟨ρ, χ, ρ', hρ, hχ, hρ', rfl⟩ := hψ
    rw [← hf ρ χ ρ' hρ hχ hρ']
    exact isStepMap_frameClass hn hs
  refine ⟨μ, hμ, fun ψ => ⟨key ψ, fun hd => ⟨fun hψ => ?_, key ψ⟩⟩⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n μ.pre
  obtain ⟨χ, hχ⟩ := exists_isStepMap hn μ.step
  obtain ⟨ρ', hρ', -⟩ := exists_isStepMap_relabel n μ.post
  exact ⟨ρ, χ, ρ', hρ, hχ, hρ', isStepMap_unique hd hψ (key _ ⟨ρ, χ, ρ', hρ, hχ, hρ', rfl⟩)⟩

/-! ### The maps of a movie -/

/-- Every cobordism between two frames is, up to isotopy, swept out by a movie of drawn diagrams
that begins and ends with the diagrams of the frames, up to their names. -/
theorem exists_movie (S : Knot.LinkCobordism F.link G.link) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (D D' : Canon.LinkDiagram)
      (W : D.Drawing F.link.toPeriodOne) (W' : D'.Drawing G.link.toPeriodOne)
      (_ : Canon.LinkHomology.Movie T 0 W 1 W') (e : (X.1.toLinkDiagram X.2).Relabelling D)
      (e' : D'.Relabelling (Y.1.toLinkDiagram Y.2)), S.toSlab.IsIsotopicRelBoundary T ∧
      F.toDrawing.IsMatched W e.crossing e.circle ∧
      W'.IsMatched G.toDrawing e'.crossing e'.circle := by
  obtain ⟨-, J, e, e', h, h', -⟩ :=
    exists_isCobordismMap one_pos S.toSlab F.toDrawing G.toDrawing
  exact ⟨_, _, _, _, _, J.movie, e, e', J.isotopic, h, h'⟩

include hn in
/-- **The maps of a movie agree.** Let the movie `m` of codes and the movie `M` of drawn diagrams
present one cobordism, between diagrams that are the same up to their names. Then the maps of `M` by
`Canon.LinkHomology.KhovanovRozansky.IsMovieMap`, carried over by the isomorphisms of the two link
homologies, are maps of `m` by `KhovanovRozansky.IsMovieMap`, and they are all maps of `m` if the
steps of `m` determine their discs. -/
theorem isMovieMap_iff {S : Knot.LinkCobordism F.link G.link} {m : Knot.Movie X Y}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} (hm : m.Represents F J G S)
    (hT : S.toSlab.IsIsotopicRelBoundary T) (M : Canon.LinkHomology.Movie T 0 W 1 W')
    (h : F.toDrawing.IsMatched W e.crossing e.circle)
    (h' : W'.IsMatched G.toDrawing e'.crossing e'.circle)
    (ψ : homologyObject n X ⟶ homologyObject n Y) :
    (IsClassOf e (Canon.LinkHomology.KhovanovRozansky.IsMovieMap n M) e' ψ → IsMovieMap n m ψ) ∧
      (HasOneDiscs m → (IsMovieMap n m ψ ↔
        IsClassOf e (Canon.LinkHomology.KhovanovRozansky.IsMovieMap n M) e' ψ)) := by
  have key (ψ) (hψ : IsClassOf e (Canon.LinkHomology.KhovanovRozansky.IsMovieMap n M) e' ψ) :
      IsMovieMap n m ψ := by
    obtain ⟨ρ, χ, ρ', hρ, hχ, hρ', rfl⟩ := hψ
    rw [← cobordismClass_eq_of_movie hn hT M h h' hχ hρ hρ']
    exact isMovieMap_conj_frameClass hn (homologyIso n)
      (fun _ _ _ _ hs => isStepMap_frameClass hn hs) hm
  refine ⟨key ψ, fun hd => ⟨fun hψ => ?_, key ψ⟩⟩
  obtain ⟨ρ, hρ, -⟩ := exists_isStepMap_relabel n e
  obtain ⟨χ, hχ⟩ := exists_isMovieMap (n := n)
    (fun _ _ _ _ _ _ _ _ t _ _ _ _ _ => exists_isStepMap hn t) M subset_rfl
  obtain ⟨ρ', hρ', -⟩ := exists_isStepMap_relabel n e'
  exact ⟨ρ, χ, ρ', hρ, hχ, hρ', isMovieMap_unique hd hψ (key _ ⟨ρ, χ, ρ', hρ, hχ, hρ', rfl⟩)⟩

end Published.Links.MovieMap
