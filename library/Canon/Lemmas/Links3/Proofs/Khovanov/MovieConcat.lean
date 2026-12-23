/-
The concatenation of movies of drawn diagrams and of movies of records.
-/
import Canon.BarNatan.MovieCode
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie
import Canon.Published3.Khovanov.MovieConcat

/-!
# Movies one after the other

A movie in the proofs, `Canon.LinkHomology.Movie`, consists of diagrams drawn on the slices of a
link cobordism; the official `BarNatan.Movie` consists of records of diagrams.  The first shows the
second if each step of the records is underlain, in turn, by a relabelling, a step and a relabelling
of the drawings.

## Main definitions and results

In the namespace `Published3.Links.MovieConcat`:

* `Shows`: a movie of drawings shows a movie of records.
* `shows_append`: two movies of drawings one after the other show the concatenation of the movies of
  records that they show.
* `exists_shows_saddle`: a movie of one saddle is shown by a movie of drawings.
-/

noncomputable section

open BarNatan Canon.LinkHomology

namespace Published3.Links.MovieConcat

/-- The link diagram of a record. -/
abbrev code (X : OrientedTangleDiagram []) : Canon.LinkDiagram :=
  X.toCode.1.toLinkDiagram X.toCode.2

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}

/-- A movie of drawn diagrams **shows** a movie of records: for every step of the second, in order,
it has a relabelling, a step and a relabelling that underlie this step. -/
inductive Shows {X : OrientedTangleDiagram []} {L : Canon.Link} {a : ℝ} {V : (code X).Drawing L} :
    ∀ {Y : OrientedTangleDiagram []} {L' : Canon.Link} {b : ℝ} {V' : (code Y).Drawing L'},
      Canon.LinkHomology.Movie T a V b V' → BarNatan.Movie X Y → Prop
  /-- The movie without steps shows the movie without steps. -/
  | nil : Shows (.nil V) (.nil X)
  /-- One more step. -/
  | snoc {Y Z : OrientedTangleDiagram []} {L' M M' N : Canon.Link} {b c d e : ℝ}
      {V' : (code Y).Drawing L'} {m : Canon.LinkHomology.Movie T a V b V'} {r : BarNatan.Movie X Y}
      (h : Shows m r) (s : BarNatan.MovieStep Y Z) (μ : DressedStep (code Y) (code Z))
      (hμ : μ.Underlies s.toKnot) {W : μ.source.Drawing M} {W' : μ.target.Drawing M'}
      {V'' : (code Z).Drawing N} (hbc : b < c) (hcd : c < d) (hde : d < e)
      (hM : T.IsSliceAt c M) (hM' : T.IsSliceAt d M') (hN : T.IsSliceAt e N)
      (h₁ : (MovieStep.relabel μ.pre).IsSweptOut T b c V' W)
      (h₂ : μ.step.IsSweptOut T c d W W')
      (h₃ : (MovieStep.relabel μ.post).IsSweptOut T d e W' V'') :
      Shows (((m.cons _ hbc hM h₁).cons _ hcd hM' h₂).cons _ hde hN h₃) (r.snoc s)

/-- **Concatenation.**  If two movies of drawn diagrams show movies of records, then the two, one
after the other, show the concatenation of the movies of records. -/
theorem shows_append {X Y Z : OrientedTangleDiagram []} {L L' L'' : Canon.Link} {a b c : ℝ}
    {V : (code X).Drawing L} {V' : (code Y).Drawing L'} {V'' : (code Z).Drawing L''}
    {m : Canon.LinkHomology.Movie T a V b V'} {m' : Canon.LinkHomology.Movie T b V' c V''}
    {r : BarNatan.Movie X Y} {r' : BarNatan.Movie Y Z} (h : Shows m r) (h' : Shows m' r') :
    Shows (m.append m') (Published3.Movie.concat r r') := by
  induction h' with
  | nil => exact h
  | snoc _ s μ hμ hbc hcd hde hM hM' hN h₁ h₂ h₃ ih =>
    simp only [Canon.LinkHomology.Movie.append]
    exact ih.snoc s μ hμ hbc hcd hde hM hM' hN h₁ h₂ h₃

/-- A movie of one saddle that presents a link cobordism is shown by a movie of drawings of an
isotopic cobordism. -/
theorem exists_shows_saddle {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}
    {G : Knot.Frame Y.toCode} {E : Knot.LinkCobordism F.link G.link} (s : BarNatan.MovieStep X Y)
    (hk : s.toKnot.kind = .saddle) (hs : Knot.IsSaddleStep F G E s.toKnot) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne)
      (m : Canon.LinkHomology.Movie T 0 F.toDrawing 1 G.toDrawing),
      E.toSlab.IsIsotopicRelBoundary T ∧ Shows m ((BarNatan.Movie.nil X).snoc s) := by
  obtain ⟨T, a, c, C, band, L, L', V, V', pre, post, hT, ha, hac, hc, hL, hL', h₁, h₂, h₃, h⟩ :=
    hs.exists_underlies hk
  exact ⟨T, _, hT, Shows.nil.snoc s _ h ha hac hc hL hL' T.slice_one h₁ h₂ h₃⟩

end Published3.Links.MovieConcat
