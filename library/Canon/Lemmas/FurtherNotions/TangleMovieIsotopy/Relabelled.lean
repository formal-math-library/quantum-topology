/-
Movies of relabellings as movies of surfaces in which nothing moves.
-/
import Canon.Lemmas.BarNatan.Ends.RelabelBack
import Canon.Lemmas.FurtherNotions.SurfaceMovie
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Discs
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Over

/-!
# Movies in which nothing moves

A movie of relabellings of link diagrams is the movie of a surface in which nothing moves.  If the names
are the old ones in the end, the movie shows the same as the movie without steps, over every disc.

## Main results

* `FurtherNotions.exists_isDiscAround`: every set of crossings of a diagram has a disc around it.
* `FurtherNotions.areIsotopicOver_nil`: movies of relabellings of link diagrams.
-/

open BarNatan Diagram Knot

namespace FurtherNotions

/-- Every set of crossings of a link diagram has a disc around it. -/
theorem exists_isDiscAround {X : OrientedTangleDiagram []} (F : Frame X.toCode)
    (P : Set (Fin X.numCrossings)) : ∃ D, IsDiscAround F P D := by
  obtain ⟨g, hg⟩ := exists_disc_around (p := fun c => F.dartPoint (c, 0))
    (fun c c' h => F.isMarking.2.2.2.2.1.injOn trivial trivial h) P
  exact ⟨_, ⟨g, rfl⟩, hg⟩

/-- Nothing moves in a stack of two cobordisms in which nothing moves. -/
theorem still_stack {n : ℕ} {L : Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) n} {S S' : LinkCobordism L L}
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ L.carrier) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, t) ∈ (S.stack S').carrier ↔ x ∈ L.carrier := by
  show (_ ∧ (x, 2 * t) ∈ S.carrier ∨ _ ∧ (x, 2 * t - 1) ∈ S'.carrier) ↔ _
  rw [hS, hS', ← or_and_right]
  exact and_iff_right (le_total _ _)

/-- A movie of relabellings of link diagrams is the movie of a surface in which nothing moves, between a
frame that shows the first diagram and the same frame with the names changed. -/
theorem exists_isMovieOf_of_renames {X Y : OrientedTangleDiagram []}
    {m : TangleMovie X Y} {f π} (h : m.Renames f π) {F : Frame X.toCode} (hF : X.IsPlaneRecord F) :
    ∃ (M : Movie X Y) (J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z))
      (g : Y.toCode.1.Dart → X.toCode.1.Dart)
      (hm : Y.toCode.1.IsMarking Y.toCode.2 F.diagram (fun d => F.comp (g d)) fun d => F.par (g d))
      (S : LinkCobordism F.link F.link),
      M.toTangle = m ∧ (∀ d, f (Sum.inr ⟨(g d).1, (g d).2⟩) = Sum.inr ⟨d.1, d.2⟩) ∧
        IsMovieOf M.toKnot F J (F.pull g π.symm hm) S ∧ M.HasPlaneFrames J ∧
        Y.IsPlaneRecord (F.pull g π.symm hm) ∧ ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ F.link.carrier := by
  induction h with
  | nil =>
    exact ⟨.nil X, [], id, F.isMarking, .cylinder _, rfl, fun _ => rfl,
      (isMovieOf_nil F F [] _).2 ⟨rfl, rfl, rfl⟩, Movie.hasPlaneFrames_nil.2 rfl, hF,
      fun _ _ => Iff.rfl⟩
  | @snoc Y Z m f π hm e r ρ h ih =>
    have hpiece : ∀ G : Frame Y.toCode, (MovieStep.relabel e r ρ h).toKnot.IsPiece G
        (G.rename h.isIsoVia h.out_dartEquiv ρ)
        (((LinkCobordism.cylinder G.link).stack (.cylinder _)).stack (.cylinder _)) := fun G =>
      ⟨G, G.rename h.isIsoVia h.out_dartEquiv ρ, .cylinder _, .cylinder _, .cylinder _,
        G.isPlanarIsotopy_cylinder,
        G.isIsotopyStep_rename h.isIsoVia h.out_dartEquiv ρ (s := (MovieStep.relabel e r ρ h).toKnot)
          (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => id) fun _ _ => id,
        Frame.isPlanarIsotopy_cylinder _, rfl⟩
    have hstill := still_stack (still_stack (L := F.link) (S := .cylinder _) (S' := .cylinder _)
      (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) (S' := .cylinder _) fun _ _ => Iff.rfl
    have hnames : ∀ (g : Y.toCode.1.Dart → X.toCode.1.Dart)
        (_ : ∀ d, f (Sum.inr ⟨(g d).1, (g d).2⟩) = Sum.inr ⟨d.1, d.2⟩) (d : Z.toCode.1.Dart),
        (TangleDiagram.relabel e r ∘ f) (Sum.inr ⟨(g (h.isIsoVia.dartEquiv.symm d)).1,
          (g (h.isIsoVia.dartEquiv.symm d)).2⟩) = Sum.inr ⟨d.1, d.2⟩ := fun g hg d => by
      refine (congrArg (TangleDiagram.relabel e r) (hg _)).trans ?_
      exact congrArg (fun d : Z.toCode.1.Dart => (Sum.inr ⟨d.1, d.2⟩ :
        ArcEnd (Fin Z.numCrossings) (fun _ => 4) 0)) (h.isIsoVia.dartEquiv.apply_symm_apply d)
    cases hm with
    | nil =>
      exact ⟨(Movie.nil X).snoc (.relabel e r ρ h), [], h.isIsoVia.dartEquiv.symm,
        F.isMarking_rename h.isIsoVia h.out_dartEquiv, _, rfl, hnames id fun _ => rfl,
        (isMovieOf_single _ _ _ _ _).2 ⟨rfl, hpiece F⟩,
        (Movie.hasPlaneFrames_single _).2 rfl, h.isPlaneRecord_frame hF, hstill⟩
    | @snoc W _ m f π hm e' r' ρ' h' =>
      obtain ⟨M, J, g, hG, S, hMt, hg, hJ, hp, hY, hS⟩ := ih
      let G := F.pull g (π.trans ρ').symm hG
      rcases M with _ | ⟨M, s'⟩
      · exact nomatch hMt
      · exact ⟨Movie.snoc (Movie.snoc M s') (.relabel e r ρ h), J ++ [⟨_, G⟩],
          fun d => g (h.isIsoVia.dartEquiv.symm d),
          G.isMarking_rename h.isIsoVia h.out_dartEquiv, S.stack _,
          congrArg (fun m => TangleMovie.snoc m (.relabel e r ρ h)) hMt, hnames g hg,
          (isMovieOf_snoc_snoc _ s'.toKnot _ _ _ _ _).2
            ⟨J, G, S, _, rfl, hJ, hpiece _, rfl⟩,
          (Movie.hasPlaneFrames_snoc_snoc M s' _).2 ⟨J, G, rfl, hY, hp⟩,
          h.isPlaneRecord_frame hY, still_stack hS hstill⟩

/-- A movie of relabellings of link diagrams that together change no name is the movie of a surface that
is isotopic, over a disc around any set of crossings, to the product of a link with the times. -/
theorem areIsotopicOver_nil {X : OrientedTangleDiagram []} {m : TangleMovie X X}
    {f π} (h : m.Renames f π) (hf : ∀ x, f x = x) (hπ : ∀ l, π l = l)
    (P : Set (Fin X.numCrossings)) : AreIsotopicOver P P m (.nil X) := by
  obtain ⟨F, hF⟩ := AdditionalLemmas.exists_isPlaneRecord X
  obtain ⟨M, J, g, hm, S, hM, hg, hJ, hp, -, hS⟩ := exists_isMovieOf_of_renames h hF
  obtain rfl : g = id := funext fun d => by
    have h1 := Sum.inr_injective ((hf _).symm.trans (hg d))
    exact Prod.ext (congrArg Sigma.fst h1) (eq_of_heq (Sigma.mk.inj h1).2)
  obtain rfl : π = Equiv.refl _ := Equiv.ext hπ
  obtain ⟨D, hD⟩ := exists_isDiscAround F P
  exact ⟨M, .nil X, D, F, F, S, .cylinder _, J, [], hM, rfl, hD, hD, hF, hF, hJ, hp,
    (isMovieOf_nil F F [] _).2 ⟨rfl, rfl, rfl⟩, Movie.hasPlaneFrames_nil.2 rfl,
    isotopicOver_of_still hS fun _ _ => Iff.rfl⟩

end FurtherNotions
