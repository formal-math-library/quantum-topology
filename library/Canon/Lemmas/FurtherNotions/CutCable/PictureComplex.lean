/-
The complex that the picture of a coloured link diagram represents.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.FurtherNotions.CutCable.Arcs

/-!
# The complex of a cut cable

In the picture of a coloured link diagram each crossing is a pair of smoothings with a saddle
between them, and each box holds a categorified Jones–Wenzl projector.  The complex that the picture
represents is the coloured complex of the diagram.  With straight strands in the boxes it is the
complex of the cable, and so it is up to homotopy equivalence when all colours are one, as the
strand is the projector on one strand.

## Main definitions

* `FurtherNotions.CutCable.cableComplex`: the complex of the cable.
* `FurtherNotions.CutCable.pictureHoles`: what is put into the holes of a picture.
* `FurtherNotions.CutCable.pictureComplex`: the complex that the picture represents.

## Main results

* `FurtherNotions.CutCable.pictureComplex_eq`: it is the coloured complex.
* `FurtherNotions.CutCable.nonempty_iso_cableComplex`: straight strands give the cable back.
* `FurtherNotions.CutCable.nonempty_homotopyEquiv_cableComplex`: colour one is the link itself.
-/

namespace FurtherNotions.CutCable

open BarNatan CategoryTheory Diagram Diagram.PD

variable (R : Type) [CommRing R] {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k)
  (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) {c : ComplexShape ℤ} (hc : StepsByOne c)

/-- The complex of the cable: the crossings are replaced by their smoothings and saddles. -/
noncomputable def cableComplex : HomologicalComplex (Mat_ (ShiftedDotted R 0)) c :=
  (ArcDiagram.ofPD (P.cable (colourMult e n))).aboveComplexOp (ArcDiagram.isDrawable_ofPD _) hc
    (fun x => crossingHole R (rel_next_of_stepsByOne hc 0) ((P.cable (colourMult e n)).oddOver x))
    fun _ => boundedAbove_crossingHole R _ _

variable {e n} in
/-- What is put into the holes of a picture: into that of a crossing its two smoothings with their
saddle, as the strand on top says, and into a box the projector on its strands. -/
noncomputable def pictureHoles (D : BoxedDiagram o e n) {r : ℕ} (l : Fin r → ℕ) :
    ∀ i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin r,
      HomologicalComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) l i))) c
  | Sum.inl x => crossingHole R (rel_next_of_stepsByOne hc 0) (D.2 x)
  | Sum.inr j => categorifiedProjector R hc (l j)

variable {e n} in
/-- They are bounded above. -/
theorem boundedAbove_pictureHoles (D : BoxedDiagram o e n) {r : ℕ} (l : Fin r → ℕ) :
    ∀ i, boundedAbove (pictureHoles R hc D l i)
  | Sum.inl _ => boundedAbove_crossingHole R _ _
  | Sum.inr _ => boundedAbove_categorifiedProjector R hc _

variable {n} in
/-- The complex that the picture at the marked points `Ω` represents. -/
noncomputable def pictureComplex {r : ℕ} {l : Fin r → ℕ} (Ω : MarkedPoints o (colourMult e n) l) :
    HomologicalComplex (Mat_ (ShiftedDotted R 0)) c :=
  ((cutCable e n).1 Ω).aboveComplexOp (isDrawable Ω) hc
    (pictureHoles R hc (cutCable (o := o) e n) l) (boundedAbove_pictureHoles R hc _ l)

/-- **It is the coloured complex**: nothing else of the cable enters into that. -/
theorem pictureComplex_eq {r : ℕ} {l : Fin r → ℕ} (Ω : MarkedPoints o (colourMult e n) l) :
    pictureComplex R e hc Ω = colouredComplex R e n hn cut hc ⟨r, l, Ω⟩ := by
  have key : cableHoles R (P.cable (colourMult e n)) l (rel_next_of_stepsByOne hc 0)
      (fun j => categorifiedProjector R hc (l j)) =
        pictureHoles R hc (cutCable (o := o) e n) l := funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  simp only [pictureComplex, colouredComplex, key]

/-- **Straight strands in all boxes give the cable back**, when the crossings of the cable are put
into the other holes, with the strands above and below that they have there. -/
theorem nonempty_iso_cableComplex :
    Nonempty ((cutCable e n hn cut).aboveComplexOp (isDrawable_cutCable e n hn cut) hc
        (cableHoles R (P.cable (colourMult e n)) n (rel_next_of_stepsByOne hc 0) fun j =>
          diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (n j))))
        (boundedAbove_cableHoles R _ n _ fun _ => boundedAbove_diagramComplex R c _) ≅
      cableComplex R e n hc) := by
  simp only [ArcDiagram.aboveComplexOp, cutCable_eq]
  exact nonempty_boundedAboveOperation_cutBands_id hc _ (isParallel_cutBand e n hn cut).isCut _
    (cable_loops_eq_sum_cutBand e n hn cut)
    (cableHoles R _ n _ fun j =>
      diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (n j)))) _ fun _ => rfl

/-- On one strand the strand is a categorified projector. -/
theorem isCategorifiedProjector_strand [Nontrivial R] :
    IsCategorifiedProjector (R := R) (n := 1) hc
      (diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1))) where
  isZero_of_pos p hp := HomologicalComplex.isZero_single_obj_X _ 0 _ p hp.ne'
  subsingleton_zero := by
    obtain ⟨x, -, -, hx⟩ := diagramComplex_summands (R := R) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1))
    exact ⟨fun a b => eq_of_heq (Sigma.mk.inj ((hx ⟨0, a⟩).trans (hx ⟨0, b⟩).symm)).2⟩
  exists_identity := by
    obtain ⟨x, h0, hX, hx⟩ := diagramComplex_summands (R := R) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1))
    refine ⟨x, h0, congrArg ShiftedDotted.shift hX, ?_, fun y hy => absurd (hx y) hy⟩
    rw [hX]
    exact ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩
  shift_nonneg _ y := by
    obtain ⟨x, -, hX, hx⟩ := diagramComplex_summands (R := R) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1))
    obtain rfl : y = x := hx y
    exact (congrArg ShiftedDotted.shift hX).ge
  shift_nonpos _ y := by
    obtain ⟨x, -, hX, hx⟩ := diagramComplex_summands (R := R) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1))
    obtain rfl : y = x := hx y
    exact (congrArg ShiftedDotted.shift hX).le
  cap_contractible i h := absurd h (by omega)
  cup_contractible i h := absurd h (by omega)

/-- **Colour one is the link itself**: the projector on one strand is the strand, so with projectors
in the boxes the complex is that of the cable with one strand for each component. -/
theorem nonempty_homotopyEquiv_cableComplex [Nontrivial R] (hn : ∀ _ : Fin k, 0 < 1) :
    Nonempty (HomotopyEquiv (pictureComplex R e hc (cutMarks e _ hn cut))
      (cableComplex R e (fun _ => 1) hc)) := by
  obtain ⟨f⟩ : Nonempty (HomotopyEquiv ((cutCable e (fun _ => 1) hn cut).aboveComplexOp
      (isDrawable_cutCable e _ hn cut) hc
        (cableHoles R (P.cable (colourMult e fun _ => 1)) _ (rel_next_of_stepsByOne hc 0) fun _ =>
          diagramComplex R c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1)))
        (boundedAbove_cableHoles R _ _ _ fun _ => boundedAbove_diagramComplex R c _))
      (colouredComplex R e (fun _ => 1) hn cut hc)) :=
    nonempty_homotopyEquiv_boundedAboveOperation _ _
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable e _ hn cut)) hc fun
      | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
      | Sum.inr _ => (isCategorifiedProjector_strand R hc).nonempty_homotopyEquiv
          (isCategorifiedProjector_categorifiedProjector R hc 1)
  obtain ⟨g⟩ := nonempty_iso_cableComplex R e (fun _ => 1) hn cut hc
  rw [pictureComplex_eq R e _ hn cut hc (cutMarks _ _ _ _)]
  exact ⟨f.symm.trans (HomotopyEquiv.ofIso g)⟩

end FurtherNotions.CutCable
