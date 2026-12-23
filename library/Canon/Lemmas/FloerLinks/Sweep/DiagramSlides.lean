/-
Dots carried along chain maps of diagrams with marked crossings.
-/
import Canon.Lemmas.FloerLinks.Sweep.ComponentMatrices
import Canon.Lemmas.FloerLinks.Sweep.DotSlide
import Canon.Lemmas.FloerLinks.Sweep.Marked
import Canon.Lemmas.FloerLinks.Sweep.SlideAlgebra

/-!
# Dots along a movie with marked crossings

The coloured resolutions of a diagram with some crossings marked form a marked complex.  A chain
map that lowers the degree of no marked crossing is a marked map, and a dot is carried past a
crossing that is not marked.  Where all crossings are marked, the degree is the sum of the marks.

* `FloerLinks.Sweep.markedDiagram`: the marked complex.
* `FloerLinks.Sweep.isMarkedMap_componentEntries`: monotone chain maps are marked.
* `FloerLinks.Sweep.slidesTo_left`, `FloerLinks.Sweep.slidesTo_right`: the two strands.
* `FloerLinks.Sweep.degree_eq_sum_mark`: all crossings marked.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' : DrawnDiagram} {α : Type*} {m : α → Fin D.numCrossings}
  {m' : α → Fin D'.numCrossings} {c : Fin D.numCrossings}

/-- The coloured resolutions with the degrees at the marked crossings. -/
def markedDiagram (N : ℕ) (D : DrawnDiagram) (m : α → Fin D.numCrossings) :
    MarkedComplex (RatFunInt N) α (Coloured N D) where
  degree x := D.stateDegree x.1
  mark a x := crossingDegree D (m a) x.1
  boundary := ∑ c, stepEntries N D c

/-- **A monotone chain map is a marked map.** -/
theorem isMarkedMap_componentEntries {d : ℤ} (f : GradedChainMap N D D' d)
    (hf : ∀ a, IsMonotone (crossingDegree D (m a)) (crossingDegree D' (m' a)) f.component) :
    IsMarkedMap (markedDiagram N D m) (markedDiagram N D' m') (componentEntries f) where
  comm := componentEntries_comm f
  degree _ _ h := stateDegree_of_componentEntries h
  mark _ _ h a := (hf a).le (component_ne_zero h)

/-- The homotopy of a slide at a crossing that is not marked. -/
theorem isMarkedHomotopy_slideHomotopy (hD : D.IsUncoloured) (hc : ∀ a, m a ≠ c) :
    IsMarkedHomotopy (markedDiagram N D m) (markedDiagram N D m) (slideHomotopy N D c) where
  degree _ _ h := (D.stateDegree_step (eq_of_slideHomotopy_ne_zero hD h)).symm
  mark _ _ h a := le_of_eq <| by
    simp only [markedDiagram, crossingDegree, (eq_of_slideHomotopy_ne_zero hD h).1 (m a) (hc a)]

/-- **The strand that enters on the left** carries a dot past a crossing that is not marked. -/
theorem slidesTo_left (hD : D.IsUncoloured) (hc : ∀ a, m a ≠ c) :
    SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1
      (fun x => dotValue x (.inr (c, 0))) fun x => dotValue x (.inr (c, 6)) :=
  slidesTo_one (isMarkedHomotopy_slideHomotopy hD hc) (dotSlide hD c)

/-- **The strand that enters on the right** does too. -/
theorem slidesTo_right (hD : D.IsUncoloured) (hc : ∀ a, m a ≠ c) :
    SlidesTo (markedDiagram N D m) (markedDiagram N D m) 1
      (fun x => dotValue x (.inr (c, 1))) fun x => dotValue x (.inr (c, 7)) := by
  have h := isMarkedHomotopy_slideHomotopy (N := N) (m := m) hD hc
  refine slidesTo_one (H := -slideHomotopy N D c)
    ⟨fun x y hne => h.degree x y fun h0 => hne (by rw [Matrix.neg_apply, h0, neg_zero]),
      fun x y hne => h.mark x y fun h0 => hne (by rw [Matrix.neg_apply, h0, neg_zero])⟩ ?_
  simp only [dotValue_otherStrand hD, Matrix.mul_neg, Matrix.neg_mul, ← neg_add]
  rw [show (markedDiagram N D m).boundary = ∑ d, stepEntries N D d from rfl, dotSlide hD c,
    Matrix.diagonal_neg]

/-- **All crossings marked.**  The degree is the sum of the marks. -/
theorem degree_eq_sum_mark [Fintype α] (hm : Function.Bijective m) (x : Coloured N D) :
    (markedDiagram N D m).degree x = ∑ a, (markedDiagram N D m).mark a x :=
  (stateDegree_eq_sum x.1).trans (hm.sum_comp fun c => crossingDegree D c x.1).symm

end FloerLinks.Sweep
