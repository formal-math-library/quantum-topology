import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.FurtherTheory.ChartedSphere.TwoLines
import Canon.Lemmas.FurtherTheory.DefectColours.States

/-!
# A 2-morphism of two lines from a bulk to itself

The line on which a surface begins followed by the one on which it ends goes from the empty word to
itself, so it meets itself in every composition.

## Main results

* `FurtherTheory.DefectColours.exists_two_lines`.
-/

open DefectTQFT

namespace FurtherTheory.DefectColours

/-- Two lines on which a surface begins and ends form a 2-morphism of the empty word to itself,
unchanged by whiskering with the empty word, and presentations of the diagrams exist. -/
theorem exists_two_lines :
    ∃ (A : AdjacencyReading ChartedSphere.strips) (a : A.data.D3)
      (S : StepSequence (LineLabel (D := A.data)) (SurfaceWord.id (D := A.data) a)
        (SurfaceWord.id (D := A.data) a)),
      S.gens.length = 2 ∧
        S.box (StepSequence.nil (f := SurfaceWord.id (D := A.data) a)) = S ∧
        StepSequence.box (.nil (f := SurfaceWord.id (D := A.data) a)) S = S ∧
        Nonempty (Presentation (LineLabel.glyph (A := A))) := by
  obtain ⟨A, a, g, l, l', -⟩ := ChartedSphere.exists_strip
  let w := SurfaceWord.id (D := A.data) a
  let s : Step LineLabel w g := ⟨a, a, w, w, g, w, l, rfl, (SurfaceWord.comp_id g).symm⟩
  let s' : Step LineLabel g w := ⟨a, a, w, g, w, w, l', (SurfaceWord.comp_id g).symm, rfl⟩
  refine ⟨A, a, (StepSequence.single s).cons s', rfl, ?_, ?_,
    nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))⟩
  · -- the middle word of the whiskered sequence is `g.comp w`, equal to `g` as lists only
    have key : ∀ (h : SurfaceWord A.data a a), h = g → ∀ (h₁ : w = w.comp (w.comp w))
        (h₂ : h = w.comp (g.comp w)) (h₃ : h = w.comp (g.comp w)) (h₄ : w = w.comp (w.comp w)),
        (StepSequence.single (G := LineLabel) (g := h) ⟨a, a, w, w, g, w, l, h₁, h₂⟩).cons
            ⟨a, a, w, g, w, w, l', h₃, h₄⟩ = (StepSequence.single s).cons s' := by
      intro h e
      subst e
      intros
      rfl
    exact key (g.comp w) (SurfaceWord.comp_id g) rfl rfl rfl rfl
  · rfl

end FurtherTheory.DefectColours
