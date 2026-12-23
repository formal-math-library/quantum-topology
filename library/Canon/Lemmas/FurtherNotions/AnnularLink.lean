/-
Annular tangles in generic position and annular diagrams up to isotopy.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Adjoint
import Canon.Lemmas.FurtherNotions.AnnularLink.Stack

/-!
# Annular tangles and annular diagrams

An annular Temperley–Lieb tangle between rectangles in generic position draws an annular diagram up
to isotopy between circles with numbered points, and some circles that bound discs. Isotopy, gluing,
the radial tangle and turning inside out agree, every shaded diagram is drawn, and tangles without
such circles are isotopic if they draw the same diagram.

## Main results

* `FurtherNotions.AnnularLink.exists_shadedDiagram`: the two notions agree.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB

/-- **Annular tangles in generic position are drawings of shaded annular diagrams.** Each tangle has
a shaded diagram and a number of circles that bound discs: isotopic tangles have the same ones,
removing such a circle lowers the number only, the radial tangle is radial, gluing is composition,
turning inside out is reflection, every shaded diagram is that of a tangle without such circles, and
this tangle is determined up to isotopy. -/
theorem exists_shadedDiagram :
    ∃ F : ∀ {a b : ShadedObj}, AnnularTLTangle a b → ShadedDiagram a b × ℕ,
      (∀ {a b : ShadedObj} (T T' : AnnularTLTangle a b), T.IsIsotopic T' → F T = F T') ∧
      (∀ {a b : ShadedObj} (T T' : AnnularTLTangle a b), T.IsCircleRemoval T' →
        F T = ((F T').1, (F T').2 + 1)) ∧
      (∀ a : ShadedObj, (F (AnnularTLTangle.id a)).1.1 = Diagram.id a.size) ∧
      (∀ {a b c : ShadedObj} (S : AnnularTLTangle b c) (T : AnnularTLTangle a b),
        (F (S.comp T)).1.1 = (F S).1.1.comp (F T).1.1 ∧
          (F (S.comp T)).2 = (F T).2 + (F S).1.1.circles (F T).1.1 + (F S).2) ∧
      (∀ {a b : ShadedObj} (T : AnnularTLTangle a b),
        (F T.adjoint).1.1 = (F T).1.1.adjoint ∧ (F T.adjoint).2 = (F T).2) ∧
      (∀ {a b : ShadedObj} (D : ShadedDiagram a b), ∃ T : AnnularTLTangle a b, F T = (D, 0)) ∧
      ∀ {a b : ShadedObj} (T T' : AnnularTLTangle a b), F T = F T' → (F T).2 = 0 →
        T.IsIsotopic T' := by
  refine ⟨fun T => (⟨diagram T, isShaded_diagram T⟩, circles T), fun T T' h => ?_, fun T T' h => ?_,
    fun a => (diagram_id a).1, diagram_comp, diagram_adjoint, fun D => ?_, fun T T' h h₀ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := eq_of_isIsotopic h
    exact Prod.ext (Subtype.ext h₁) h₂
  · obtain ⟨h₁, h₂⟩ := eq_of_isCircleRemoval h
    exact Prod.ext (Subtype.ext h₁) h₂
  · obtain ⟨T, h₁, h₂⟩ := exists_diagram_eq D
    exact ⟨T, Prod.ext (Subtype.ext h₁) h₂⟩
  · have h₁ : diagram T = diagram T' := congrArg (fun X => X.1.1) h
    have h₂ : circles T = circles T' := congrArg Prod.snd h
    exact isIsotopic_of_drawing_eq (by rw [drawing_eq, drawing_eq, h₁, h₂]) h₀

end FurtherNotions.AnnularLink
