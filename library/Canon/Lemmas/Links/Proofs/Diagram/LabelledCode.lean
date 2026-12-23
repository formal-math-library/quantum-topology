import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Published.LinkDiagram.LabelledCode

/-!
# Labelled codes of plane diagrams: the two definitions agree

`Diagram.PlaneDiagram.IsCodeOf` relates a plane diagram with labelled curves to a planar diagram
code whose components carry different labels. `Published.LinkDiagram.IsLabelledCodeOf` relates it to
a code with any labels. For different labels the two relations are the same.

## Main results

* `Published.Links.LabelledCode.isCodeOf_iff`: the two relations agree.
* `Published.Links.LabelledCode.isLabelledCodeOf_iff`: the second relation, for a code whose
  components carry different labels, in terms of the first.
-/

open Diagram

namespace Published.Links.LabelledCode

variable {Λ : Type*} {k : ℕ}

/-- The curves of a plane diagram that has a labelled code in the sense of
`Diagram.PlaneDiagram.IsCodeOf` carry different labels. -/
theorem injective_of_isCodeOf {D : PlaneDiagram k} {l : Fin k → Λ} {X : PD.LabelledCode Λ}
    (h : D.IsCodeOf l X) : Function.Injective l := by
  classical
  have h1 : (Finset.univ.image l).card = k := by
    have h2 : Finset.univ.image l = Finset.univ.image X.label := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Finset.coe_univ,
        Set.image_univ, Set.image_univ, h.range_label]
    rw [h2, Finset.card_image_of_injective _ X.label_injective, Finset.card_univ, PD.card_component,
      h.numComponents_eq]
  have h3 := Finset.card_image_iff.1 (h1.trans (Finset.card_fin k).symm)
  rwa [Finset.coe_univ, Set.injOn_univ] at h3

/-- **The two notions of a labelled code of a plane diagram agree**: a code `X` whose components
carry different labels is a code of the plane diagram `D` with curves labelled `l` in the sense of
`Diagram.PlaneDiagram.IsCodeOf` if and only if it is one in the sense of
`Published.LinkDiagram.IsLabelledCodeOf`. -/
theorem isCodeOf_iff (D : PlaneDiagram k) (l : Fin k → Λ) (X : PD.LabelledCode Λ) :
    D.IsCodeOf l X ↔ LinkDiagram.IsLabelledCodeOf X.code X.orient X.label D l := by
  constructor
  · intro h
    have hl := injective_of_isCodeOf h
    obtain ⟨e, he⟩ := h.exists_equiv hl
    obtain ⟨comp, par, hm, hd, -⟩ := h
    have hcomp : comp = fun d => e (X.code.componentOf d) :=
      funext fun d => hl ((hd d).symm.trans (he _))
    exact ⟨e, par, fun a => (he a).symm, hcomp ▸ hm⟩
  · rintro ⟨e, par, he, hm⟩
    refine ⟨_, par, hm, fun d => (he _).symm, ?_⟩
    rw [← funext he]
    exact e.surjective.range_comp l

/-- The same starting from a planar diagram code `P`, an orientation `o` and labels `c` of the
components: if the labels are different, `Published.LinkDiagram.IsLabelledCodeOf` is
`Diagram.PlaneDiagram.IsCodeOf`. -/
theorem isLabelledCodeOf_iff (P : PD) (o : P.Orientation) {c : P.Component → Λ}
    (hc : Function.Injective c) (D : PlaneDiagram k) (l : Fin k → Λ) :
    LinkDiagram.IsLabelledCodeOf P o c D l ↔ D.IsCodeOf l ⟨P, o, c, hc⟩ :=
  (isCodeOf_iff D l ⟨P, o, c, hc⟩).symm

end Published.Links.LabelledCode
