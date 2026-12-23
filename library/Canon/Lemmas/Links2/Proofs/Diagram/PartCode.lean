import Canon.Lemmas.StandardForms.KhovanovTorsion.PartCode

/-!
# The part of a diagram in one colour

Let the components of a link diagram be coloured.  The part of the diagram in one colour is the
cable that has one copy of every component of this colour and no copy of the others.  In the plane
it is drawn by the components of this colour alone.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD StandardForms.KhovanovTorsion

variable {P : PD} {r : ℕ} (g : P.Component → Fin r) (i : Fin r)

/-- **The part in one colour is a cable**, for every code and every colouring of its components:
the cable with one copy of each component of this colour and no copy of the others. -/
theorem partCode_eq_cable : partCode g i = P.cable fun a => if g a = i then 1 else 0 :=
  rfl

/-- **In the plane the part in one colour is drawn by the components of this colour.**  Let the code
`P` be placed on the plane diagram `D` and let `f` number the components of `D` of colour `i`.  The
part of `P` in this colour, directed along `P`, presents the plane diagram of these components. -/
theorem presents_partCode {j k : ℕ} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (h : P.IsMarking o D comp par) {e : P.Component ≃ Fin k}
    (he : ∀ d, e (P.componentOf d) = comp d) {f : Fin j ↪ Fin k}
    (hf : ∀ a, e a ∈ Set.range f ↔ g a = i) (oE : (partCode g i).Orientation)
    (hoE : ∀ x, oE.out x = o.out (partCrossing g i x.1, x.2)) :
    (partCode g i).Presents oE (D.subdiagram f) :=
  h.presents_cable_subdiagram he
    (fun a => ⟨fun ha => if_pos ((hf a).1 ha), fun ha => if_neg (mt (hf a).2 ha)⟩) oE hoE

end Published2.Links.Diagram
