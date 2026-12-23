/-
The classes of surgery brackets of a diagram, and when a graded map is the surgery map.
-/
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap

/-!
# The classes of the surgery brackets of a diagram

Only a diagram without struts has topological realisations, as the realisation puts the legs on
vertices.  So a graded map is the surgery map as soon as it has the right values at the diagrams
without struts, and there it is enough to know the bracket of every realisation.

## Main results

* `FurtherTheorems.LMOFunctor.isSubstantial_of_isTopologicalRealisation`: no struts in a diagram that
  is realised.
* `FurtherTheorems.LMOFunctor.isBracketClass_of_forall_iff`: the class of a diagram whose realisations
  have a single bracket each.
* `FurtherTheorems.LMOFunctor.isSurgeryMap_of_bracket`: the surgery map from the brackets of the
  diagrams without struts.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations

variable {g f i l : ℕ} {M₀ : LagrangianClass g f} {D : Jacobi.Diagram (Fin i) (Fin l)}
  {col : Fin l → Fin g ⊕ Fin f}

/-- A diagram that has a topological realisation has no struts: each of its legs is joined to a
vertex. -/
theorem isSubstantial_of_isTopologicalRealisation {M : Cobordism g f}
    {P : Cobordism.InteriorPiece M}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsTopologicalRealisation D col P C) (T : Set (Fin g ⊕ Fin f)) :
    DiagramSpace.IsSubstantial T D col := by
  rintro a b hab -
  obtain ⟨_, _, _, onVertices, _⟩ := h
  obtain ⟨v, hv⟩ := onVertices a
  rw [hab] at hv
  cases hv

/-- A class belongs to the diagram if every realisation has a single surgery bracket, this bracket
lies in the term of the filtration given by the number of vertices, and it has the class. -/
theorem isBracketClass_of_forall_iff {q : YGraded M₀ i}
    (h : ∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
      ∀ (P : Cobordism.InteriorPiece M)
        (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
        IsTopologicalRealisation D col P C → ∃ x : yFiltration M₀ i,
          (∀ y, IsClasperBracket M₀ P C y ↔ y = x.1) ∧ q = Submodule.Quotient.mk x) :
    IsBracketClass M₀ D col q := fun c M hM P C hC =>
  let ⟨x, only, hq⟩ := h c M hM P C hC
  ⟨x, (only x.1).mpr rfl, hq⟩

/-- **The surgery map from the diagrams without struts.**  A graded map is the surgery map if, for
every diagram without struts, its value at some element that represents the diagram is the class of
the surgery brackets.  The other diagrams have no realisation, and the element that represents a
diagram is unique. -/
theorem isSurgeryMap_of_bracket
    {S : ∀ i : ℕ, JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i}
    (h : ∀ (i l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f),
      DiagramSpace.IsSubstantial Set.univ D col →
        ∃ a : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i,
          a.1 = JacobiSeries.ofDiagram ℚ D col ∧ IsBracketClass M₀ D col (S i a)) :
    IsSurgeryMap M₀ S := by
  intro i l D col b hb c M hM P C hC
  obtain ⟨a, ha, class_a⟩ := h i l D col (isSubstantial_of_isTopologicalRealisation hC _)
  have hab : b = a := Subtype.ext (hb.trans ha.symm)
  exact hab ▸ class_a c M hM P C hC

end FurtherTheorems.LMOFunctor

end
