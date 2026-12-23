/-
Strands, vertices and closed parts of coloured graphs on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphParts
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.Pivotal.VertexCalculus

/-!
# Strands and vertices as parts of graphs

In the monoidal category of the parts of graphs the two ends of a strand are dual to each other on
either side, by the turning points. A trivalent vertex with its first edge carried round is the
vertex read from the next edge (`GraphParts.rotateFirst_vertex`). A part without ends is a graph on
the sphere (`GraphParts.graph`); on the sphere a part closed on the right is the part closed on the
left (`GraphParts.graph_rightTrace`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} (K : X → SignedCoupon obj) [PivotalCategoryB C]

namespace GraphParts

/-- The row of one end. -/
abbrev strand (e : L × Bool) : GraphParts K :=
  [e]

/-- The two ends of a strand are dual to each other by its turning points. -/
@[instance_reducible]
def strandPairing : ∀ {e e' : L × Bool}, e' = (e.1, !e.2) →
    ExactPairing (strand K e) (strand K e')
  | (x, true), _, rfl =>
    { coevaluation' := (part K).map (cupRight K x true)
      evaluation' := (part K).map (capLeft K x true)
      coevaluation_evaluation' := _root_.Quotient.sound
        (s := partSetoid K [(x, false)] [(x, false)]) fun _ _ h =>
          Quot.sound (.inr (.inr (.inl ⟨x, false, h⟩)))
      evaluation_coevaluation' := _root_.Quotient.sound
        (s := partSetoid K [(x, true)] [(x, true)]) fun _ _ h =>
          Quot.sound (.inr (.inl ⟨x, true, h⟩)) }
  | (x, false), _, rfl =>
    { coevaluation' := (part K).map (cupRight K x false)
      evaluation' := (part K).map (capLeft K x false)
      coevaluation_evaluation' := _root_.Quotient.sound
        (s := partSetoid K [(x, true)] [(x, true)]) fun _ _ h =>
          Quot.sound (.inr (.inr (.inl ⟨x, true, h⟩)))
      evaluation_coevaluation' := _root_.Quotient.sound
        (s := partSetoid K [(x, false)] [(x, false)]) fun _ _ h =>
          Quot.sound (.inr (.inl ⟨x, false, h⟩)) }

/-- A vertex with its first edge carried round is the vertex read from the next edge. -/
theorem rotateFirst_vertex {e e' a c : L × Bool} (h : e' = (e.1, !e.2)) (h' : e = (e'.1, !e'.2))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj [e, a, c])) :
    (letI := strandPairing K h
     letI := strandPairing K h'
     Pivotal.rotateFirst (A := strand K e) (B := strand K a) (D := strand K c) (strand K e')
      ((part K).map (vertexLayer K [e, a, c] φ))) =
      (part K).map (vertexLayer K [a, c, e]
        ((denote K).map (bendVertex K e.1 e.2 [a, c] φ))) := by
  obtain ⟨x, b⟩ := e
  have hs : (part K).map (bendVertex K x b [a, c] φ) =
      (part K).map (vertexLayer K [a, c, (x, b)]
        ((denote K).map (bendVertex K x b [a, c] φ))) :=
    _root_.Quotient.sound (s := partSetoid K [] [a, c, (x, b)]) fun _ _ h =>
      Quot.sound (.inr (.inr (.inr (.inl ⟨x, b, [a, c], φ, h⟩))))
  refine Eq.trans ?_ hs
  subst h
  cases b
  · rfl
  · rfl

variable {K}

omit [PivotalCategoryB C] in
private theorem beside_nothing (d : drawingRow K [] ⟶ drawingRow K []) :
    (leftStrands []).map ((rightStrands []).map d) = d := by
  have h : rightStrands [] ⋙ leftStrands [] = 𝟭 (Drawings K) := by
    rw [rightStrands_nil, leftStrands_nil]
    rfl
  exact (Functor.congr_hom h d).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The graph on the sphere of a part without ends. -/
def graph : (𝟙_ (GraphParts K) ⟶ 𝟙_ (GraphParts K)) → Quot (SphereMove K) :=
  _root_.Quotient.lift (s := partSetoid K [] []) (Quot.mk (SphereMove K)) fun d d' h =>
    h d d' ⟨[], [], 𝟙 _, 𝟙 _,
      ((Category.id_comp _).trans ((Category.comp_id _).trans (beside_nothing d))).symm,
      ((Category.id_comp _).trans ((Category.comp_id _).trans (beside_nothing d'))).symm⟩

/-- A strand passes over the removed point: a part closed on the right is closed on the left. -/
theorem graph_rightTrace {e e' : L × Bool} (h : e' = (e.1, !e.2)) (h' : e = (e'.1, !e'.2))
    (f : strand K e ⟶ strand K e) :
    letI := strandPairing K h
    letI := strandPairing K h'
    graph (Pivotal.rightTrace (strand K e) (strand K e') f) =
      graph (Pivotal.leftTrace (strand K e) (strand K e') f) := by
  obtain ⟨x, b⟩ := e
  obtain ⟨d⟩ := f
  subst h
  have hs : Quot.mk (SphereMove K)
      (cupRight K x b ≫ (rightStrands [(x, !b)]).map d ≫ capRight K x b) =
      Quot.mk (SphereMove K) (cupLeft K x b ≫ (leftStrands [(x, !b)]).map d ≫ capLeft K x b) :=
    Quot.sound (.inr (.inr (.inr (.inr ⟨x, b, d, rfl, rfl⟩))))
  cases b
  · exact hs
  · exact hs

end GraphParts

end CategoryTheory.PivotalCategoryB
