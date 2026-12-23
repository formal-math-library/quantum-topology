import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoreflectionSectionsFinal
import Canon.Lemmas.InfinityCat.SectionKan.InertMaps
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Algebras as sections with a condition

Algebra objects and commutative algebras are the sections that send inert arrows to coCartesian
edges.

## Main results

* `InfinityCat.SectionKan.algebraObjects_eq`
* `InfinityCat.SectionKan.commutativeAlgebras_eq`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.SectionKan

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} (p : X ⟶ nerve D)

/-- Two conditions that agree on sections cut out the same sections. -/
theorem fullSections_congr {K : SSet.{u}} (u : K ⟶ nerve D)
    {P Q : Set (((ihom K).obj X) _⦋0⦌)}
    (h : ∀ s, (homVertexEquiv K X).symm s ≫ p = u → (s ∈ P ↔ s ∈ Q)) :
    fullSections p u P = fullSections p u Q := by
  refine le_antisymm (fun d x hx ↦ ⟨hx.1, fun v ↦ ?_⟩) fun d x hx ↦ ⟨hx.1, fun v ↦ ?_⟩
  rotate_left
  · exact (h _ (sections_vertex_comp ⟨_, (sections p u).map v.op hx.1⟩)).1 (hx.2 v)
  · exact (h _ (sections_vertex_comp ⟨_, (sections p u).map v.op hx.1⟩)).2 (hx.2 v)

/-- The algebra objects are the sections with coCartesian images of inert arrows. -/
theorem algebraObjects_eq (q : X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ) :
    DeltaAlg (𝟙 (NDelta.{u} 1)) (q : X ⟶ NDelta.{u} 1) =
      fullSections q (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ))
        (cartesianCondition q (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) Cuts.inertMaps) :=
  fullSections_congr q (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) fun _ hs ↦
    ⟨fun h e he ↦ h.2 e (isCoCartesianEdge_id e) he, fun h ↦ ⟨hs, fun e _ he ↦ h e he⟩⟩

/-- The commutative algebras are the sections with coCartesian images of inert arrows. -/
theorem commutativeAlgebras_eq (q : X ⟶ nerve FinPtd.{u}) :
    operadAlgebras (𝟙 NFin.{u}) (q : X ⟶ NFin.{u}) =
      fullSections q (𝟙 (nerve FinPtd.{u}))
        (cartesianCondition q (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps) :=
  fullSections_congr q (𝟙 (nerve FinPtd.{u})) fun _ hs ↦
    ⟨fun h e he ↦ (h.2 e ⟨he, isCoCartesianEdge_id e⟩).2, fun h ↦ ⟨hs, fun e he ↦
      ⟨(congrArg (fun φ : _ ⟶ nerve FinPtd.{u} ↦ φ.app _ e) hs).symm ▸ he.1, h e he.1⟩⟩⟩

end InfinityCat.SectionKan
