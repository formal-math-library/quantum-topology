/-
Countably many generic properties of almost complex structures.
-/
import Canon.Lemmas.BorderedFloer.GenericStructure

/-!
# Countably many generic properties

The admissible almost complex structures of a bordered diagram that are split over a given
neighbourhood of the puncture form a Baire space.  So a generic one has any countable number of
generic properties at once, such as transversality for all sources and all partitions.

## Main results

* `BorderedFloer.holdsForGenericStructure_forall`: the intersection of countably many properties.
* `BorderedFloer.holdsForGenericStructure_of_isOpen`: open dense conditions are generic.
-/

open Set

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- Countably many generic properties hold together for generic structures. -/
theorem holdsForGenericStructure_forall {ι : Sort*} [Countable ι] {P : ι → H.StructureFamily → Prop}
    (h : ∀ i, H.HoldsForGenericStructure (P i)) :
    H.HoldsForGenericStructure fun J => ∀ i, P i J := by
  intro V h1 h2 h3
  have := baireSpace_structuresSplitOver H V
  choose G hG hGd hGP using fun i => h i V h1 h2 h3
  exact ⟨⋂ i, G i, .iInter hG, dense_iInter_of_Gδ hG hGd,
    fun J hJ i => hGP i J (mem_iInter.1 hJ i)⟩

/-- A property that holds on an open dense set of the structures split over each small
neighbourhood of the puncture is generic. -/
theorem holdsForGenericStructure_of_isOpen {P : H.StructureFamily → Prop}
    (h : ∀ V, IsOpen V → H.puncture ∈ V → closure V ⊆ H.endChart.source →
      IsOpen {J : H.structuresSplitOver V | P J.1} ∧ Dense {J : H.structuresSplitOver V | P J.1}) :
    H.HoldsForGenericStructure P := fun V h1 h2 h3 =>
  ⟨_, (h V h1 h2 h3).1.isGδ, (h V h1 h2 h3).2, fun _ hJ => hJ⟩

end BorderedFloer
