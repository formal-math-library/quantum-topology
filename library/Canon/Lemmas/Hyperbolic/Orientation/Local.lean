/-
Orientation preservation of maps of hyperbolic space, from neighbourhoods to the whole space.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Degree

/-!
# Local preservation of the standard orientation

Preservation of the standard orientation is a condition on neighbourhoods: for a map that is
continuous and injective on an open set it holds on the set as soon as it holds near each point.

## Main results

* `Hyperbolic.PreservesStandardOrientation.continuousOn_injOn`
* `Hyperbolic.preservesStandardOrientation_of_locally`
* `Hyperbolic.locally_preservesStandardOrientation`
-/

noncomputable section

open Set Topology TopManifold FiniteTypeFoundations.LocalDegree

namespace Hyperbolic

/-- A map preserving the standard orientation on an open set is continuous and injective there. -/
theorem PreservesStandardOrientation.continuousOn_injOn {U : Set E3} (hU : IsOpen U) {g : E3 → E3}
    (h : PreservesStandardOrientation g U) : ContinuousOn g U ∧ InjOn g U := by
  have hint : ∀ v : E3, v ∈ manifoldInterior 3 E3 := fun v => by
    rw [manifoldInterior_space]; trivial
  obtain ⟨o, -⟩ := exists_orientation
    (IsTopologicalManifold.of_chartedSpace_euclideanSpace (X := E3) (n := 3)) (μ := stdClass)
    (by rw [manifoldInterior_space]; exact isFamilyOn_stdClass)
  obtain ⟨hm, hc, hi, -⟩ := h o
  have hin : ∀ {v : E3}, v ∈ U → v ∈ interior U := fun hv => hU.interior_eq.symm ▸ hv
  refine ⟨?_, fun u hu v hv e => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hc).comp
      (f := fun v : U => (⟨⟨v.1, hint v.1⟩, hin v.2⟩ :
        {x : ↥(manifoldInterior 3 E3) // (x : E3) ∈ interior U}))
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  · exact congrArg (fun x => x.1.1) (@hi ⟨⟨u, hint u⟩, hin hu⟩ ⟨⟨v, hint v⟩, hin hv⟩ (Subtype.ext e))

/-- A map continuous and injective on an open set preserves the standard orientation there when
it does so near each point. -/
theorem preservesStandardOrientation_of_locally {W : Set E3} (hW : IsOpen W) {g : E3 → E3}
    (hc : ContinuousOn g W) (hi : InjOn g W)
    (h : ∀ v ∈ W, ∃ U ⊆ W, IsOpen U ∧ v ∈ U ∧ PreservesStandardOrientation g U) :
    PreservesStandardOrientation g W := by
  refine (preservesStandardOrientation_iff hW hc hi).2 fun v hv => ?_
  obtain ⟨U, hUW, hU, hvU, hp⟩ := h v hv
  exact (preservesStandardOrientation_iff hU (hc.mono hUW) (hi.mono hUW)).1 hp v hvU

/-- An injective continuous map of hyperbolic space that preserves the standard orientation near
each point preserves it on the whole space. -/
theorem preservesStandardOrientation_coordMap {f : UpperHalfSpace → UpperHalfSpace}
    (hf : Continuous f) (hi : Function.Injective f)
    (h : ∀ p : UpperHalfSpace, ∃ U ⊆ range UpperHalfSpace.coordinates,
      IsOpen U ∧ p.coordinates ∈ U ∧ PreservesStandardOrientation (coordMap f) U) :
    PreservesStandardOrientation (coordMap f) (range UpperHalfSpace.coordinates) :=
  preservesStandardOrientation_of_locally isOpenEmbedding_coordinates.isOpen_range
    (continuousOn_injOn_coordMap hf hi).1 (continuousOn_injOn_coordMap hf hi).2
    (by rintro _ ⟨p, rfl⟩; exact h p)

/-- Preservation on the whole space gives preservation near each point. -/
theorem locally_preservesStandardOrientation {g : E3 → E3}
    (h : PreservesStandardOrientation g (range UpperHalfSpace.coordinates))
    (p : UpperHalfSpace) : ∃ U ⊆ range UpperHalfSpace.coordinates,
      IsOpen U ∧ p.coordinates ∈ U ∧ PreservesStandardOrientation g U :=
  ⟨_, subset_rfl, isOpenEmbedding_coordinates.isOpen_range, ⟨p, rfl⟩, h⟩

end Hyperbolic

end
