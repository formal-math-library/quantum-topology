/-
Homomorphisms read from operators are the quantum representation.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.RT.Theory.QuantumRepresentation

/-!
# Operators and the quantum representation

A homomorphism from the mapping class group which has the class of an operator at every class is
the quantum representation of the field theory.

## Main results

* `FurtherTheory.QuantumRepresentationOperators.eq_quantumRepresentation`.
* `FurtherTheory.QuantumRepresentationOperators.isQuantumRepresentation_iff`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u

namespace FurtherTheory.QuantumRepresentationOperators

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **A homomorphism read from operators is the quantum representation.** -/
theorem eq_quantumRepresentation (hZ : IsGraphFunctor obj map μ ε) {S : DecoratedSurface C}
    (hS : S.marks = ∅)
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup k (obj S)}
    (hρ : IsQuantumRepresentation map S hS ρ) : ρ = quantumRepresentation hZ S hS := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ f =>
    obtain ⟨e, ⟨M, hM, he⟩, h⟩ := hρ (QuantumRepresentation.diffeomorphism f) f.2
    refine h.trans (congrArg QuotientGroup.mk (LinearEquiv.toLinearMap_injective ?_))
    exact congrArg ModuleCat.Hom.hom (he.symm.trans (RTMappingClasses.map_eq hZ hM
      (QuantumRepresentation.isMappingCylinder_mappingCylinder hS f)))

/-- **The quantum representation is the only homomorphism read from operators**: the only one whose
value at the class of a diffeomorphism `f` is the class of the image of a mapping cylinder of `f`. -/
theorem isQuantumRepresentation_iff (hZ : IsGraphFunctor obj map μ ε) {S : DecoratedSurface C}
    (hS : S.marks = ∅)
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup k (obj S)} :
    IsQuantumRepresentation map S hS ρ ↔ ρ = quantumRepresentation hZ S hS := by
  refine ⟨eq_quantumRepresentation hZ hS, ?_⟩
  rintro rfl f hf
  exact ⟨QuantumRepresentation.cylinderAutomorphism hZ hS ⟨f.toHomeomorph, hf⟩,
    ⟨_, QuantumRepresentation.isMappingCylinder_mappingCylinder hS ⟨f.toHomeomorph, hf⟩, rfl⟩, rfl⟩

end FurtherTheory.QuantumRepresentationOperators

end
