/-
Small summands of tensor powers of the vector representation of an orthogonal group.
-/
import Canon.KazhdanWenzl.ClassicalRep
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.DeterminationClassical

/-!
# Neighbours of the vector representation of an orthogonal group

* `TubaWenzl.exists_neighbours_orthogonalRep`: simple representations of `O(N)` for the permissible
  diagrams, with the vector representation at one box.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

/-- The simple representations of `O(N)` for the permissible diagrams: different diagrams belong to
different representations, and diagrams one box apart to neighbours under the product with the
vector representation, which belongs to one box. -/
theorem exists_neighbours_orthogonalRep {N : ℕ} (hN : 3 ≤ N) :
    ∃ L : YoungDiagram → OrthogonalRep N, L oneBox = OrthogonalRep.vector N ∧
      (∀ μ ∈ permissibleOrthogonal N, Simple (L μ)) ∧
      ∀ μ ∈ permissibleOrthogonal N, ∀ ν ∈ permissibleOrthogonal N,
        (μ ≠ ν → IsEmpty (L μ ≅ L ν)) ∧ (Adjacent μ ν → Nontrivial (L ν ⟶ L μ ⊗ L oneBox)) := by
  classical
  have := isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_orthogonal N)
  let C := (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory
  obtain ⟨L, hL, ⟨e⟩⟩ : ∃ L : YoungDiagram → C, IsBoxRuleLabelling (permissibleOrthogonal N) L ∧
      Nonempty (L oneBox ≅ OrthogonalRep.vector N) := by
    let 𝒞 := BraidedCategorification.self ℂ C
    obtain ⟨L, hL, e, -⟩ :=
      exists_determined_labelling_orthogonal hN 𝒞 𝒞 (OrthogonalRep.vector N) rfl
    exact ⟨L, hL, e⟩
  let M : YoungDiagram → C := Function.update L oneBox (OrthogonalRep.vector N)
  have i (μ : YoungDiagram) : Nonempty (M μ ≅ L μ) := by
    by_cases h : μ = oneBox
    · subst h
      exact ⟨eqToIso (Function.update_self ..) ≪≫ e.symm⟩
    · exact ⟨eqToIso (Function.update_of_ne h ..)⟩
  have hs (μ : YoungDiagram) (hμ : μ ∈ permissibleOrthogonal N) : Simple (M μ) := by
    have := hL.2.2.2.1 μ hμ
    exact Simple.of_iso (i μ).some
  refine ⟨M, Function.update_self .., hs, fun μ hμ ν hν => ⟨fun h => ⟨fun j => h ?_⟩, fun h => ?_⟩⟩
  · exact IsBoxRuleLabelling.label_eq hL hμ hν ⟨(i μ).some.symm ≪≫ j ≪≫ (i ν).some⟩
  · have : Nontrivial (L ν ⟶ L μ ⊗ L oneBox) := by
      refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
      rw [IsBoxRuleLabelling.finrank_hom_box ℂ hL hμ hν, if_pos h]
      exact one_pos
    exact ((i ν).some.homCongr ((i μ).some ⊗ᵢ (i oneBox).some)).nontrivial

end TubaWenzl
