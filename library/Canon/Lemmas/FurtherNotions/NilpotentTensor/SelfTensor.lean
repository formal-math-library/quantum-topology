import Canon.Lemmas.Supplements.NilpotentTensor.Terms
import Canon.Lemmas.TensorCat.SelfTensorSimple
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.TensorFactorScalar

/-!
# Simple objects that survive in the upper central series

A simple object `X` that is a quotient of `X ⊗ X*` lies in every term of the upper central series.
So a nilpotent tensor category has no such object but the unit object.

## Main results

* `FurtherNotions.not_isUpperCentralNilpotent_of_hom`
* `FurtherNotions.not_isUpperCentralNilpotent_of_hasSelfTensorSimple`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Supplements.NilpotentSeries

universe w v u

namespace FurtherNotions

/-- An abelian rigid monoidal category with simple unit object is not nilpotent if it has a simple
object `X`, not isomorphic to the unit object, with a non-zero morphism `X ⊗ X* ⟶ X`. -/
theorem not_isUpperCentralNilpotent_of_hom {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [RigidCategory C] [Simple (𝟙_ C)] {X : C} [hs : Simple X]
    (hX : IsEmpty (X ≅ 𝟙_ C)) {g : X ⊗ Xᘁ ⟶ X} (hg : g ≠ 0) : ¬ IsUpperCentralNilpotent C := by
  intro hC
  obtain ⟨n, hn⟩ := isUpperCentralNilpotent_iff_forall_simple.1 hC
  have h : ∀ m, upperCentralTerm C m X := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih =>
      intro Q hQ h
      have := hQ.isClosedUnderQuotients
      have : Epi g := epi_of_nonzero_to_simple hg
      exact Q.prop_of_epi g (h X hs ih)
  obtain ⟨e⟩ := hn X hs (h n)
  exact hX.false e

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [IsTensor k C] [IsSemisimple C]

include k

/-- In a semisimple tensor category the right dual and the left dual of a simple object are
isomorphic. -/
theorem nonempty_rightDual_iso_leftDual (X : C) [Simple X] : Nonempty (Xᘁ ≅ (ᘁX : C)) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have := simple_unit_of_isSemisimple k (C := C)
  have : Simple Xᘁ := IsMultitensor.simple_of_exactPairing k X Xᘁ
  have : Simple (ᘁX) := IsMultitensor.simple_of_exactPairing_right k (ᘁX) X
  have hη : η_ X Xᘁ ≠ 0 := fun h => by
    have h1 := ExactPairing.evaluation_coevaluation X Xᘁ
    rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
    refine id_nonzero X ?_
    rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv, Category.comp_id, ← h1, comp_zero,
      zero_comp]
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction (exists_bicone_simple k (X ⊗ Xᘁ)) hη
  let f : Xᘁ ⟶ (ᘁX : C) := tensorLeftHomEquiv Xᘁ (ᘁX : C) X (𝟙_ C) r ≫ (ρ_ _).hom
  have hf : f ≠ 0 := fun h => by
    have h1 : tensorLeftHomEquiv Xᘁ (ᘁX : C) X (𝟙_ C) r = 0 := by
      rw [← cancel_mono (ρ_ _).hom, zero_comp]
      exact h
    have h2 : r = 0 := by
      rw [← (tensorLeftHomEquiv Xᘁ (ᘁX : C) X (𝟙_ C)).symm_apply_apply r, h1]
      simp [tensorLeftHomEquiv]
    exact id_nonzero (𝟙_ C) (by rw [← hr, h2, comp_zero])
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

/-- A semisimple tensor category is not nilpotent if it has an object `V ≠ 0` whose endomorphisms
are the scalars, with no non-zero morphism to the unit object and a non-zero morphism to `V ⊗ V`. -/
theorem not_isUpperCentralNilpotent_of_hasSelfTensorSimple (h : HasSelfTensorSimple k C) :
    ¬ IsUpperCentralNilpotent C := by
  obtain ⟨V, h1, h2, h3, f, hf⟩ := h
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have := simple_unit_of_isSemisimple k (C := C)
  have hV : Simple V := by
    obtain ⟨D⟩ := nonempty_decomposition_out k V
    obtain ⟨a, ⟨e⟩⟩ := D.exists_iso_of_scalarEnd (k := k) h2 h1 SimpleClass.id_out_ne_zero
    exact Simple.of_iso e
  obtain ⟨e⟩ := nonempty_rightDual_iso_leftDual k V
  let g : V ⊗ Vᘁ ⟶ V := V ◁ e.hom ≫ (tensorRightHomEquiv V (ᘁV : C) V V).symm f
  refine not_isUpperCentralNilpotent_of_hom ⟨fun i => ?_⟩ (g := g) fun h => hf ?_
  · exact h1 (by rw [← i.hom_inv_id, h3 i.hom, zero_comp])
  · have h4 : (tensorRightHomEquiv V (ᘁV : C) V V).symm f = 0 := by
      rw [← cancel_epi (V ◁ e.hom), comp_zero]
      exact h
    rw [← (tensorRightHomEquiv V (ᘁV : C) V V).apply_symm_apply f, h4]
    simp [tensorRightHomEquiv]

end FurtherNotions
