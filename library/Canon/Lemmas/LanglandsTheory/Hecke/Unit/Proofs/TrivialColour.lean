import Canon.Lemmas.LanglandsTheory.Hecke.Unit.FromOneLabel
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.TrivialSheaf
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.UnitSection
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.VertexFibres
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# Trivial colours are the unit colours

An object given by a trivial line over the tuple with one colour is equivalent in the fibre over
it to the value of the trivial representations.

## Main results

* `LanglandsTheory.exists_equiv_unitColour_of_trivial`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {H : Type u}
  [CommRing H] [HopfAlgebra k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- The trivial representation over the one-colour tuple is the pulled back structure sheaf. -/
theorem unitRepresentations_wholeVertex (n : ℕ) :
    partPoints.base
        (pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
          representationPoints.toOperation X BG)
        (pullback.snd (representationPoints.toAlgebras X BG) (toAnimated k))
        (wholeVertex n) ≫ UnitPower.section_ k =
      markedEvaluation X BG n ≫ Prestack.sectionMap _ (Prestack.structureSheaf _) := by
  have hs : Prestack.sectionMap (prestackPower BG (n + 1))
      (Prestack.structureSheaf (prestackPower BG (n + 1))) =
      Prestack.dgPoints.algebra (prestackPower BG (n + 1)) ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have ha : markedEvaluation X BG n ≫ Prestack.dgPoints.algebra (prestackPower BG (n + 1)) =
      wholePartPoints.algebra X BG n := by
    simp only [markedEvaluation, toDgPoints]
    erw [SSet.Subcomplex.lift_ι_assoc]
    exact lift_snd _ _
  rw [hs, ← Category.assoc, ha, ← pt_one_section_eq_unitSection, ← Category.assoc, comp_lift,
    Category.comp_id, SSet.comp_const]
  refine congrArg (· ≫ UnitPower.section_ k) (congrArg (lift _) ?_)
  rw [RepresentationFamilyFixtures.toFinPtd_vertex]
  ext d x
  rfl

/-- **A colour given by a trivial line is equivalent to the unit colour.** -/
theorem exists_equiv_unitColour_of_trivial (hη : IsClassifyingStack k H η) (n : ℕ)
    (v : (representationFamily X BG) _⦋0⦌)
    (hv : ∃ V : PowerRepresentation k H (n + 1), Module.finrank k V.carrier = 1 ∧
      (∀ i x, V.coact i x = x ⊗ₜ[k] 1) ∧ IsGivenByRepresentation X η n V v) :
    ∃ v' : (colourFibre (representationFamily.proj X BG)
        (HeckeActionOperad.heckeObject n)) _⦋0⦌,
      v'.1 = v ∧ AreNaturallyEquivalent (SSet.const v' : Δ[0] ⟶ _)
        (SSet.const (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
          (HeckeActionOperad.heckeObject n))) := by
  obtain ⟨V, hrank, hV, hw, E, hE, hEq⟩ := hv
  obtain ⟨σ, s, hs⟩ := v
  change σ = wholeVertex n at hw
  subst hw
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have hsec : AreNaturallyEquivalentOver (moduleFamilyProj k) s
      (partPoints.base
        (pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
          representationPoints.toOperation X BG)
        (pullback.snd (representationPoints.toAlgebras X BG) (toAnimated k))
        (wholeVertex n) ≫ UnitPower.section_ k) := by
    rw [unitRepresentations_wholeVertex]
    exact CatTransfer.areNaturallyEquivalentOver_trans hq
      (by simpa using hEq)
      (CatTransfer.areNaturallyEquivalentOver_comp_left (markedEvaluation X BG n)
        (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη hE
          (isRepresentationSheaf_structureSheaf_of_trivial _ V hrank hV)))
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have key := areNaturallyEquivalent_fibre_of_sections (σ₀ := wholeVertex n) hq hs
    (isCorrespondenceSection_base_comp _ _ (UnitPower.section_ k) (UnitPower.section_comp_proj k)
      (fun e => UnitPower.isCoCartesianEdge_section e) (wholeVertex n)) hsec
  refine ⟨⟨⟨wholeVertex n, s, hs⟩, (sectionSimplex hs).2⟩, rfl, ?_⟩
  exact key

end LanglandsTheory

end
