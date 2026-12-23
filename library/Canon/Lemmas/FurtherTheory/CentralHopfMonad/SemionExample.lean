/-
The braidings of the semion category.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.Center.InductionCoend
import Canon.Lemmas.FurtherTheory.CentralHopfMonad.BraidedVariables
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# The braidings of the semion category

The semion category is braided, has a centralizer, and is not symmetric: in every braiding of it
the semion has a double braiding with itself that is not the identity.

* `FurtherTheory.CentralHopfMonad.semionCentralizer`: a centralizer.
* `FurtherTheory.CentralHopfMonad.doubleBraiding_semionLine_ne`: the double braiding.
-/

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG

namespace FurtherTheory.CentralHopfMonad

/-- The semion category: vector spaces graded by the group of order two, with the associator of
the semion. -/
abbrev SemionCategory : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle semion)

/-- The semion. -/
noncomputable abbrev semionLine : SemionCategory := single ℂ _ genTwo

/-- The vacuum in the product of two semions. -/
noncomputable def semionPair : 𝟙_ SemionCategory ⟶ semionLine ⊗ semionLine :=
  ofMat (X := 𝟙_ SemionCategory) (Y := semionLine ⊗ semionLine) (Matrix.of fun _ _ => 1)
    fun _ _ h => absurd genTwo_mul_genTwo.symm h

/-- In every braiding of the semion category the double braiding of the semion with itself is not
the identity. -/
theorem semion_braiding_comp_ne [BraidedCategory SemionCategory] :
    (β_ semionLine semionLine).hom ≫ (β_ semionLine semionLine).hom ≠ 𝟙 _ := by
  intro h
  let p : (semionLine ⊗ semionLine).ι := (PUnit.unit, PUnit.unit)
  let c := mat (β_ semionLine semionLine).hom p p
  have hc : (β_ semionLine semionLine).hom = c • 𝟙 _ := by
    apply hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    rw [mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have h₁ : c * c = 1 := by
    rw [hc, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at h
    simpa [mat_smul, mat_id] using congrArg (fun f => mat f p p) h
  have h₂ := BraidedCategory.braiding_naturality_right semionLine semionPair
  rw [BraidedCategory.braiding_tensor_right_hom, hc, braiding_tensorUnit_right,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id] at h₂
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h₁, one_smul, Category.id_comp,
    Iso.hom_inv_id, Category.comp_id] at h₂
  have h₃ := congrArg (fun f => mat f (PUnit.unit, PUnit.unit)
    ((PUnit.unit, PUnit.unit), PUnit.unit)) h₂
  beta_reduce at h₃
  rw [mat_comp_associator_inv, Category.assoc, mat_rightUnitor_hom_comp, mat_leftUnitor_inv_comp,
    mat_whiskerLeft, mat_whiskerRight] at h₃
  have h₄ : (1 : ℂ) * (((if genTwo = genTwo ∧ genTwo = genTwo ∧ genTwo = genTwo then (-1 : ℂˣ)
      else 1)⁻¹ : ℂˣ) : ℂ) =
        ((if genTwo = genTwo ∧ 1 = genTwo ∧ 1 = genTwo then (-1 : ℂˣ) else 1 : ℂˣ) : ℂ) *
          (((if 1 = genTwo ∧ 1 = genTwo ∧ genTwo = genTwo then (-1 : ℂˣ) else 1 : ℂˣ) : ℂ) * 1) :=
    h₃
  norm_num [one_ne_genTwo] at h₄

/-- The double braiding of the semion with itself is not the identity. -/
theorem doubleBraiding_semionLine_ne : doubleBraiding semionLine semionLine ≠ 𝟙 _ := by
  have h : Nonempty (BraidedCategory SemionCategory) := ⟨inferInstance⟩
  rw [doubleBraiding, dif_pos h]
  exact @semion_braiding_comp_ne h.some

/-- A centralizer of the semion category. -/
noncomputable def semionCentralizer : Centralizer SemionCategory :=
  let X (g : Multiplicative (ZMod 2)) : SemionCategory := single ℂ _ g
  CentralMonad.centralizerOfConjCoend fun V =>
    CenterInduction.conjCoend (X := X) (fun g => (X g)ᘁ) V isSplitSemisimple_single

end FurtherTheory.CentralHopfMonad
