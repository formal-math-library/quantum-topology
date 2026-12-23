/-
Fields of the trivial algebra in the modular category of three lines.
-/
import Canon.CategoryTheory.Monoidal.Fusion.MoritaContext
import Canon.DefectTQFT.FRS.BoundaryFields
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.TensorCat.FRS.InductionBimodule
import Canon.TensorCat.FRS.SpecialFrobenius

/-!
# A two-point setting with distinct simple labels

In the modular category of graded vector spaces of `ℤ/3` the lines of degrees `-1` and `1` are
distinct simple objects, each dual to the other.  With the unit as algebra every object is a
module and every morphism a boundary field, so the left unitor and the evaluation are two
boundary fields `𝟙 ⊗ U ⟶ U` and `U ⊗ U' ⟶ 𝟙`, neither of them zero; likewise every morphism
`(U ⊗ 𝟙) ⊗ V ⟶ 𝟙` is a bulk field.

## Main definitions

* `FurtherTheory.TwoPoint.Three`, `label`, `partner`: the category and the two objects.
* `FurtherTheory.TwoPoint.unitMod`: an object as a module over the unit.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat groupCohomology DefectTQFT

noncomputable section

universe w v u

namespace FurtherTheory.TwoPoint

section Unit

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An object as a module over the unit, by the left unitor. -/
def unitMod (X : C) : Mod C (𝟙_ C) :=
  { X := X
    mod :=
      { smul := (λ_ X).hom
        one_smul := by simp [MonObj.one_def]
        mul_smul := by simp [MonObj.mul_def] } }

/-- Over the unit every morphism is a boundary field. -/
theorem mem_boundaryFields_unitMod {X Y U : C} (f : X ⊗ U ⟶ Y) :
    f ∈ boundaryFields k (unitMod X) (unitMod Y) U := by
  show 𝟙_ C ◁ f ≫ (λ_ Y).hom = (α_ (𝟙_ C) X U).inv ≫ (λ_ X).hom ▷ U ≫ f
  simp

/-- Over the unit every morphism is a bulk field. -/
theorem mem_bulkFields_unit [BraidedCategory C] {U V : C} (f : (U ⊗ 𝟙_ C) ⊗ V ⟶ 𝟙_ C) :
    f ∈ bulkFields k (𝟙_ C) U V := by
  constructor
  · have h1 := ((BimoduleStructure.self (𝟙_ C)).induce false true U V).one_actLeft
    have h2 := (BimoduleStructure.self (𝟙_ C)).one_actLeft
    simp only [MonObj.one_def, id_whiskerRight, Category.id_comp] at h1 h2
    rw [h1, h2]
    simp
  · have h1 := ((BimoduleStructure.self (𝟙_ C)).induce false true U V).actRight_one
    have h2 := (BimoduleStructure.self (𝟙_ C)).actRight_one
    simp only [MonObj.one_def, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1 h2
    rw [h1, h2]
    simp

end Unit

/-- The modular category of graded vector spaces of `ℤ/3`. -/
abbrev Three : Type _ := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex)

/-- The line of degree `1`. -/
abbrev partner : Three := VecG.single ℂ _ (Multiplicative.ofAdd 1)

/-- Its dual, the line of degree `-1`. -/
abbrev label : Three := partnerᘁ

/-- The two lines are simple and distinct, and the first is dual to the second. -/
theorem label_spec : Simple label ∧ Simple partner ∧ label ≠ partner ∧
    Nonempty (label ≅ partnerᘁ) := by
  refine ⟨inferInstanceAs (Simple (VecG.single ℂ
    (mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex) (Multiplicative.ofAdd 1)⁻¹)),
    inferInstance, fun h => ?_, ⟨Iso.refl _⟩⟩
  have h' : ∀ i, partner.deg i = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
    rw [← h]
    exact fun _ => rfl
  exact absurd (h' PUnit.unit) (by decide)

end FurtherTheory.TwoPoint

end
