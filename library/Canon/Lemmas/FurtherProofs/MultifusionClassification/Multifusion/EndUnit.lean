import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.TensorCat.Centralizer.Subcategory

/-!
# The endomorphisms of the unit of a multifusion 2-category

They form a multifusion category, and so does its Müger centre.
-/

universe w u

open CategoryTheory TensorCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {C : LinearGrayCat.{w, u} k (Fin 1)}

/-- The endomorphisms of the unit of a multifusion 2-category form a multifusion category. -/
theorem isMultifusion_endUnit (hC : C.IsMultifusion) : IsMultifusion k (C.EndUnit 0) :=
  isMultifusion_end (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _)
    fun f => hC.isFiniteSemisimpleTwoCategory.hasAdjoints f

/-- The Müger centre of the endomorphisms of the unit is multifusion. -/
theorem isMultifusion_mugerCenter (hC : C.IsMultifusion) :
    IsMultifusion k (mugerCenter (C.EndUnit 0)).FullSubcategory := by
  have := isMultifusion_endUnit hC
  obtain ⟨_⟩ := this.rigid
  have := IsLocallyFinite.hasFiniteBiproducts k (C.EndUnit 0)
  exact SemisimpleAbelian.isMultifusion_fullSubcategory k _ ⟨inferInstance⟩

end FurtherProofs.MultifusionClassification
