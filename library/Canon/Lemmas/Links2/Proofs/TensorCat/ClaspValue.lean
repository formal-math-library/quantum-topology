/-
The value of two clasped strands in a ribbon category.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.KirbyLoop
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# The value of a clasp as an entry of the S-matrix

The scalar `Canon.BraidLine.claspValue` of two clasped strands is the trace of their double
crossing.  For the positive clasp this is the entry `TensorCat.sPairing` of the S-matrix at the
colours of the strands, for the negative one the entry at the dual of the first colour and the
second colour.

## Main results

* `Published2.Links.TensorCat.claspValue_true_smul_id`: the positive clasp.
* `Published2.Links.TensorCat.claspValue_false_smul_id`: the negative clasp.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Canon.RibbonCategory C]

/-- The trace of the inverse double braiding of two objects is that of the double braiding of the
dual of the first object and the second object. -/
theorem catTrace_inv_monodromy (X Y : C) :
    Canon.catTrace ((β_ Y X).inv ≫ (β_ X Y).inv) = sPairing (otherTwist C) (Xᘁ : C) Y := by
  have h : Pivotal.rightMate X (Xᘁ : C) X (Xᘁ : C)
      (Canon.rightPartialTrace Y ((β_ Y X).inv ≫ (β_ X Y).inv)) =
        Canon.rightPartialTrace Y ((β_ (Xᘁ : C) Y).hom ≫ (β_ Y (Xᘁ : C)).hom) := by
    have := (Pivotal.rightMate_evaluation X (Xᘁ : C) X (Xᘁ : C) _).trans
      (Canon.rightPartialTrace_inv_monodromy_comp (X := X) Y (ε_ X (Xᘁ : C)))
    rw [← cancel_mono (λ_ (Xᘁ : C)).inv]
    refine (tensorRightHomEquiv (Xᘁ : C) X (Xᘁ : C) (𝟙_ C)).symm.injective ?_
    simpa [tensorRightHomEquiv, ← unitors_equal] using this
  rw [Canon.catTrace_tensor_eq]
  refine (ribbonTrace_rightMate (isRibbon_otherTwist C) X (Xᘁ : C) _).symm.trans ?_
  rw [h]
  exact (Canon.catTrace_tensor_eq _).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Canon.IsFiniteSemisimpleSpherical k C] {α : Type*} (f : α → C) (x y : α)

/-- The value of a positive clasp of two strands is the entry of the S-matrix at their colours. -/
theorem claspValue_true_smul_id :
    Canon.BraidLine.claspValue k f true x y • 𝟙 (𝟙_ C) = sPairing (otherTwist C) (f x) (f y) := by
  rw [Canon.BraidLine.claspValue, Canon.BraidLine.lineTrace_clasp, Canon.hopfLinkScalar,
    Canon.endScalar_smul_id]
  rfl

/-- The value of a negative clasp of two strands is the entry of the S-matrix at the dual of the
first colour and the second colour. -/
theorem claspValue_false_smul_id :
    Canon.BraidLine.claspValue k f false x y • 𝟙 (𝟙_ C) =
      sPairing (otherTwist C) ((f x)ᘁ : C) (f y) := by
  rw [Canon.BraidLine.claspValue, Canon.BraidLine.lineTrace_eq_traceScalar_lineEnd _
    (Canon.BraidLine.top_pair x y false), Canon.BraidLine.lineEnd_pair]
  refine (congrArg (· • 𝟙 (𝟙_ C)) (Canon.StateSum.traceScalar_comp_comm
    (whiskerLeftIso (f x) (ρ_ (f y))).hom _)).trans ?_
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Canon.StateSum.traceScalar_apply,
    Canon.endScalar_smul_id]
  exact catTrace_inv_monodromy (f x) (f y)

end Published2.Links.TensorCat
