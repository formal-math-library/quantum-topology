/-
The tensor comparison of the inclusion of a delooping into module categories.
-/
import Canon.HigherFusion.BraidedDelooping
import Canon.Lemmas.HigherFusion.Suspension.Comparison.Delooping

/-!
# The tensor comparison

The inclusion of the delooping of a braided `C` into its module categories carries the tensor
product of the delooping to the chosen products of module categories, the component at the point
being the multiplication `C ⊠ C ⟶ C` and the cells being the interchange.

## Main definitions and results

* `HigherFusion.Suspension.chiTrans`: the strong transformation.
* `HigherFusion.Suspension.chiEquiv`: it as an equivalence of homomorphisms.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalOpposite
open TensorCat TensorCat.Suspension
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace HigherFusion.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ]
  [MonoidalLinear k Cᴹᵒᵖ] [IsMultifusion k Cᴹᵒᵖ]
  (P : Products.{w, v, u} k Cᴹᵒᵖ)

/-- The tensor comparison: the multiplication, with the interchange as naturality. -/
def chiTrans :
    ((inclusion k C).prod (inclusion k C)).comp P.tensor ⟶
      (deloopTensor C).comp (inclusion k C) where
  app _ := mulHom P
  naturality f := inclusionNat P (MonoidalSingleObj.star C) f.1 f.2
  naturality_naturality η :=
    inclusionNat_naturality P (MonoidalSingleObj.star C) η.1 η.2
  naturality_id _ := inclusionNat_id P (MonoidalSingleObj.star C)
  naturality_comp f g :=
    inclusionNat_comp P (MonoidalSingleObj.star C) f.1 g.1 f.2 g.2

/-- The tensor comparison is an equivalence of homomorphisms. -/
theorem isEquivalence_chiTrans : Bicategory.IsEquivalence (chiTrans P) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ => isEquivalence_mulHom P

/-- The tensor comparison as an adjoint equivalence. -/
def chiEquiv :
    Bicategory.Equivalence (((inclusion k C).prod (inclusion k C)).comp P.tensor)
      ((deloopTensor C).comp (inclusion k C)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (isEquivalence_chiTrans P).choose_spec.1.some
    (isEquivalence_chiTrans P).choose_spec.2.some

end HigherFusion.Suspension

end
