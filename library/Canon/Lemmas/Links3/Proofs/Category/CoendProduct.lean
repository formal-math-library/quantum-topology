/-
The product and the isomorphisms of coend algebras.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Other.Proofs.Lemmas.Category.Coend.Algebra
import Canon.Other.Proofs.Lemmas.Category.Coend.Product

/-!
# The product and the isomorphisms of coend algebras

The proofs describe the product of a coend algebra by its components, and compare two coend algebras
by an isomorphism.  Both belong to the official coend algebras.
-/

universe v u

open CategoryTheory MonoidalCategory FactorizationHomology.Bridge

namespace Published3.Links.CoendProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The components of the product**: for a coend algebra `F` and objects `V`, `W` with duals, the
component is the product of `F` on the maps of the two pairs. -/
theorem mulComponent_eq (F : BraidedCategory.CoendAlgebra C) (V V' W W' : C) [ExactPairing V V']
    [ExactPairing W W'] :
    Canon.CoendCowedge.mulComponent ⟨F.X, F.ι, fun f => (F.dinatural _ _ f).symm⟩ V V' W W' =
      (@BraidedCategory.CoendAlgebra.ι C _ _ _ F V ⟨V'⟩ ⊗ₘ
        @BraidedCategory.CoendAlgebra.ι C _ _ _ F W ⟨W'⟩) ≫ F.mul :=
  (@BraidedCategory.CoendAlgebra.mul_ι C _ _ _ F V W ⟨V'⟩ ⟨W'⟩).symm

/-- **The isomorphism of two coend algebras**: it is the one isomorphism of the algebras which is
compatible with the maps of the pairs. -/
theorem eq_monIso_iff (F G : Canon.CoendAlgebra C)
    (e : (coendOfOther F).toMon ≅ (coendOfOther G).toMon) : e = Canon.CoendAlgebra.monIso F G ↔
      ∀ (V : C) [HasRightDual V], (coendOfOther F).ι V ≫ e.hom.hom = (coendOfOther G).ι V := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl V _
    exact Canon.CoendAlgebra.ι_comparison F G V
  · refine Iso.ext (Mon.Hom.ext (F.isUniversal.hom_ext fun V _ => ?_))
    exact (h V).trans (Canon.CoendAlgebra.ι_comparison F G V).symm

end Published3.Links.CoendProduct
