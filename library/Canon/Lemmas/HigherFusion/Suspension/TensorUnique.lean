/-
Existence and uniqueness of the monoidal structure given by the relative Deligne product.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionProduct
import Canon.Lemmas.FurtherTheory.RelativeDeligneTransport
import Canon.Lemmas.HigherFusion.Suspension.RelativeDeligne
import Canon.Lemmas.Supplements.Suspension.InducedStructure

/-!
# The monoidal 2-category of module categories of a braided fusion category

Over an algebraically closed field of characteristic zero the finite semisimple module categories of
a braided fusion category have a monoidal structure with the relative Deligne product as product,
and only one: the identity is monoidal between any two.

## Main results

* `HigherFusion.Suspension.exists_relativeDeligneTensor_and_unique`
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory TensorCat TensorCat.Suspension
open FurtherTheory.RelativeDeligne
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion.Suspension

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type (max u v)) [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction mopIsMultifusion mopRightAction

/-- **The monoidal 2-category of module categories**: the relative Deligne product over a braided
fusion category is the product of a monoidal structure on the finite semisimple module categories,
and the identity is a monoidal homomorphism to every other such structure. -/
theorem exists_relativeDeligneTensor_and_unique :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
      Nonempty (RelativeDeligneTensor M) ∧
      ∀ M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
        Nonempty (RelativeDeligneTensor M') →
          ∃ L : MonoidalHomomorphism M M', L.toPseudofunctor = Pseudofunctor.id _ := by
  have key (M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ))
      (d : RelativeDeligneTensor M) : Nonempty (DeloopingExtension M) := by
    let F := @RelativeDeligneFunctor.mk k _ B _ _ _ _ (reverseBraiding B) _ _ _ _ d.box
      d.isRelativeDeligneProduct d.boxLinear d.lineator_natural d.lineator_balancing d.boxMap
      d.boxMap_natural d.boxMap_balancing d.boxMap_lineator d.boxMap_map₂ d.boxMap_comp d.boxMap_id
    let _ := reverseBraiding B
    let P := products F
    let e := equivalenceTensor F P
    exact FurtherTheory.nonempty_deloopingExtension.{w, v, u} k P
      (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm)
  have hM : ∃ M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
      Nonempty (RelativeDeligneTensor M) := by
    let _ := reverseBraiding B
    obtain ⟨P⟩ := nonempty_products.{w, v, u} k B
    exact ⟨P.monoidalBicategory, nonempty_relativeDeligneTensor.{w, v, u} k B P⟩
  obtain ⟨M, ⟨d⟩⟩ := hM
  refine ⟨M, ⟨d⟩, fun M' ⟨d'⟩ => ?_⟩
  obtain ⟨e⟩ := key M d
  obtain ⟨e'⟩ := key M' d'
  exact e.exists_toPseudofunctor_eq_id e'.extension e'.extensionIso

end HigherFusion.Suspension
