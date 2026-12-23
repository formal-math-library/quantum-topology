import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.HigherFusion.Suspension.RegularPoint

/-!
# The monoidal structure of a suspension is unique

Any two monoidal structures on the module categories of a braided fusion category that extend the
delooping are equivalent.

## Main results

* `FurtherTheory.areMonoidallyEquivalent_of_deloopingExtension`: the monoidal structure of a
  suspension is unique.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion

noncomputable section

namespace FurtherTheory

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  {M M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}

/-- A monoidal structure on the module categories that extends the delooping, for the reversed
braiding, is that of any chosen products. -/
theorem areMonoidallyEquivalent_products
    (d : @DeloopingExtension k _ B _ _ _ _ (reverseBraiding B) _ _ _ M)
    (P : TensorCat.Suspension.Products.{w, v, max u v} k Bᴹᵒᵖ) :
    AreMonoidallyEquivalent k M P.monoidalBicategory := by
  obtain ⟨H, i⟩ := d
  obtain ⟨L, hL⟩ := exists_monoidalHomomorphism_to_products.{w, v, u} k P H i
  exact ⟨L, hL ▸ ⟨⟨fun X Y => inferInstanceAs (𝟭 (X ⟶ Y)).Additive,
      fun X Y => inferInstanceAs (Functor.Linear k (𝟭 (X ⟶ Y)))⟩,
    Pseudofunctor.IsBiequivalence.isEquivalence _
      ⟨fun X => ⟨X, ⟨Bicategory.Equivalence.id X⟩⟩,
        fun X Y => inferInstanceAs (𝟭 (X ⟶ Y)).IsEquivalence⟩⟩⟩

/-- **The monoidal structure of a suspension is unique**: any two monoidal structures on the module
categories of a braided fusion category that extend the delooping are equivalent. -/
theorem areMonoidallyEquivalent_of_deloopingExtension (d : DeloopingExtension M)
    (d' : DeloopingExtension M') : AreMonoidallyEquivalent k M M' := by
  have hl := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  let _ := reverseBraiding B
  obtain ⟨P⟩ := TensorCat.Suspension.nonempty_products.{w, v, u} k B
  exact areMonoidallyEquivalent_trans (areMonoidallyEquivalent_products.{w, v, u} k d P)
    (areMonoidallyEquivalent_symm k (areMonoidallyEquivalent_products.{w, v, u} k d' P))

end FurtherTheory

end
