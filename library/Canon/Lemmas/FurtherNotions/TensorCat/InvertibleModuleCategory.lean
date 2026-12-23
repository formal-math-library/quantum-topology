/-
Invertible module categories over a braided fusion category have an inverse on both sides.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.BimoduleInverse

/-!
# Invertible module categories and inverses on both sides

`TensorCat.SemisimpleModuleCat.IsInvertible` asks for one product of `M` to be `C`. A bimodule
category is invertible when some `N` has both `M ⊠_C N` and `N ⊠_C M` equivalent to `C`, and a
module category over a braided category is a bimodule category through the braiding. Over a braided
finite tensor category that is semisimple, so over every braided fusion category, the two
conditions agree, whether `N` ranges over the module categories or over all bimodule categories.

* `FurtherNotions.isInvertible_iff_exists_equivalent_self`: with `N` a module category.
* `FurtherNotions.isInvertible_iff_exists_bimodule`: with `N` a bimodule category.
-/

namespace FurtherNotions

open TensorCat TensorCat.SemisimpleModuleCat FurtherTheory.PicardClosure CategoryTheory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- A product of module categories that is equivalent to `C` can be replaced by `C` itself. -/
theorem nonempty_product_self_of_isEquivalent {M N P : SemisimpleModuleCat k C}
    (c : Product M N P) (h : P.IsEquivalent (self C)) : Nonempty (Product M N (self C)) :=
  nonempty_product_self_of_class <| by
    rw [← bimodClassOf_product c, (bimodClassOf_eq_iff P (self C)).2 h, bimodClassOf_self]

variable (M : SemisimpleModuleCat k C)

/-- **An invertible module category has an inverse on both sides.** A module category `M` over a
braided fusion category is invertible exactly when some module category `N` has both products
`M ⊠_C N` and `N ⊠_C M` equivalent to `C`. -/
theorem isInvertible_iff_exists_equivalent_self :
    M.IsInvertible ↔ ∃ N P Q : SemisimpleModuleCat k C,
      (Nonempty (Product M N P) ∧ P.IsEquivalent (self C)) ∧
        Nonempty (Product N M Q) ∧ Q.IsEquivalent (self C) := by
  have hC : (self C).IsEquivalent (self C) := (bimodClassOf_eq_iff _ _).1 rfl
  exact ⟨fun ⟨N, h⟩ => ⟨N, self C, self C, ⟨h, hC⟩, nonempty_product_symm h, hC⟩,
    fun ⟨N, _, _, ⟨⟨c⟩, h⟩, _⟩ => ⟨N, nonempty_product_self_of_isEquivalent c h⟩⟩

/-- **Invertibility as a bimodule category.** A module category `M` over a braided fusion category
is invertible exactly when some bimodule category `N` has both products `M ⊠_C N` and `N ⊠_C M`
equal to `C`, for the bimodule category that the braiding makes of `M`. -/
theorem isInvertible_iff_exists_bimodule :
    M.IsInvertible ↔ ∃ N : FinBimodCat k C C,
      Nonempty (FinBimodCat.Composite M.toBimod N (FinBimodCat.regular C)) ∧
        Nonempty (FinBimodCat.Composite N M.toBimod (FinBimodCat.regular C)) :=
  isInvertible_iff_isInvertible_toBimod

end FurtherNotions
