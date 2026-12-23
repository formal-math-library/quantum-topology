/-
The number of basis vectors of simple objects and of products.
-/
import Canon.Lemmas.FusionTheory.SimpleObjects

/-!
# Counting basis vectors

The simple object of a label has one basis vector, at that label; a product has those of the
factors times those of the splittings.

## Main results

* `LatticeConjectures.card_carrier_simpleObj`, `LatticeConjectures.card_carrier_tensor`.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The simple object of `a` has one basis vector at `a` and none at the other labels. -/
theorem card_carrier_simpleObj (a c : M) :
    Fintype.card ((simpleObj T a).carrier c) = if c = a then 1 else 0 := by
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨PUnit.unit, h⟩, fun x => Subtype.ext rfl⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun x => h x.2⟩

/-- The basis of a product is made of those of the factors and of the splittings. -/
theorem card_carrier_tensor (X Y : T.Obj) (c : M) : Fintype.card ((X ⊗ Y).carrier c) =
    ∑ a, ∑ b, Fintype.card (X.carrier a) * Fintype.card (Y.carrier b) *
      Fintype.card (T.V a b c) := by
  change Fintype.card (Σ t : M × M, (X.carrier t.1 × Y.carrier t.2) × T.V t.1 t.2 c) = _
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.sum_prod_type]

end LatticeConjectures
