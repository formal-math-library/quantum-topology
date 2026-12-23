import Canon.Lemmas.Links3.Proofs.Quasicategory.EquivalentMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Tuples
import Canon.Published3.InfinityCat.EnTensorProduct

/-!
# Tensor products in an `E_n`-monoidal quasicategory

The proofs form the tensor product of the maps at the cells of a box, and that of two maps in one of
the `n` directions, in a quasicategory with a strict `E_n`-monoidal structure.  These are the
official tensor products in the diagram of this structure.

## Main results

* `Published3.Links.GridTensorProduct.isTensor_iff`
* `Published3.Links.GridTensorProduct.isBinaryTensor_iff`
-/

universe u

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplex

namespace Published3.Links.GridTensorProduct

variable {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) {A : SSet.{u}}

/-- **The tensor product of a grid** of maps. -/
theorem isTensor_iff (a : Fin n → ℕ) (f : (Fin n → ℕ) → (A ⟶ C.underlying))
    (g : A ⟶ C.underlying) : C.IsTensor a f g ↔
      EnMonoidalDiagram.IsTensorProduct C.diagram (box a) (fun c => f fun i => c i) g := by
  have := C.isQuasicategory (op (one n))
  have key (f g : A ⟶ C.underlying) : SSet.AreEquivalentMaps f g ↔
      InfinityCat.AreNaturallyEquivalent f g :=
    EquivalentMaps.areEquivalentMaps_iff.trans
      FoundationalLemmas.Joyal.natEquiv_iff_areNaturallyEquivalent
  exact exists_congr fun Φ => and_congr (forall_congr' fun c => key _ _) (key _ _)

/-- **The tensor product of two maps** in one of the directions. -/
theorem isBinaryTensor_iff (i : Fin n) (x y g : A ⟶ C.underlying) : C.IsBinaryTensor i x y g ↔
    EnMonoidalDiagram.IsBinaryTensorProduct C.diagram i x y g := by
  have hI : box (twoIn i) = Function.update (fun _ => ⦋1⦌) i ⦋2⦌ :=
    (Function.comp_update SimplexCategory.mk (fun _ => 1) i 2 :)
  rw [EnMonoidalDiagram.IsBinaryTensorProduct, ← hI]
  exact isTensor_iff C _ _ _

end Published3.Links.GridTensorProduct
