import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.Other.Proofs.Lemmas.Category.Modular.Datum.Tables

/-!
# The fusion numbers of the integer spins

The official fusion numbers of `SU(2)` at level `k`, `AffineSl2.fusionCoeff`, have the weights
`0, …, k` as labels, twice the spins. The table `Canon.evenSpinFusion` of the integer spins is the
part of them with even weights, in the order of the weights.

## Main results

* `Published2.Links.EvenSpin.evenSpinFusion_eq_fusionCoeff`: the fusion numbers of the spins
  `a, b, c` are those of the weights `2a, 2b, 2c`, at every level.
* `Published2.Links.EvenSpin.exists_equiv_even`: at an odd level `k` the `(k + 1) / 2` labels of the
  table are all the even weights.
-/

namespace Published2.Links.EvenSpin

/-- The fusion numbers of the integer spins at any level are the official fusion numbers of the
doubled labels. -/
theorem evenSpinFusion_eq_fusionCoeff (k : ℕ) {n : ℕ} (a b c : Fin n) :
    Canon.evenSpinFusion k a b c = AffineSl2.fusionCoeff k (2 * a) (2 * b) (2 * c) := by
  rw [Canon.evenSpinFusion, AffineSl2.fusionCoeff]
  refine if_congr ?_ rfl rfl
  push_cast
  omega

/-- At an odd level the integer spins are, in their order, all the even weights, with the official
fusion numbers. -/
theorem exists_equiv_even {k : ℕ} (hk : Odd k) :
    ∃ e : Fin ((k + 1) / 2) ≃o {i : Fin (k + 1) // Even i.1}, ∀ a b c,
      Canon.evenSpinFusion k a b c = AffineSl2.fusionCoeff k (e a).1 (e b).1 (e c).1 := by
  obtain ⟨m, rfl⟩ := hk
  refine ⟨StrictMono.orderIsoOfSurjective
    (fun a => ⟨⟨2 * a, by have := a.2; omega⟩, even_two_mul _⟩)
    (fun a b h => Subtype.mk_lt_mk.2 (Fin.mk_lt_mk.2 (by have : a.1 < b.1 := h; omega)))
    fun ⟨i, hi⟩ => ?_, fun a b c => evenSpinFusion_eq_fusionCoeff _ a b c⟩
  obtain ⟨j, hj⟩ := hi
  exact ⟨⟨j, by have := i.2; omega⟩, Subtype.ext (Fin.ext (by simp; omega))⟩

end Published2.Links.EvenSpin
