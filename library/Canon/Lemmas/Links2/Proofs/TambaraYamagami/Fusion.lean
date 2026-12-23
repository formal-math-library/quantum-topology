/-
The fusion rules of Tambara–Yamagami categories.
-/
import Canon.Other.Proofs.Category.TambaraYamagami.Category
import Canon.TambaraYamagami.FusionRing

/-!
# The fusion rules of Tambara–Yamagami categories

`Canon.TambaraYamagamiDatum.fusion x y` is the finite set of the labels that occur in the product of
the labels `x` and `y`.  These are the products of the basis elements of the official
Tambara–Yamagami fusion ring, for every finite group: each label of the set occurs once, and no
other label does.

## Main results

* `Published2.Links.TambaraYamagami.basis_mul_basis`: the product of two basis elements.
* `Published2.Links.TambaraYamagami.mem_fusion_iff`: the labels with a non-zero coefficient.
-/

open Canon.TambaraYamagamiDatum

namespace Published2.Links.TambaraYamagami

variable {A : Type*} [Group A] [Fintype A]

/-- **The fusion rules.** In the fusion ring of a finite group the product of the basis elements of
two labels is the sum of those of the labels in `Canon.TambaraYamagamiDatum.fusion x y`. -/
theorem basis_mul_basis (x y : Option A) :
    (_root_.TambaraYamagami.FusionRing A).basis x * (_root_.TambaraYamagami.FusionRing A).basis y =
      ∑ z ∈ fusion x y, (_root_.TambaraYamagami.FusionRing A).basis z := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp only [fusion, Finset.sum_singleton]
  · refine (_root_.TambaraYamagami.FusionRing.Carrier.basis_none_mul_none A).trans ?_
    rw [finsum_eq_sum_of_fintype, Finset.sum_map]
    rfl
  · exact _root_.TambaraYamagami.FusionRing.Carrier.basis_none_mul_some A b
  · exact _root_.TambaraYamagami.FusionRing.Carrier.basis_some_mul_none A a
  · exact _root_.TambaraYamagami.FusionRing.Carrier.basis_some_mul_some A a b

/-- A label belongs to `Canon.TambaraYamagamiDatum.fusion x y` exactly when its coefficient in the
product of `x` and `y` in the official fusion ring is not zero. -/
theorem mem_fusion_iff (x y z : Option A) :
    z ∈ fusion x y ↔ (_root_.TambaraYamagami.FusionRing A).basis.repr
      ((_root_.TambaraYamagami.FusionRing A).basis x *
        (_root_.TambaraYamagami.FusionRing A).basis y) z ≠ 0 := by
  classical
  rw [basis_mul_basis, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end Published2.Links.TambaraYamagami
