import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensor
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SlotInjective

/-!
# Tensor products on homology kill no tuple of non-zero classes

## Main results

* `LanglandsTheory.IsHomologyTensor.isSlotInjective`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k} {G : A ⟶ B} {j : Fin B.index.card}

/-- **Over a field a tensor product on homology is slot injective** in all degrees. -/
theorem IsHomologyTensor.isSlotInjective (hG : IsHomologyTensor G j)
    (hF : IsField A.alg.zeroHomology) (e : Fin A.index.card → ℤ) : IsSlotInjective G j e := by
  intro x hx
  by_contra h
  push Not at h
  refine hG.classValue_ne_zero hF (ξ := fun c => QuotientAddGroup.mk (x c))
    (fun c hc h0 => h c hc (AddSubgroup.mem_addSubgroupOf.1
      ((QuotientAddGroup.eq_zero_iff (x c)).1 h0))) ?_
  rw [classValue_mk]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hx)

end LanglandsTheory

end
