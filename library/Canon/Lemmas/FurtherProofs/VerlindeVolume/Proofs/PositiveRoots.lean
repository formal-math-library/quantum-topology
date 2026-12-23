import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.RootSystem.LongestLength

/-!
# Positive roots in the root lattice

The positive roots of a Cartan datum, as elements of the free group on the simple roots.

## Main results

* `QuantumGroup.CartanDatum.mem_positiveRoots_iff_coe`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- An element of the root lattice is a positive root if its coefficients are those of one. -/
theorem mem_positiveRoots_iff_coe {x : I →₀ ℤ} :
    x ∈ C.toOther.positiveRoots ↔ ⇑x ∈ C.positiveRoots := by
  refine and_congr ⟨?_, fun hx => ?_⟩ Iff.rfl
  · rintro ⟨g, hg, i, rfl⟩
    obtain ⟨w, rfl⟩ := C.toOther.exists_wordProd_eq hg
    exact C.mem_roots_iff_exists_wordProd.2 ⟨w, i, by rw [wordProd_toOther_apply]⟩
  · obtain ⟨w, i, hw⟩ := C.mem_roots_iff_exists_wordProd.1 hx
    exact ⟨_, C.toOther.wordProd_mem_weylGroup w, i, by
      rw [wordProd_toOther_apply]; exact DFunLike.coe_injective hw⟩

end QuantumGroup.CartanDatum
