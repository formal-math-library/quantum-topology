/-
The dual Coxeter number of a Cartan datum.
-/
import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The dual Coxeter number

`Canon.CartanDatum.dualCoxeterNumber` is the official dual Coxeter number, for every Cartan datum on
a finite index set: a highest root in the sense of `Canon.CartanDatum.IsHighestRoot` is a greatest
root, and a datum without a greatest root has the value `1` in both parts of the library.

## Main results

* `Published2.Links.DualCoxeterNumber.isHighestRoot_toOther_iff`: highest roots.
* `Published2.Links.DualCoxeterNumber.dualCoxeterNumber_toOther`: dual Coxeter numbers.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Published2.Links.DualCoxeterNumber

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- A highest root among the positive roots is a greatest root, and conversely. -/
theorem isHighestRoot_toOther_iff {θ : I →₀ ℤ} :
    C.toOther.IsHighestRoot θ ↔ IsGreatest C.roots ⇑θ := by
  classical
  have hs : ∀ i, (Pi.single i 1 : I → ℤ) ∈ C.roots := fun i =>
    C.mem_roots_iff_exists_wordProd.2 ⟨[], i, rfl⟩
  constructor
  · rintro ⟨hθ, h⟩
    have hθ' := C.mem_positiveRoots_toOther.1 hθ
    refine ⟨hθ'.1, fun γ hγ => ?_⟩
    obtain ⟨w, i, hw⟩ := C.mem_roots_iff_exists_wordProd.1 hγ
    rcases C.wordProd_single_nonneg_or_nonpos w i with h0 | h0
    · have := h (Finsupp.equivFunOnFinite.symm γ)
        (C.mem_positiveRoots_toOther.2 ⟨by simpa using hγ, fun j => by simpa [← hw] using h0 j⟩)
      exact fun j => by simpa using this j
    · exact fun j => (hw ▸ h0 j : γ j ≤ 0).trans (hθ'.2 j)
  · rintro ⟨hθ, h⟩
    refine ⟨C.mem_positiveRoots_toOther.2 ⟨hθ, fun i => ?_⟩, fun γ hγ j =>
      h (C.mem_positiveRoots_toOther.1 hγ).1 j⟩
    have := h (hs i) i
    rw [Pi.single_eq_same] at this
    exact zero_le_one.trans this

/-- **The dual Coxeter number** is the same in both parts of the library, for every Cartan datum. -/
theorem dualCoxeterNumber_toOther : C.toOther.dualCoxeterNumber = C.dualCoxeterNumber := by
  rw [Canon.CartanDatum.dualCoxeterNumber, dualCoxeterNumber]
  congr 1
  by_cases h : ∃ θ ∈ C.roots, ∀ β ∈ C.roots, β ≤ θ
  · have hθ : IsGreatest C.roots C.highestRoot := by
      rw [highestRoot, greatestRoot, dif_pos h]
      exact ⟨h.choose_spec.1, h.choose_spec.2⟩
    have hset : {θ | C.toOther.IsHighestRoot θ} =
        {Finsupp.equivFunOnFinite.symm C.highestRoot} := Set.ext fun θ => by
      rw [Set.mem_ofPred_eq, isHighestRoot_toOther_iff, Set.mem_singleton_iff,
        Equiv.eq_symm_apply]
      exact ⟨fun h' => h'.unique hθ, fun e => (show ⇑θ = C.highestRoot from e) ▸ hθ⟩
    rw [hset, Set.image_singleton, csSup_singleton, weightPairing_toOther, form_toOther_self,
      weylVector_toOther, corootPairing]
    simp
  · have hset : {θ | C.toOther.IsHighestRoot θ} = ∅ := Set.eq_empty_of_forall_notMem fun θ hθ =>
      h ⟨θ, ((isHighestRoot_toOther_iff C).1 hθ).1, ((isHighestRoot_toOther_iff C).1 hθ).2⟩
    rw [hset, Set.image_empty, csSup_empty, highestRoot, greatestRoot, dif_neg h, corootPairing]
    simp [form]

end Published2.Links.DualCoxeterNumber
