import Canon.Lemmas.Ptolemy.TupleTarget
import Canon.Published2.Ptolemy.CosetFlag

/-!
# The flag of a coset of the unipotent group

The proofs take the flag `Ptolemy.cosetFlag x` of a coset `x` in `SL(n, ℂ) / N` from the columns of
one matrix of the coset. The official flag `Published2.Ptolemy.cosetFlag x` uses all the matrices of
the coset.

## Main results

* `Published2.Links.Ptolemy.cosetFlag_eq`
-/

open Matrix

namespace Published2.Links.Ptolemy

/-- **The flag of a coset in the proofs is the official flag**, in every dimension `j`. -/
theorem cosetFlag_eq {n : ℕ} (x : SpecialLinearGroup (Fin n) ℂ ⧸ _root_.Ptolemy.unipotentSubgroup n)
    (j : ℕ) : _root_.Ptolemy.cosetFlag x j = Published2.Ptolemy.cosetFlag x j := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, hk, rfl⟩
    by_cases hkn : k < n
    · refine Submodule.subset_span ⟨x.out, ⟨k, hkn⟩, QuotientGroup.out_eq' x, hk, ?_⟩
      ext i
      simp [_root_.Ptolemy.colSeq, hkn]
    · simp [_root_.Ptolemy.colSeq, hkn]
  · rintro _ ⟨g, i, rfl, hi, rfl⟩
    rw [_root_.Ptolemy.cosetFlag_mk]
    refine Submodule.subset_span ⟨i, hi, ?_⟩
    ext l
    simp [_root_.Ptolemy.colSeq]

end Published2.Links.Ptolemy
