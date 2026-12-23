import Canon.Lemmas.Ptolemy.TupleTarget
import Canon.Published2.Ptolemy.Coordinates

/-!
# Cosets in general position

The proofs call cosets of the upper unitriangular subgroup of `SL(n, ℂ)` in general position when
the members of their flags whose dimensions add up to `n` span `ℂ ^ n`. These are the official
generic tuples, those with nonzero Ptolemy coordinates.

## Main results

* `Published2.Links.Ptolemy.isGeneralPosition_iff`
-/

open Matrix _root_.Ptolemy

namespace Published2.Links.Ptolemy

/-- **Cosets are in general position exactly when they are officially generic**, for tuples of any
length. -/
theorem isGeneralPosition_iff {n k : ℕ}
    (x : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    IsGeneralPosition x ↔ Ptolemy.IsGeneric x := by
  refine forall₂_congr fun t ht => ?_
  set M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r j =>
    (x (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).1).out.1 r
      (Fin.castLE ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
        ht.le) (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).2) with hM
  have hspan : ⨆ i, _root_.Ptolemy.cosetFlag (x i) (t i) = Submodule.span ℂ (Set.range M.col) := by
    simp only [_root_.Ptolemy.cosetFlag, ← Submodule.span_iUnion]
    congr 1
    ext v
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio, Set.mem_range]
    constructor
    · rintro ⟨i, a, ha, rfl⟩
      have hn : a < n := ha.trans_le
        (ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      obtain ⟨j, hj⟩ : ∃ j, finSigmaFinEquiv.symm (Fin.cast ht.symm j) = ⟨i, a, ha⟩ :=
        ⟨Fin.cast ht (finSigmaFinEquiv ⟨i, a, ha⟩), by simp⟩
      refine ⟨j, funext fun r => ?_⟩
      rw [colSeq_apply _ hn, hM, Matrix.col_apply, Matrix.of_apply, hj]
      rfl
    · rintro ⟨j, rfl⟩
      exact ⟨_, _, (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).2.2,
        funext fun r => colSeq_apply _ _ r⟩
  rw [hspan, show Ptolemy.coordinate x t ht = M.det from rfl, ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
  exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp),
    fun h => h.span_eq_top_of_card_eq_finrank' (by simp)⟩

end Published2.Links.Ptolemy
