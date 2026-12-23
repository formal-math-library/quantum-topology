/-
The minors of any number of frames as determinants of lists of vectors.
-/
import Canon.Lemmas.FockGoncharov.FrameDeterminant

/-!
# Minors of frames as determinants of lists

The minor `Δ_{a₁, …, a_k}` of `k` frames of `K^m` is the determinant of the list of the first `a₁`
vectors of the first frame, then the first `a₂` vectors of the second one, and so on.  The frames
are arbitrary families of `m` vectors.

## Main statement

* `Published2.AffineFlags.wedgeMinor_eq_rowsDet`.
-/

open FockGoncharov HigherTeichmuller Matrix

namespace Published2.AffineFlags

variable {K : Type*} [Field K] {m : ℕ}

/-- A member of one of several lists, found in their concatenation. -/
theorem getD_flatten_ofFn {α : Type*} (d : α) {k : ℕ} (L : Fin k → List α) (i : Fin k) {r : ℕ}
    (hr : r < (L i).length) :
    (List.ofFn L).flatten.getD ((∑ t : Fin i, (L (Fin.castLE i.2.le t)).length) + r) d =
      (L i).getD r d := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases (fun hr => ?_) (fun i hr => ?_) i hr
    · have h : ∑ t : Fin ((0 : Fin (k + 1)) : ℕ), (L (Fin.castLE (Fin.is_le') t)).length = 0 :=
        Fin.sum_univ_zero _
      rw [h, Nat.zero_add]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
    · rw [← ih (fun j => L j.succ) i hr]
      have h : ∑ t : Fin (i.succ : ℕ), (L (Fin.castLE i.succ.2.le t)).length =
          (L 0).length + ∑ t : Fin i, (L (Fin.castLE i.2.le t).succ).length :=
        Fin.sum_univ_succ _
      rw [h, Nat.add_assoc]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- **Minors of frames.** For `∑ a = m` the minor `Δ_a` of the frames `x` is the determinant of the
list of the first `a i` vectors of the frames `x i`, one frame after the other. -/
theorem wedgeMinor_eq_rowsDet {k : ℕ} (x : Fin k → Fin m → Fin m → K) (a : Fin k → ℕ)
    (h : ∑ i, a i = m) :
    wedgeMinor x a = rowsDet (List.ofFn fun i => prefixCols (Matrix.of (x i))ᵀ (a i)).flatten := by
  rw [wedgeMinor, dif_pos h, rowsDet]
  refine congrArg Matrix.det ?_
  ext j c
  obtain ⟨⟨i, r⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr h)).surjective j
  have hle : ∀ i, a i ≤ m := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)).trans h.le
  have hv : (((finSigmaFinEquiv.trans (finCongr h)) ⟨i, r⟩ : Fin m) : ℕ) =
      (∑ t : Fin i, a (Fin.castLE i.2.le t)) + r := finSigmaFinEquiv_apply ⟨i, r⟩
  have hr : (r : ℕ) < m := r.2.trans_le (hle i)
  have hlist := getD_flatten_ofFn (0 : Fin m → K)
    (fun i => prefixCols (Matrix.of (x i))ᵀ (a i)) i (r := r) (by simp)
  simp only [length_prefixCols] at hlist
  simp only [rowsMatrix, Matrix.of_apply, hv, hlist]
  rw [prefixCols_getD _ r.2, colVec, dif_pos hr]
  let f : ((i : Fin k) × Fin (a i)) → Fin m → K := fun p => x p.1 (Fin.castLE (hle p.1) p.2)
  exact congrFun (congrArg f ((finSigmaFinEquiv.trans (finCongr h)).symm_apply_apply ⟨i, r⟩)) c

end Published2.AffineFlags
