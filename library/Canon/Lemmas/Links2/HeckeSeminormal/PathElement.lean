import Canon.Lemmas.Hecke.Seminormal.PathElementMatrix
import Canon.Lemmas.Links.Hecke.JucysMurphy
import Canon.Published2.HeckeSeminormal.PathIdempotent

/-!
# The path elements of the library and the official path idempotents

The path element of a standard tableau for `N` rows is built from the cells in the first `N` rows
that can be added.  If the tableau has at most `N` entries, these are all cells that can be added.

## Main results

* `Published2.HeckeSeminormal.pathIdempotent_eq_stdElt`: the path idempotents are these elements;
* `Published2.HeckeSeminormal.pathIdempotent_eq_matUnit`: for a generic parameter they are the
  diagonal matrix units.
-/

namespace Published2.HeckeSeminormal

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

variable {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ}

/-- The Murphy operators are those of the library. -/
theorem jucysMurphy_eq_jm (i : Fin (n + 1)) :
    Published.Hecke.jucysMurphy ((t : R) - 1) (t : R) i = jm t (n + 1) i := by
  induction i using Fin.induction with
  | zero => exact Published.Hecke.jucysMurphy_zero _ _
  | succ i ih =>
    rw [Published.Hecke.jucysMurphy_succ, ih]
    exact (jm_succ_of_lt (m := n + 1) t (i := i) i.2).symm

/-- All cells that can be added to a diagram with `n` cells lie in the first `n + 1` rows. -/
theorem addContents_shape {N : ℕ} (hN : n < N) (V : Std n) :
    addContents N V.shape = addContents (n + 1) V.shape := by
  ext c
  simp only [mem_addContents]
  refine exists_congr fun i => and_congr_left fun h => ⟨fun _ => ?_, fun h => by omega⟩
  obtain ⟨h0 | h0, -⟩ := h
  · omega
  · obtain ⟨j, hj⟩ := Std.mem_shape.1 (mem_iff_lt_rowLen.2 (Nat.zero_lt_of_lt h0))
    have := V.isStdSeq.fst_le j
    rw [hj] at this
    omega

/-- The path idempotent of a tableau is its path element for any number of rows that is not smaller
than the number of its entries. -/
theorem pathIdempotent_eq_stdElt {N : ℕ} : ∀ {n : ℕ}, n ≤ N → ∀ V : Std n,
    pathIdempotent t V = stdElt t N n V
  | 0, _, _ => rfl
  | n + 1, hN, V => by
    rw [pathIdempotent, stdElt_succ, pathIdempotent_eq_stdElt (n.le_succ.trans hN) V.trunc,
      jucysMurphy_eq_jm, lagElt, lagPoly, lagPoly, addContents_shape hN]
    rfl

/-- For a generic parameter the path idempotents are the diagonal matrix units of the library. -/
theorem pathIdempotent_eq_matUnit {t : Rˣ} (ht : Admissible t) (V : Std n) :
    pathIdempotent t V = matUnit ht V V := by
  apply seminormalRep_injective ht n
  ext U W
  rw [pathIdempotent_eq_stdElt t le_rfl, seminormalRep_matUnit ht rfl, Matrix.single_apply]
  by_cases h : U = W
  · subst h
    rw [seminormalRep_stdElt_apply_self ht n n V U]
    · simp only [eq_comm, and_self]
    · by_contra hlt
      obtain ⟨j, hj⟩ := Std.mem_shape.1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))
      have := U.isStdSeq.fst_le j
      rw [hj] at this
      omega
  · rw [seminormalRep_stdElt_apply_of_ne ht n n V _ _ h, if_neg fun h' => h (h'.1.symm.trans h'.2)]

end Published2.HeckeSeminormal
