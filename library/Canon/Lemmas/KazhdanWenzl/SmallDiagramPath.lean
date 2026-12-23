/-
Tableaux of diagrams inside the rectangle of fewer than `n` rows and `l - n` columns.
-/
import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux
import Canon.Lemmas.Young.LastCell

/-!
# Tableaux of diagrams with fewer than `n` rows

A standard tableau whose diagram has fewer than `n` rows and first row of length at most `l - n`
is the tableau of a path of alcove diagrams.  As all cells that can be added along it lie in the
first `n` rows, its element in the Hecke algebra does not change when more rows are allowed.

## Main results

* `HeckeAlgebraB.ContentRep.stdElt_eq_of_colLen_lt`: the element for `n` and for `n' ≥ n` rows.
* `HeckeAlgebraB.ContentRep.IsRegular.of_colLen_lt`: regularity for `n'` rows.
* `KazhdanWenzl.Alc.exists_pathStd_eq`: the tableau is the tableau of a path.
-/

namespace YoungDiagram

/-- A smaller diagram has shorter rows. -/
theorem rowLen_le_rowLen_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  by_contra hlt
  exact lt_irrefl _ (mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 (not_le.1 hlt))))

namespace Std

/-- A standard tableau of a diagram with at most `n` rows and at most `K` columns is an alcove
path for `n` rows and the level `K`. -/
theorem isAlcovePath_of_rowLen_le {n K : ℕ} : ∀ {m : ℕ} (T : Std m), T.shape.colLen 0 ≤ n →
    T.shape.rowLen 0 ≤ K → T.IsAlcovePath n K
  | 0, _, _, _ => trivial
  | _ + 1, T, hc, hr =>
    ⟨⟨hc, hr.trans (Nat.le_add_left _ _)⟩,
      isAlcovePath_of_rowLen_le T.trunc (T.colLen_shape_trunc_le.trans hc)
        ((rowLen_le_rowLen_of_le T.shape_trunc_covBy.le 0).trans hr)⟩

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ} {n n' : ℕ}

/-- The cells that can be added to a diagram with fewer than `n` rows lie in the first `n`
rows. -/
theorem addContents_eq_of_colLen_lt {μ : YoungDiagram} (h : μ.colLen 0 < n) (hn : n ≤ n') :
    addContents n' μ = addContents n μ := by
  ext c
  simp only [mem_addContents]
  constructor
  · rintro ⟨i, -, hi, hc⟩
    refine ⟨i, ?_, hi, hc⟩
    rcases hi with rfl | hi
    · omega
    · have h1 : (i - 1, 0) ∈ μ := mem_iff_lt_rowLen.2 (by omega)
      have h2 := mem_iff_lt_colLen.1 h1
      omega
  · rintro ⟨i, hi, h'⟩
    exact ⟨i, by omega, h'⟩

/-- The element of a tableau with fewer than `n` rows is the same for `n' ≥ n` rows. -/
theorem stdElt_eq_of_colLen_lt (hn : n ≤ n') : ∀ {m : ℕ} (S : Std m), S.shape.colLen 0 < n →
    stdElt t n' m S = stdElt t n m S
  | 0, _, _ => rfl
  | m + 1, S, h => by
    have h' : S.trunc.shape.colLen 0 < n := lt_of_le_of_lt S.colLen_shape_trunc_le h
    rw [stdElt_succ, stdElt_succ, stdElt_eq_of_colLen_lt hn S.trunc h', lagElt, lagElt, lagPoly,
      lagPoly, addContents_eq_of_colLen_lt h' hn]

/-- A regular tableau with fewer than `n` rows is regular for `n' ≥ n` rows. -/
theorem IsRegular.of_colLen_lt (hn : n ≤ n') : ∀ {m : ℕ} {S : Std m}, S.shape.colLen 0 < n →
    IsRegular t n S → IsRegular t n' S
  | 0, _, _, _ => trivial
  | m + 1, S, h, hS => by
    have h' : S.trunc.shape.colLen 0 < n := lt_of_le_of_lt S.colLen_shape_trunc_le h
    rw [isRegular_succ_iff, addContents_eq_of_colLen_lt h' hn]
    exact ⟨IsRegular.of_colLen_lt hn h' hS.1, hS.2.1, hS.2.2⟩

end ContentRep

end HeckeAlgebraB

namespace KazhdanWenzl

namespace Alc

open YoungDiagram

variable {n l : ℕ}

/-- Every alcove path is the tableau of a path of alcove diagrams. -/
theorem exists_pathStd_eq : ∀ {m : ℕ} (T : Std m), T.IsAlcovePath n (l - n) →
    ∀ μ : Alc n l m, μ.1.1 = T.shape → ∃ s : PieriPath (edge n l) m μ, pathStd n l s = T
  | 0, T, _, μ, _ => ⟨default, Subsingleton.elim _ _⟩
  | m + 1, T, hT, ν, hν => by
    obtain ⟨μ, hμ⟩ : ∃ μ : Alc n l m, μ.1.1 = T.trunc.shape :=
      ⟨ofIsAlcove hT.trunc.isAlcove T.trunc.card_shape, rfl⟩
    obtain ⟨s, hs⟩ := exists_pathStd_eq T.trunc hT.trunc μ hμ
    have h : edge n l m μ ν := edge_of_covBy (by rw [hμ, hν]; exact T.shape_trunc_covBy)
    refine ⟨⟨⟨μ, h⟩, s⟩, Std.ext fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      rw [pathStd_box_last]
      refine (eq_newCell (covBy_of_edge h) ?_ ?_).symm
      · rw [hν]
        exact Std.mem_shape.2 ⟨_, rfl⟩
      · rw [hμ]
        exact T.box_last_notMem_shape_trunc
    | cast j =>
      rw [← Std.trunc_box, trunc_pathStd, hs, Std.trunc_box]

end Alc

end KazhdanWenzl
