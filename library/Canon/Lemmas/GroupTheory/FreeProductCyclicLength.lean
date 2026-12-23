/-
Cyclically reduced products in a free product and other products of letters.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Periodic

/-!
# The cyclic length in a free product

A cyclic product of non-trivial letters, neighbours in different factors, is shortest among all
products of letters that are conjugate to it.

## Main results

* `Monoid.CoprodI.le_length_of_isConj`
-/

open Function

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A product of letters is no longer than their number. -/
theorem syllableLength_prod_le [DecidableEq ι] [∀ i, DecidableEq (G i)] (L : List (Σ i, G i)) :
    syllableLength (L.map fun l => of l.2).prod ≤ L.length := by
  induction L with
  | nil => simp [syllableLength_one]
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact (syllableLength_mul_le _ _).trans (by have := syllableLength_of_le l.2; omega)

/-- **A cyclically reduced product is shortest**: no product of fewer letters is conjugate
to it. -/
theorem le_length_of_isConj {n : ℕ} (hn : 2 ≤ n) (s : ℕ → Σ i, G i) (hper : Periodic s n)
    (halt : ∀ k, (s k).1 ≠ (s (k + 1)).1) (hne : ∀ k, (s k).2 ≠ 1) {L : List (Σ i, G i)}
    (h : IsConj ((List.range n).map fun k => of (s k).2).prod (L.map fun l => of l.2).prod) :
    n ≤ L.length := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set S : List (Σ i, G i) := (List.range (m + 1)).map s with hS
  have h1 : ∀ l ∈ S, l.2 ≠ 1 := fun l hl => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
    exact hne k
  have hch : S.IsChain fun l l' => l.1 ≠ l'.1 := by
    rw [hS, List.isChain_iff_getElem]
    intro k hk
    simpa using halt k
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word (⟨S, h1, hch⟩ : Word G) fun e => by
    simpa [hS] using congrArg Word.toList e
  have hlist : w.toList = S := congrArg Word.toList hw
  have hij : i ≠ j := by
    have hi : i = (s 0).1 := by
      have := w.toList_head?
      rw [hlist, hS, List.head?_map, List.range_succ_eq_map] at this
      exact (congrArg Sigma.fst (Option.some.inj this)).symm
    have hj : j = (s m).1 := by
      have := w.toList_getLast?
      rw [hlist, hS, List.getLast?_map, List.range_succ, List.getLast?_concat] at this
      exact (congrArg Sigma.fst (Option.some.inj this)).symm
    rw [hi, hj, show s 0 = s (m + 1) by simpa using (hper 0).symm]
    exact (halt m).symm
  have hprod : w.prod = ((List.range (m + 1)).map fun k => of (s k).2).prod := by
    change (w.toList.map fun l => of l.2).prod = _
    rw [hlist, hS, List.map_map]
    rfl
  obtain ⟨u, hu⟩ := isConj_iff.1 h.symm
  have := w.length_le_of_conj hij (hu.trans hprod.symm)
  rw [hlist, hS, List.length_map, List.length_range] at this
  exact this.trans (syllableLength_prod_le L)

end Monoid.CoprodI
