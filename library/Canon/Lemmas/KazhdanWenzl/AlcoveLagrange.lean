import Canon.Lemmas.KazhdanWenzl.AlcoveRegular
import Mathlib.LinearAlgebra.Lagrange

/-!
# The Lagrange polynomials of the cells that can be added to an alcove diagram

The Lagrange polynomials `HeckeAlgebraB.ContentRep.lagPoly` of the contents of the cells in the
first `n` rows that can be added to a Young diagram have sum `1` when the quantum integers of
these contents are pairwise different. For an alcove diagram `μ` the diagrams that cover `μ`
inside the alcove correspond to these contents, except for the content of the cell after the
first row when the first row of `μ` exceeds its `n`-th row by the full level.

* `HeckeAlgebraB.ContentRep.sum_lagPoly`: the Lagrange polynomials have sum `1`.
* `KazhdanWenzl.Alc.sum_edge_eq_sum_addContents`: a sum over the alcove diagrams that cover `μ`
  is a sum over the contents of the cells that can be added to `μ` inside the alcove.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Polynomial

variable {k : Type*} [Field k]

/-- Over a field the Lagrange polynomial of a content is the Lagrange basis polynomial of
Mathlib for the nodes `[c]`, `c` a content of a cell that can be added. -/
theorem lagPoly_eq_basis (t : kˣ) (n : ℕ) (μ : YoungDiagram) (c : ℤ) :
    lagPoly t n μ c = Lagrange.basis (addContents n μ) (qnum t) c := by
  simp only [lagPoly, Lagrange.basis, Lagrange.basisDivisor, Ring.inverse_eq_inv']

/-- The content of the cell after the first row is the content of a cell that can be added. -/
theorem rowLen_zero_mem_addContents {n : ℕ} (hn : 0 < n) (μ : YoungDiagram) :
    (μ.rowLen 0 : ℤ) ∈ addContents n μ :=
  mem_addContents.2 ⟨0, hn, Or.inl rfl, by simp⟩

/-- The Lagrange polynomials of the contents of the cells in the first `n` rows that can be
added to `μ` have sum `1`, when the quantum integers of these contents are pairwise
different. -/
theorem sum_lagPoly {t : kˣ} {n : ℕ} (hn : 0 < n) {μ : YoungDiagram}
    (h : ∀ c ∈ addContents n μ, ∀ c' ∈ addContents n μ, c ≠ c' → qnum t c ≠ qnum t c') :
    ∑ c ∈ addContents n μ, lagPoly t n μ c = 1 := by
  simp only [lagPoly_eq_basis]
  exact Lagrange.sum_basis (fun c hc c' hc' hcc => by_contra fun hne => h c hc c' hc' hne hcc)
    ⟨_, rowLen_zero_mem_addContents hn μ⟩

end ContentRep

end HeckeAlgebraB

namespace KazhdanWenzl

namespace Alc

open YoungDiagram HeckeAlgebraB.ContentRep

variable {n l : ℕ}

/-- The content of the cell added along an edge of alcove diagrams is the content of a cell
in the first `n` rows that can be added to the smaller diagram. -/
theorem content_newCell_mem_addContents {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)}
    (h : edge n l m μ ν) :
    ((newCell (covBy_of_edge h)).2 : ℤ) - (newCell (covBy_of_edge h)).1 ∈
      addContents n μ.1.1 :=
  mem_addContents_iff_isAddable.2 ⟨_, isAddable_of_cells_eq_insert (newCell_notMem _)
    (cells_eq_insert_newCell _), ν.fst_lt (newCell_mem _), rfl⟩

open Classical in
/-- A sum over the alcove diagrams that cover `μ` is a sum over the contents of the cells in
the first `n` rows that can be added to `μ`, without the content of the cell after the first
row when the first row of `μ` exceeds its `n`-th row by `l - n`. -/
theorem sum_edge_eq_sum_addContents (hn : 2 ≤ n) {m : ℕ} (μ : Alc n l m)
    {M : Type*} [AddCommMonoid M] (F : ℤ → M) :
    (∑ ν : Alc n l (m + 1), if h : edge n l m μ ν then
        F (((newCell (covBy_of_edge h)).2 : ℤ) - (newCell (covBy_of_edge h)).1) else 0) =
      ∑ c ∈ (addContents n μ.1.1).filter fun c => c = (μ.1.1.rowLen 0 : ℤ) →
        μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n), F c := by
  set g : Alc n l (m + 1) → ℤ := fun ν => if h : edge n l m μ ν then
    ((newCell (covBy_of_edge h)).2 : ℤ) - (newCell (covBy_of_edge h)).1 else 0 with hg
  have hg1 : ∀ (ν : Alc n l (m + 1)) (h : edge n l m μ ν),
      g ν = ((newCell (covBy_of_edge h)).2 : ℤ) - (newCell (covBy_of_edge h)).1 :=
    fun ν h => dif_pos h
  have hadd : ∀ (ν : Alc n l (m + 1)) (h : edge n l m μ ν),
      μ.1.1.IsAddable (newCell (covBy_of_edge h)) := fun ν h =>
    isAddable_of_cells_eq_insert (newCell_notMem _) (cells_eq_insert_newCell _)
  have h1 : (∑ ν : Alc n l (m + 1), if h : edge n l m μ ν then
        F (((newCell (covBy_of_edge h)).2 : ℤ) - (newCell (covBy_of_edge h)).1) else 0) =
      ∑ ν ∈ Finset.univ.filter fun ν => edge n l m μ ν, F (g ν) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : edge n l m μ ν
    · rw [dif_pos h, if_pos h, hg1 ν h]
    · rw [dif_neg h, if_neg h]
  rw [h1]
  refine Finset.sum_nbij g ?_ ?_ ?_ fun _ _ => rfl
  · intro ν hν
    have h : edge n l m μ ν := (Finset.mem_filter.1 hν).2
    rw [Finset.mem_filter, hg1 ν h]
    refine ⟨content_newCell_mem_addContents h, fun hc => ?_⟩
    have h0 : (newCell (covBy_of_edge h)).1 = 0 := by
      have hx := hadd ν h
      by_contra hne
      have h2 := hx.snd_eq
      have h3 := hx.rowLen_lt_of_lt (Nat.pos_of_ne_zero hne)
      omega
    exact (((isAlcove_iff_of_cells_eq_insert hn μ.isAlcove (hadd ν h)
      (cells_eq_insert_newCell _)).1 ν.isAlcove).2 h0)
  · intro ν hν ν' hν' hgg
    have h : edge n l m μ ν := (Finset.mem_filter.1 (Finset.mem_coe.1 hν)).2
    have h' : edge n l m μ ν' := (Finset.mem_filter.1 (Finset.mem_coe.1 hν')).2
    rw [hg1 ν h, hg1 ν' h'] at hgg
    have hx := (hadd ν h).eq_of_content_eq (hadd ν' h') hgg
    refine Alc.ext (YoungDiagram.ext ?_)
    rw [cells_eq_insert_newCell (covBy_of_edge h), cells_eq_insert_newCell (covBy_of_edge h'),
      hx]
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    obtain ⟨x, hx, hxn, rfl⟩ := mem_addContents_iff_isAddable.1 hc1
    obtain ⟨ν', hcov, hcells⟩ := hx.exists_covBy
    have halc : IsAlcove n (l - n) ν' :=
      (isAlcove_iff_of_cells_eq_insert hn μ.isAlcove hx hcells).2 ⟨hxn, fun h0 => hc2 (by
        have := hx.snd_eq
        rw [h0] at this
        rw [this, h0]
        simp)⟩
    have hcard : ν'.card = m + 1 := by
      rw [(covBy_iff.1 hcov).2, show μ.1.1.card = m from μ.1.2.1]
    have he : edge n l m μ (ofIsAlcove halc hcard) := edge_of_covBy (by
      rw [ofIsAlcove_val]
      exact hcov)
    refine ⟨ofIsAlcove halc hcard, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, he⟩), ?_⟩
    rw [hg1 _ he]
    have hnew : x = newCell (covBy_of_edge he) := eq_newCell _ (by
      rw [← mem_cells, ofIsAlcove_val, hcells]
      exact Finset.mem_insert_self _ _) hx.1
    rw [← hnew]

end Alc

end KazhdanWenzl
