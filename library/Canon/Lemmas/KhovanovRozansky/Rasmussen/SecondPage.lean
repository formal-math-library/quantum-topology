/-
The second page of Rasmussen's spectral sequence of a braid word is the triply graded homology
of the Rouquier complex of the word.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Dictionary

/-!
# The second page of Rasmussen's spectral sequence

Rasmussen's complex `(H⁺, d₋* + d_v*)` of a braid word, with its filtration, is isomorphic to
the filtered complex of the model of the Rouquier complex of the word (the dictionary), and the
model is homotopy equivalent to the Rouquier complex.  So the pages of the two spectral
sequences agree from the second on, and the second page is the triply graded homology of the
Rouquier complex, the Hochschild degree summed out.

## Main results

* `KhovanovRozansky.Rasmussen.pagesEquivFrom_bfc_rouquierBFC`: the pages of Rasmussen's complex
  of a braid word and of the filtered complex of its Rouquier complex are isomorphic from the
  second on.
* `KhovanovRozansky.Rasmussen.nonempty_page_two_bfc_equiv_HHH`: the second page of Rasmussen's
  complex is the triply graded homology of the Rouquier complex.
-/

open Soergel

namespace KhovanovRozansky

namespace Rasmussen

/-- The pages of Rasmussen's complex of a braid word are those of the filtered complex of the
Rouquier complex of the word, from the second on. -/
theorem pagesEquivFrom_bfc_rouquierBFC (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    BFC.PagesEquivFrom (bfc n w) (rouquierBFC n w) 2 := by
  obtain ⟨e⟩ := nonempty_iso_bfc_modelBFC n w
  intro r hr i j
  obtain ⟨e1⟩ := e.pagesEquivFrom 2 r hr i j
  obtain ⟨e2⟩ := (e2Equiv_modelBFC_rouquierBFC n w).pagesEquivFrom r hr i j
  exact ⟨e1.trans e2⟩

/-- The second page of Rasmussen's spectral sequence of a braid word `w` on `m` strands, in
homological degree `i` and quantum degree `j`, all filtration degrees together, is the direct
sum over the Hochschild degrees `h` of the triply graded homology groups of the Rouquier complex
of `w` of internal degree `j - 2 h - m - n (e - m + 2 h)` and homological degree `i + e + h`,
with `e` the number of generators among the letters of `w` minus the number of inverses. -/
theorem nonempty_page_two_bfc_equiv_HHH (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun p =>
        FilteredComplex.page (differential n w) (differential n w)
          (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) 2 p) ≃ₗ[ℚ]
      DirectSum ℤ fun h => HHH (rouquierEH ℚ m w)
        (j - 2 * h - m -
          n * ((w.countP fun a => a.2 : ℤ) - (w.countP fun a => !a.2 : ℤ) - m + 2 * h))
        h
        (i + ((w.countP fun a => a.2 : ℤ) - (w.countP fun a => !a.2 : ℤ)) + h)) := by
  obtain ⟨e1⟩ := pagesEquivFrom_bfc_rouquierBFC n w 2 le_rfl i j
  obtain ⟨e2⟩ := nonempty_page_two_rouquierBFC_equiv_HHH n w i j
  exact ⟨e1.trans e2⟩

end Rasmussen

end KhovanovRozansky
