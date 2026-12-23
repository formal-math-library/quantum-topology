/-
The homology of Rasmussen's complex of a braid word is the `sl(n)` homology of the closure
diagram, and the pages of its spectral sequence depend only on the link.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.SecondPage
import Canon.Lemmas.KhovanovRozansky.Rasmussen.TotalHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomologyModel
import Canon.Lemmas.KhovanovRozansky.Rasmussen.LinkHomologyCube
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Markov
import Canon.Lemmas.Soergel.Rasmussen.ModelConcentrated

/-!
# The limit and the invariance of Rasmussen's spectral sequence

The homology of Rasmussen's complex `(H⁺, d₋* + d_v*)` of a braid word is computed on the
model of the Rouquier complex of the word: the Koszul homology of the terms of the model is
concentrated in the top degree, so that the homology of the complex is the homology of the map
induced by `d_v` on the homology of `d₊ + d₋`; on the cube of resolutions over the polynomial
ring on the marks this is the `sl(n)` homology of the closure diagram.

The pages of the spectral sequence from the second on are those of the filtered complex of the
Rouquier complex of the word, which depend only on the link that the braid closes to.

## Main results

* `KhovanovRozansky.Rasmussen.nonempty_homology_equiv_linkHomology`: the homology of Rasmussen's
  complex of a braid word is the `sl(n)` homology of the closure diagram.
* `KhovanovRozansky.Rasmussen.nonempty_page_equiv_of_isotopicB`: the pages from the second on of
  two braid words with isotopic closures are isomorphic.
-/

open scoped Manifold

open Soergel

namespace KhovanovRozansky

namespace Rasmussen

/-- The homology of Rasmussen's complex of a braid word, in homological degree `i` and quantum
degree `j`, is the `sl(n)` homology of the closure diagram of the word, oriented along the
braid, in the same degrees. -/
theorem nonempty_homology_equiv_linkHomology (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (i j : ℤ) :
    Nonempty (homology n w i j ≃ₗ[ℚ]
      linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j) := by
  obtain ⟨e⟩ := nonempty_iso_bfc_modelBFC n w
  obtain ⟨e1⟩ := e.nonempty_homology_equiv i j
  obtain ⟨e2⟩ := nonempty_homology_modelBFC_equiv_totalHomology_of_isConcentrated n w
    (isConcentrated_rouquierModel n w) i j
  obtain ⟨e3⟩ := nonempty_krHomology_linearEquiv_totalHomology n w i j
  obtain ⟨e4⟩ := nonempty_linkHomology_linearEquiv_krHomology n w i j
  exact ⟨((e1.trans e2).trans e3.symm).trans e4.symm⟩

/-- The pages of Rasmussen's spectral sequence from the second on depend only on the oriented
link that the braid closes to: for two braid words whose braids have isotopic closures, the
pages `k ≥ 2` in homological degree `i` and quantum degree `j`, all filtration degrees
together, are isomorphic. -/
theorem nonempty_page_equiv_of_isotopicB (n m m' c : ℕ)
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c)
    (hL : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L')
    (h : L.IsotopicB L') (k : ℤ) (hk : 2 ≤ k) (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun p =>
        FilteredComplex.page (differential n w) (differential n w)
          (filtration n w (i - 1) j) (filtration n w i j) (filtration n w (i + 1) j) k p) ≃ₗ[ℚ]
      DirectSum ℤ fun p =>
        FilteredComplex.page (differential n w') (differential n w')
          (filtration n w' (i - 1) j) (filtration n w' i j) (filtration n w' (i + 1) j) k p) := by
  obtain ⟨e1⟩ := pagesEquivFrom_bfc_rouquierBFC n w k hk i j
  obtain ⟨e2⟩ := (e2Equiv_rouquierBFC_of_isotopic n m m' c w w' L L' hL hL' h).pagesEquivFrom
    k hk i j
  obtain ⟨e3⟩ := pagesEquivFrom_bfc_rouquierBFC n w' k hk i j
  exact ⟨(e1.trans e2).trans e3.symm⟩

end Rasmussen

end KhovanovRozansky
