import Canon.KhovanovRozansky.Rasmussen
import Canon.Lemmas.Soergel.Rasmussen.Bigraded
import Canon.Lemmas.Soergel.Rasmussen.PageTwo
import Canon.Lemmas.Soergel.Rasmussen.BalancedModel

/-!
# The Soergel side of Rasmussen's spectral sequence

The bigraded filtered complex `M.rasBFC N h t₀ u₀ q₀` of a balanced complex of bimodules has the
triply graded homology of `M` as its second page. This file proves it, puts Rasmussen's complex
of a braid word and the bigraded filtered complexes of the Rouquier complex of the word and of
its model in the indices of Rasmussen's statement, and compares the last two.

With `e` the writhe of a braid word on `m` strands, the homological degree `i`, the quantum
degree `j` and the filtration degree `p` of the statement are the total degree `i + e + m`, the
weight `j - m - n (e + m)` and the filtration degree `p + e + m` of the deformed Koszul complex.

## Main definitions

* `KhovanovRozansky.Rasmussen.bfc`: Rasmussen's complex of a braid word as a bigraded filtered
  complex.
* `KhovanovRozansky.Rasmussen.rouquierBFC`, `KhovanovRozansky.Rasmussen.modelBFC`: the bigraded
  filtered complexes of the Rouquier complex of a braid word and of its model.

## Main statements

* `Soergel.BimoduleComplex.nonempty_page_two_rasBFC_equiv_HHH`: the second page of `rasBFC` is
  the triply graded homology.
* `KhovanovRozansky.Rasmussen.nonempty_page_two_equiv_HHH`: the same in the degrees of
  Rasmussen's statement.
* `KhovanovRozansky.Rasmussen.e2Equiv_modelBFC_rouquierBFC`: the model and the Rouquier complex
  of a word are joined by a map that is an isomorphism on the second page.
-/

open Soergel

namespace Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- **The second page is the triply graded homology.** The direct sum over the filtration
degrees of the terms `E_2` of the bigraded filtered complex of a balanced complex of bimodules
over the polynomial ring in `n` variables, at the bidegree `(i, j)`, is the direct sum over the
Hochschild degrees `h` of the triply graded homology groups of internal degree `a h` and
homological degree `b h`, where `a h + 2 h = j + u₀ + 2 N (n - h)` and `b h + n - h = i + t₀`. -/
theorem nonempty_page_two_rasBFC_equiv_HHH (M : BimoduleComplex k n) (N : ℕ) (hM : M.IsBalanced N)
    (t₀ u₀ q₀ i j : ℤ) (a b : ℤ → ℤ)
    (ha : ∀ h, a h + 2 * h = j + u₀ + 2 * (N : ℤ) * ((n : ℤ) - h))
    (hb : ∀ h, b h + ((n : ℤ) - h) = i + t₀) :
    Nonempty ((DirectSum ℤ fun p => (M.rasBFC N hM t₀ u₀ q₀).page 2 i j p) ≃ₗ[k]
      DirectSum ℤ fun h => HHH M (a h) h (b h)) :=
  M.nonempty_directSum_page_two_equiv_HHH N hM (i - 1 + t₀) (i + t₀) (i + 1 + t₀) (j + u₀) q₀
    (by ring) (by ring) a b ha hb

end Soergel.BimoduleComplex

namespace KhovanovRozansky.Rasmussen

/-- The second page of the bigraded filtered complex of a balanced complex of bimodules on `m`
strands, with the shifts of Rasmussen's statement for the writhe `e`, is the direct sum over the
Hochschild degrees `h` of the triply graded homology groups of internal degree
`j - 2 h - m - N (e - m + 2 h)` and homological degree `i + e + h`. -/
theorem nonempty_page_two_equiv_HHH {k : Type} [CommRing k] (N : ℕ) {m : ℕ}
    (M : BimoduleComplex k m) (hM : M.IsBalanced N) (e i j : ℤ) :
    Nonempty ((DirectSum ℤ fun p =>
        (M.rasBFC N hM (e + m) (-(m : ℤ) - N * (e + m)) (e + m)).page 2 i j p) ≃ₗ[k]
      DirectSum ℤ fun h => Soergel.HHH M (j - 2 * h - m - N * (e - m + 2 * h)) h (i + e + h)) :=
  M.nonempty_page_two_rasBFC_equiv_HHH N hM _ _ _ i j _ _ (fun h => by ring) (fun h => by ring)

/-- Rasmussen's complex `C(n, D)` of a braid word as a bigraded filtered complex. -/
noncomputable def bfc (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) : BFC ℚ where
  V := homologyPlus n w
  D := differential n w
  F := filtration n w

/-- The bigraded filtered complex of the Rouquier complex of a braid word, with the shifts of
Rasmussen's statement. -/
noncomputable def rouquierBFC (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) : BFC ℚ :=
  (rouquierEH ℚ m w).rasBFC n (isBalanced_rouquierEH ℚ m w n) (writhe w + m)
    (-(m : ℤ) - n * (writhe w + m)) (writhe w + m)

/-- The bigraded filtered complex of the model of the Rouquier complex of a braid word (one
twisted sum per letter), with the shifts of Rasmussen's statement. -/
noncomputable def modelBFC (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) : BFC ℚ :=
  (rouquierModel ℚ m w).rasBFC n (isBalanced_rouquierModel ℚ m w n) (writhe w + m)
    (-(m : ℤ) - n * (writhe w + m)) (writhe w + m)

/-- The model and the Rouquier complex of a braid word have bigraded filtered complexes joined
by a map that is an isomorphism on the second page. -/
theorem e2Equiv_modelBFC_rouquierBFC (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    BFC.E2Equiv (modelBFC n w) (rouquierBFC n w) :=
  ((rouquierEH_htpyEquiv_rouquierModel w).homotopyEquivalent.e2Equiv_rasBFC n
    (isBalanced_rouquierEH ℚ m w n) (isBalanced_rouquierModel ℚ m w n) _ _ _).symm

/-- The second page of the bigraded filtered complex of the Rouquier complex of a braid word
`w` on `m` strands is the direct sum over the Hochschild degrees `h` of the triply graded
homology groups of the Rouquier complex of internal degree `j - 2 h - m - n (e - m + 2 h)` and
homological degree `i + e + h`, with `e` the writhe of `w`. -/
theorem nonempty_page_two_rouquierBFC_equiv_HHH (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun p => (rouquierBFC n w).page 2 i j p) ≃ₗ[ℚ]
      DirectSum ℤ fun h => Soergel.HHH (rouquierEH ℚ m w)
        (j - 2 * h - m - n * (writhe w - m + 2 * h)) h (i + writhe w + h)) :=
  nonempty_page_two_equiv_HHH n (rouquierEH ℚ m w) (isBalanced_rouquierEH ℚ m w n) (writhe w) i j

end KhovanovRozansky.Rasmussen
