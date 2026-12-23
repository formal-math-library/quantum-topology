import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomologyProjection
import Canon.Lemmas.KhovanovRozansky.Rasmussen.QuotientModel
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RouquierModelCube
import Canon.Lemmas.Soergel.Rasmussen.TotalIterated
import Canon.Lemmas.Homology.IteratedTransport

/-!
# The homology of the cube of resolutions and the model of the Rouquier complex

The homology `H(H(C, d₊ + d₋), d_v*)` of Rasmussen's cube of resolutions of a braid word, over
the polynomial ring on the marks, is the homology of the complex formed by the cohomologies of
the Koszul factorizations of the terms of the model of the Rouquier complex of the word. The
isomorphism is composed of three steps: the projection onto the cube of quotients, whose kernel
is acyclic for `d₊ + d₋`; the isomorphism `chainEquiv` of the cube of quotients with the Koszul
chains of the model; and the description of the total homology of a complex of bimodules as an
iterated homology on its chains.

## Main results

* `KhovanovRozansky.Rasmussen.map_chainEquiv_krQuotPiece`: the pieces of the cube of quotients
  for the grading of the Koszul factorizations are the pieces of the Koszul chains.
* `KhovanovRozansky.Rasmussen.nonempty_krHomology_linearEquiv_totalHomology`: the homology of
  the cube in cube degree `i` and degree `j` is the total homology of the model in homological
  degree `i + writhe w` and degree `j - n * writhe w`.
-/

namespace KhovanovRozansky
namespace Rasmussen

open MvPolynomial MatrixFactorization

section Dictionary

variable {n : ℕ} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
  {θ : (Soergel.rouquierModel ℚ m w).carrier ≃ₗ[ℚ]
    (∀ ε : Fin w.length → Bool, MvPolynomial (Mark w) ℚ ⧸ innerIdeal n w ε)}
  (hdeg : ∀ a b u, u ∈ (Soergel.rouquierModel ℚ m w).piece a b ↔ ∀ ε,
    (cubeDegree w ε + writhe w ≠ b → θ u ε = 0) ∧
    ∃ q, HasDegree q (a + writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ)) ∧
      θ u ε = Ideal.Quotient.mk (innerIdeal n w ε) q)

include hdeg

/-- The pieces of the cube of quotients for the grading of the Koszul factorizations are the
pieces of the Koszul chains of the model for the grading in which `dKR n` has degree `n + 1`:
the cube degree `i` and the degree `j` of the cube are the homological degree `i + writhe w`
and the degree `j - n * writhe w` of the chains. -/
theorem mem_krQuotPiece_iff_chainEquiv_mem (i j : ℤ) (y : QuotientCubeSpace n w) :
    y ∈ krQuotPiece n w i j ↔
      chainEquiv θ y ∈ (Soergel.rouquierModel ℚ m w).totalPiece n (j - n * writhe w)
        (i + writhe w) := by
  rw [mem_krQuotPiece_iff, Soergel.BimoduleComplex.mem_totalPiece]
  constructor
  · intro h J
    refine (chainEquiv_mem_piece_iff hdeg y J _ _).2 fun ε => ?_
    by_cases hi : cubeDegree w ε = i
    · obtain ⟨q, hq, hqy⟩ := (h ε J).1 hi
      refine ⟨fun hne => absurd (by rw [hi]) hne, q, ?_, hqy.symm⟩
      rw [qShift_outer] at hq
      exact hq.congr (by ring)
    · refine ⟨fun _ => (h ε J).2 hi, 0, HasDegree.zero _, ?_⟩
      rw [(h ε J).2 hi, map_zero]
  · intro h ε J
    have hJ := (chainEquiv_mem_piece_iff hdeg y J _ _).1 (h J) ε
    constructor
    · intro hi
      obtain ⟨q, hq, hqy⟩ := hJ.2
      refine ⟨q, ?_, hqy.symm⟩
      rw [qShift_outer]
      exact hq.congr (by ring)
    · intro hi
      exact hJ.1 fun hb => hi (by linarith)

/-- The isomorphism of the cube of quotients with the Koszul chains of the model carries the
pieces for the grading of the Koszul factorizations onto the pieces of the chains. -/
theorem map_chainEquiv_krQuotPiece (i j : ℤ) :
    (krQuotPiece n w i j).map (chainEquiv θ).toLinearMap =
      (Soergel.rouquierModel ℚ m w).totalPiece n (j - n * writhe w) (i + writhe w) := by
  ext f
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_krQuotPiece_iff_chainEquiv_mem hdeg i j y).1 hy
  · intro hf
    refine ⟨(chainEquiv θ).symm f, (mem_krQuotPiece_iff_chainEquiv_mem hdeg i j _).2 ?_, ?_⟩
    · rwa [LinearEquiv.apply_symm_apply]
    · exact (chainEquiv θ).apply_symm_apply f

end Dictionary

section Bridge

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- **The homology `H(H(C, d₊ + d₋), d_v*)` of Rasmussen's cube of resolutions of a braid word
is the homology of the complex of the cohomologies of the Koszul factorizations of the terms of
the model of the Rouquier complex of the word**: in cube degree `i` and degree `j`, the
homology of the cube is isomorphic to the total homology of the model in homological degree
`i + writhe w` and degree `j - n * writhe w`. -/
theorem nonempty_krHomology_linearEquiv_totalHomology (i j : ℤ) :
    Nonempty (krHomology n w i j ≃ₗ[ℚ]
      (Soergel.rouquierModel ℚ m w).totalHomology n (j - n * writhe w) (i + writhe w)) := by
  obtain ⟨θ, hl, hr, hd, hdeg⟩ := exists_linearEquiv_rouquierModel n w
  obtain ⟨e₁⟩ := nonempty_krHomology_linearEquiv_quot n w i j
  have hP₀ : (krQuotPiece n w (i - 1) j).map (chainEquiv θ).toLinearMap =
      (Soergel.rouquierModel ℚ m w).totalPiece n (j - n * writhe w) (i + writhe w - 1) := by
    rw [map_chainEquiv_krQuotPiece hdeg, sub_add_eq_add_sub]
  obtain ⟨e₂⟩ := nonempty_iterHomology_linearEquiv_of_linearEquiv (dKoszulQuot n w)
    (dVertQuot n w) ((Soergel.rouquierModel ℚ m w).dKR n) (Soergel.rouquierModel ℚ m w).vertSigned
    (krQuotPiece n w (i - 1) j) (krQuotPiece n w i j) _ _ (chainEquiv θ)
    (fun y => by
      change chainEquiv θ (dPlusQ n w y + dMinusQ n w y) = _
      rw [map_add, chainEquiv_dPlusQ hl hr, chainEquiv_dMinusQ hl hr]
      rfl)
    (fun y _ => chainEquiv_dVertQ hd y) hP₀ (map_chainEquiv_krQuotPiece hdeg i j)
  obtain ⟨e₃⟩ := (Soergel.rouquierModel ℚ m w).nonempty_iterHomology_linearEquiv_totalHomology n
    (j - n * writhe w) (i + writhe w)
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Bridge

end Rasmussen
end KhovanovRozansky
