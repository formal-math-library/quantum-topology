import Canon.Lemmas.KhovanovRozansky.Moves.CurlMapsPositive
import Canon.Lemmas.KhovanovRozansky.Moves.CurlZero

/-!
# Move I: a crossing with a curl

The core of the invariance of the complex of Khovanov and Rozansky under the first Reidemeister
move: the complex of one crossing whose upper left and lower left variables are one variable
`t`, seen over the polynomial ring in the two remaining variables `u` (incoming) and `v`
(outgoing), is equivalent to the factorization of the arc from `u` to `v` with the parity
shifted, placed in cohomological degree `0`.

For a negative crossing the map `χ₁` of the complex is a split injection over the polynomial
ring in `u` and `v` (division with remainder by `t - u`), and the complement of its image is the
shifted factorization of the arc (`Curl.complexEquiv_double_chiOneB_curl`).  For a positive
crossing and `n ≥ 1` the map `χ₀` is a split surjection up to homotopy (division with remainder
by `t - v`, and the coefficient of `tⁿ⁻¹`), with the shifted factorization of the arc as the
complement of the image of the section (`Curl.complexEquiv_double_chiZeroB_curl`).  For `n = 0`
the potential is linear and all complexes are equivalent
(`KhovanovRozansky.complexEquiv_wiringComplex_curl_core_zero`).

## Main results

* `KhovanovRozansky.complexEquiv_wiringComplex_curl_core`: the statement for wirings.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Curl

/-- The complex of the arc from the variable `0` to the variable `1` with the parity shifted
once is the shifted factorization of the arc in cohomological degree `0`. -/
theorem complexEquiv_shiftIter_arc (n : ℕ) :
    ComplexEquiv
      (shiftIter 1 (wiringComplex n [PieceCode.arc (0 : Fin 2) 1] id (arcPotential n)))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (shiftedArc n)) := by
  rw [wiringComplex_of (n := n) [PieceCode.arc (0 : Fin 2) 1] id (arcPotential n)
    Function.injective_id (arcPotential_eq n)]
  exact ComplexEquiv.of_iso
    (((shiftFunctor (Fin 2) n (arcPotential n)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (ofEqFunctor (arcPotential_eq n) ⋙ restrictFunctor id Function.injective_id n
          (arcPotential n)) (ComplexShape.up ℤ) 0).app (arcFactorizationB n (1 : Fin 2) 0)) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (shiftFunctor (Fin 2) n (arcPotential n))
        (ComplexShape.up ℤ) 0).app _)

end Curl

/-- **Move I, the core.**  The complex of a crossing whose upper left and lower left variables
are one variable `t`, over the polynomial ring in the two other variables, is equivalent to the
complex of the arc between them with the `ℤ/2`-grading shifted once. -/
theorem complexEquiv_wiringComplex_curl_core (n : ℕ) (s : Bool) {ι : Type} (f : Fin 2 → ι)
    (hf : Function.Injective f) {t : ι} (ht : ∀ x, x ∉ Set.range f ↔ x = t) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing s t (f 1) (f 0) t] f
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)))
      (shiftIter 1 (wiringComplex n [PieceCode.arc (0 : Fin 2) 1] id
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)))) := by
  cases s
  · refine ComplexEquiv.trans ?_ (Curl.complexEquiv_shiftIter_arc n).symm
    rw [wiringComplex_of (n := n) [PieceCode.crossing false t (f 1) (f 0) t] f
      (Curl.arcPotential n) hf (Curl.crossingPotential_eq n f t)]
    exact Curl.complexEquiv_double_chiOneB_curl n hf ht
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact complexEquiv_wiringComplex_curl_core_zero true f hf ht
    · refine ComplexEquiv.trans ?_ (Curl.complexEquiv_shiftIter_arc n).symm
      rw [wiringComplex_of (n := n) [PieceCode.crossing true t (f 1) (f 0) t] f
        (Curl.arcPotential n) hf (Curl.crossingPotential_eq n f t)]
      exact Curl.complexEquiv_double_chiZeroB_curl n hf ht hn

end KhovanovRozansky
