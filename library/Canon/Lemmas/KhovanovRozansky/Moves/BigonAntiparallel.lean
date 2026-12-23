import Canon.Lemmas.KhovanovRozansky.Moves.BigonEnd
import Canon.Lemmas.KhovanovRozansky.Moves.BigonNormalForm
import Canon.Lemmas.KhovanovRozansky.Moves.BigonNormalRestrict
import Canon.Lemmas.KhovanovRozansky.Moves.BigonSign
import Canon.Lemmas.KhovanovRozansky.Moves.BigonStrand
import Canon.Lemmas.KhovanovRozansky.Moves.StrandZero
import Canon.Lemmas.KhovanovRozansky.Moves.WiringStages

/-!
# Move II for two strands with opposite directions

The complex of the wiring of two strands with opposite directions that cross twice is
equivalent, over its four ends, to the complex of two arcs
(`KhovanovRozansky.wiringBigonAntiparallel`).

For `n = k + 1` and the lower crossing negative the proof has four steps:

* the normal form `KhovanovRozansky.complexEquiv_wiringComplex_bigon_normal` of the wiring: a
  tensor product of two complexes of Koszul factorizations of rank one and of one Koszul
  factorization, over the four ends and one inner variable;
* the exclusion of the inner variable,
  `KhovanovRozansky.complexEquiv_bigonNormalPiece_restrict`: what is left is the tensor product
  of the shifted survivor of the finite model and of the Koszul factorization `{p, e}`, in
  cohomological degree `0`;
* the end, `KhovanovRozansky.nonempty_bigonEnd_iso`: this tensor product is isomorphic to the
  tensor product of the factorizations of the two arcs;
* the wiring of two arcs over all of its variables,
  `KhovanovRozansky.complexEquiv_wiringComplex_arc_arc`.

The other sign follows by exchanging the two strands
(`KhovanovRozansky.wiringBigonAntiparallel_of_false`), and for `n = 0` every complex of the right
potential is contractible (`KhovanovRozansky.wiringBigonAntiparallel_zero`).

## Main results

* `KhovanovRozansky.wiringBigonAntiparallel`: move II on wirings for `sl(n)`, two strands with
  opposite directions.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

/-- The tensor product of two graded factorizations placed in cohomological degree `0`, with its
potential rewritten, is their tensor product with its potential rewritten, placed in
cohomological degree `0`. -/
theorem complexEquiv_ofEq_tensorComplex_single {ι : Type} {n : ℕ} {w₁ w₂ w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w₁) (N : GradedFactorization ι n w₂) (h : w₁ + w₂ = w) :
    ComplexEquiv
      (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (tensorComplex (singleComplex M) (singleComplex N)))
      (singleComplex ((M.tensor N).ofEq h)) :=
  ComplexEquiv.of_iso
    (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (tensorComplexSingleSingleIso M N)
      ≪≫ (HomologicalComplex.singleMapHomologicalComplex (ofEqFunctor h)
        (ComplexShape.up ℤ) 0).app _)

/-- **The end of move II for two strands with opposite directions.**  The tensor product of the
shifted survivor of the finite model and of the Koszul factorization `{p, e}` is isomorphic to
the tensor product of the factorizations of the arcs from `0` to `2` and from `1` to `3`. -/
theorem nonempty_survivor_tensor_bigonEndK_iso (k : ℕ) :
    Nonempty (((Bigon.data k).survivor.shift.tensor (bigonEndK (k + 1))).ofEq (bigonData_w_add k)
      ≅ ((arcFactorizationB (k + 1) (2 : Fin 4) 0).tensor
          (arcFactorizationB (k + 1) 3 1)).ofEq (strandPotential_two (k + 1)).symm) :=
  nonempty_bigonEnd_iso (a := (0 : Fin 4)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (Bigon.data k).l_ne _ _ _ _ _
    (bigonData_w_add k) (strandPotential_two (k + 1)).symm

/-- Move II for two strands with opposite directions, for `n = k + 1` and the lower crossing
negative. -/
theorem complexEquiv_wiringComplex_bigon_false (k : ℕ) :
    ComplexEquiv
      (wiringComplex (k + 1)
        [PieceCode.crossing false (4 : Fin 6) 3 0 5, .crossing true 5 2 1 4]
        (Fin.castLE (by norm_num) : Fin 4 → Fin 6) (strandPotential (k + 1) 2))
      (wiringComplex (k + 1) [PieceCode.arc (0 : Fin 4) 2, .arc 1 3] id
        (strandPotential (k + 1) 2)) := by
  obtain ⟨e⟩ := nonempty_survivor_tensor_bigonEndK_iso k
  exact (complexEquiv_wiringComplex_bigon_normal (k + 1)).trans
    ((complexEquiv_bigonNormalPiece_restrict k).trans
      ((complexEquiv_ofEq_tensorComplex_single _ _ (bigonData_w_add k)).trans
        ((ComplexEquiv.of_iso
            ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e)).trans
          (complexEquiv_wiringComplex_arc_arc (0 : Fin 4) 2 1 3
            (strandPotential_two (k + 1)).symm).symm)))

/-- **Move II for two strands with opposite directions**, on wirings for `sl(n)`: the complex
of the wiring of two strands with opposite directions that cross twice, with either sign of the
lower crossing, is equivalent over its four ends to the complex of the two arcs. -/
theorem wiringBigonAntiparallel (n : ℕ) : WiringBigonAntiparallel n := by
  rcases n with _ | k
  · exact wiringBigonAntiparallel_zero
  · exact wiringBigonAntiparallel_of_false (complexEquiv_wiringComplex_bigon_false k)

end KhovanovRozansky
