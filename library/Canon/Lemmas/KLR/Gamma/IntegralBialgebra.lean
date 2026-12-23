/-
The integral form of Lusztig's algebra `f` of a graph is a twisted bialgebra.
-/
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.QuantumGroup.LusztigIntegral.Bialgebra

/-!
# The integral form `A_f` of a graph as a twisted bialgebra

For a graph `G` on `I`, the weight spaces make Lusztig's integral form `A_f` a graded algebra
over `ℤ[q, q⁻¹]`, and with a comultiplication inducing Lusztig's map `r` a twisted bialgebra,
for the unit `q` and the bilinear form of the graph on `ℕ[I]`.

## Main results

* `KLRAlgebra.pairing_graphCartanDatum`: the pairing of the Cartan datum of a graph is the form
  of the graph.
* `KLRAlgebra.exists_gradedAlgebra_isTwistedBialgebra_integralForm`: the twisted bialgebra
  structure of `A_f`.
-/

universe u

open scoped TensorProduct

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} (G : SimpleGraph I)

/-- The pairing of the Cartan datum of a graph is the bilinear form of the graph. -/
theorem pairing_graphCartanDatum (i j : I) :
    (graphCartanDatum G).pairing i j = graphForm G i j := by
  simp [CartanDatum.pairing, graphCartanDatum]

/-- The pairing of `ℕ[I]` for the Cartan datum of a graph is the bilinear extension of the form
of the graph. -/
theorem weightPairing_graphCartanDatum :
    LusztigAlgebraB.weightPairing (graphCartanDatum G) =
      Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
        (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)) := by
  unfold LusztigAlgebraB.weightPairing
  simp only [pairing_graphCartanDatum]

/-- The weight spaces make the integral form `A_f` of Lusztig's algebra of a graph a graded
algebra over `ℤ[q, q⁻¹]`, and with a comultiplication inducing Lusztig's map `r` a twisted
bialgebra, for the unit `q` of `ℤ[q, q⁻¹]` and the form of the graph on `ℕ[I]`. -/
theorem exists_gradedAlgebra_isTwistedBialgebra_integralForm [DecidableEq I]
    {qS : (laurentSubalgebra ℤ ℚ)ˣ}
    (hq : ((qS : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = RatFunc.X)
    {Δ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →ₗ[laurentSubalgebra ℤ ℚ]
      LusztigAlgebraB.integralForm (graphCartanDatum G) ⊗[laurentSubalgebra ℤ ℚ]
        LusztigAlgebraB.integralForm (graphCartanDatum G)}
    (hΔ' : IsComulInt G Δ') :
    ∃ _ : GradedAlgebra fun ν : I →₀ ℕ => Submodule.comap
        (LusztigAlgebraB.integralForm (graphCartanDatum G)).val.toLinearMap
        ((LusztigAlgebraB.weightSpace (graphCartanDatum G) ν).restrictScalars
          (laurentSubalgebra ℤ ℚ)),
      IsTwistedBialgebra qS
        (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
          (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (graphForm G i j)))
        (fun ν : I →₀ ℕ => Submodule.comap
          (LusztigAlgebraB.integralForm (graphCartanDatum G)).val.toLinearMap
          ((LusztigAlgebraB.weightSpace (graphCartanDatum G) ν).restrictScalars
            (laurentSubalgebra ℤ ℚ))) Δ' := by
  rw [← weightPairing_graphCartanDatum]
  exact LusztigAlgebraB.exists_gradedAlgebra_isTwistedBialgebra_integralForm (graphCartanDatum G)
    hq hΔ'

end KLRAlgebra
