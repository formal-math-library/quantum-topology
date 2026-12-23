/-
The lowest exponents of the summands of the 3D index.
-/
import Canon.Lemmas.KnotResurgence.IndexConvergence
import Canon.Lemmas.Links3.Proofs.ThreeDIndex.Degree

/-!
# The lowest exponents of the summands of the 3D index

For any integer data a summand of a lattice sum of tetrahedron indices has a lowest exponent
`ThreeDIndex.Convergence.leadExponent`, given by a formula.  The summands of the 3D index of an
ideal triangulation are those whose data are the rows of its edges, and then half of this exponent,
which counts in powers of `q ^ (1 / 2)`, is the official degree `Published3.summandDegree`.

## Main results

* `Published2.Links.ThreeDIndex.excessProducts_sub_least`: half of the exponent of the tetrahedron
  index in symmetric form is given by the official degree `Published3.tetrahedronDegree`.
* `Published2.Links.ThreeDIndex.leadExponent_eq_order`: the exponent is the order of the summand.
* `Published2.Links.ThreeDIndex.leadExponent_edgeCount`: the exponent for a triangulation is twice
  the official degree.
-/

namespace Published2.Links.ThreeDIndex

open _root_.ThreeDIndex

/-- The quadratic part and the least entry of a triple of integers give twice the degree of the
tetrahedron index in symmetric form, in terms of the official one. -/
theorem excessProducts_sub_least (y : Fin 3 → ℤ) :
    (Convergence.excessProducts y - Convergence.least y : ℚ) / 2 =
      Published3.tetrahedronDegree (y 1 - y 2) (y 0 - y 1) - y 1 / 2 := by
  rw [← Published3.Links.lowestExponent_eq_tetrahedronDegree]
  simp only [Convergence.excessProducts, Convergence.least, lowestExponent]
  push_cast
  rfl

/-- For all integer data the lowest exponent of a summand is its order as a Laurent series. -/
theorem leadExponent_eq_order {ι τ : Type*} [Fintype ι] [Fintype τ] (A : ι → τ → Fin 3 → ℤ)
    (v : ι → ℤ) (c : ℤ) (ω : τ → Fin 3 → ℤ) (k : ι → ℤ) :
    Convergence.leadExponent A v c ω k = (Convergence.summand A v c ω k).order := by
  obtain ⟨h0, h1⟩ := Convergence.summand_lead A v c ω k
  refine le_antisymm ?_ (HahnSeries.order_le_of_coeff_ne_zero h1)
  by_contra! h
  exact HahnSeries.coeff_order_eq_zero.not.2 (HahnSeries.ne_zero_of_coeff_ne_zero h1) (h0 _ h)

/-- For the rows of the edges of a triangulation `T` the summands are those of the 3D index of `T`,
and half of the lowest exponent is the official degree of the summand. -/
theorem leadExponent_edgeCount {M : Type*} [TopologicalSpace M] {T : TuraevViro.GluedTetrahedra M}
    (ϖ : T.NormalMulticurve) {e₀ : T.Edge} (k : {k : T.Edge → ℤ // k e₀ = 0}) :
    (Convergence.leadExponent (fun e t j => (T.edgeCount e t j : ℤ)) (fun _ => 2) 0
      ϖ.turningNumber k : ℚ) / 2 = Published3.summandDegree ϖ k := by
  have h : Convergence.summand (fun e t j => (T.edgeCount e t j : ℤ)) (fun _ => 2) 0
      ϖ.turningNumber k = T.indexSummand ϖ.turningNumber k := by
    simp [Convergence.summand, TuraevViro.GluedTetrahedra.indexSummand, Finset.mul_sum,
      Convergence.argument, Convergence.linearRow, TuraevViro.GluedTetrahedra.weightedRow]
  rw [leadExponent_eq_order, h, Published3.summandDegree]

end Published2.Links.ThreeDIndex
