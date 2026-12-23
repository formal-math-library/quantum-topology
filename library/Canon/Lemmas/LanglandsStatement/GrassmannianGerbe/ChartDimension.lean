import Canon.Lemmas.LanglandsStatement.GrassmannianValue.EtaleCover
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CoverDimension

/-!
# Charts of the Grassmannian of the trivial group

For the trivial group the Grassmannian of `n + 1` points of a curve is a gerbe on the power of the
curve.  So its smooth quasi-finite charts have dimension at most `n + 1`.

## Main results

* `LanglandsTheory.Grassmannian.dimension_le_of_chart`: the dimension of charts.
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry LanglandsStatement

namespace LanglandsTheory.Grassmannian

/-- **For the trivial group the charts of the Grassmannian of `n + 1` points have dimension at most
`n + 1`.** -/
theorem dimension_le_of_chart {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {n d : ℕ}
    {y : (Prestack.dgPoints (grassmannianGerbe k k X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (grassmannianGerbe k k X n) d y) : d ≤ n + 1 := by
  obtain ⟨a, f, hf, ha⟩ := TrivialGroupChain.exists_etaleCover_grassmannianGerbe (X := X) (n := n)
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k)))
  exact dimension_le_of_isEtaleCover hf ha hy

end LanglandsTheory.Grassmannian
