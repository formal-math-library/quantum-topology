import Canon.LanglandsStatement.TorusDivisor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveChartFamily
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.IndProjective
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.TorusReductive

/-!
# The Beilinson–Drinfeld Grassmannian of a torus is ind-projective

A split torus is reductive, so its Beilinson–Drinfeld Grassmannian over a power of a smooth
connected curve is ind-projective.

## Main result

* `LanglandsSatake.isIndProjectiveOnAlgebras_torus`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

namespace LanglandsSatake

/-- **The Beilinson–Drinfeld Grassmannian of a torus is ind-projective** over each power of the
curve. -/
theorem isIndProjectiveOnAlgebras_torus {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [ConnectedSpace X.left] [QuasiCompact X.hom] (I : Type u) [Finite I] :
    IsIndProjectiveOnAlgebras (proj X (torusScheme k M) I) := by
  have : AddMonoid.FG M :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k M) := .of_finiteType.1 inferInstance
  have : UniqueSums M :=
    (Module.Free.chooseBasis ℤ M).repr.toAddEquiv.uniqueSums_iff.2 inferInstance
  have : IsDomain (AddMonoidAlgebra k M) := NoZeroDivisors.to_isDomain _
  obtain ⟨𝔐⟩ := (HopfAlgebra.isReductive_addMonoidAlgebra k M).nonempty_matrixModel
  obtain ⟨𝒲, htwist, h𝒲⟩ := exists_curveChartFamily (X := X) I
  exact isIndProjectiveOnAlgebras_proj h𝒲 𝔐 htwist

end LanglandsSatake

end
