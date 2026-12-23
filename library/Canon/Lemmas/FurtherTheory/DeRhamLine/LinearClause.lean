import Canon.InfinityCat.LinearSymMonFunctor
import Canon.DerivedGeometry.DG.LineConnection
import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FurtherTheory.DeRhamLine.LocalisationCoCartesian
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas

/-!
# The localisation of connections is linear over constant connections

A localisation of tuples of connections onto the D-modules on a prestack, compatible with the
constant connections, is a symmetric monoidal functor linear over complexes over the ground ring.

## Main result

* `FurtherTheory.DeRhamLine.isLinearSymMonFunctor_of_isLocalization`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace FurtherTheory.DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

/-- A localisation of tuples of connections compatible with constant connections is a symmetric
monoidal functor linear over complexes over the ground ring. -/
theorem isLinearSymMonFunctor_of_isLocalization {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
    {X Y : Prestack k} (π : X ⟶ Y)
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ DModTensor Y}
    {Λ : nerve (ConnectionTuples δ) ⟶ DModTensor X}
    (hΛ : Λ ≫ qcohProj (deRham X) = ConnectionTuples.toNFin δ)
    (hL : InfinityCat.IsLocalization Λ (ConnectionTuples.quasiIsos δ))
    (h : AreNaturallyEquivalentOver (qcohProj (deRham X)) (V ≫ dmodPullback π)
      (nerveMap (constantConnections δ) ≫ Λ)) :
    IsLinearSymMonFunctor (ConnectionTuples.toNFin δ) (qcohProj (deRham X))
      (nerveMap (constantConnections δ)) (V ≫ dmodPullback π) Λ := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hp : IsCoCartesianFibration (qcohProj (deRham X)) :=
    (isCoCartesianFibration_moduleFamilyProj (k := k)).isCoCartesianFibration_familiesProj
  exact ⟨isSymMonFunctor_of_isLocalization hp hΛ hL,
    CatTransfer.areNaturallyEquivalentOver_symm hp h⟩

end FurtherTheory.DeRhamLine

end
