import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Small
import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Stack
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Descended
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbePresentable

/-!
# Crystals on the gerbe over the stack of bundles are presentably symmetric monoidal

The bundles of a connected reductive group on a curve form essentially small groupoids over each
algebra and descend over reduced algebras to subalgebras of finite type, so crystals on the gerbe
of square roots of a line on the stack of bundles form a presentably symmetric monoidal
infinity-category.

## Main results

* `LanglandsStatement.isPresentablySymmetricMonoidal_qcoh_gerbeBun`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands SSet Simplicial InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Crystals on the gerbe of square roots over the stack of bundles form a presentably symmetric
monoidal infinity-category.** -/
theorem isPresentablySymmetricMonoidal_qcoh_gerbeBun (hG : HopfAlgebra.IsReductive k (A := H))
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    [Quasicategory (DGAlgebra k)] :
    (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u} :=
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  isPresentablySymmetricMonoidal_qcoh_squareRootGerbe L
    (fun y _ => BunG.exists_descend_bunStack C hG y)
    (fun _ _ _ _ φ ψ ha hc _ _ => BunPoint.exists_descended_pair φ ψ ha hc)
    (fun _ _ _ _ χ g g' hχ h => BunPoint.eq_of_comp_eq χ g g' hχ h)
    (fun R => essentiallySmall_fiber_bunStack R)

end LanglandsStatement
