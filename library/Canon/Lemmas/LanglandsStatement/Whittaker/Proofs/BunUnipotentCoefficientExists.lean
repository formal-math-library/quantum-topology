import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.FixedTorusGeometry
import Canon.Lemmas.LanglandsStatement.Whittaker.BunUnipotentPointsDescend
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField

/-!
# The twisted cohomology on the de Rham prestack of `Bun_{N,F}`

A torsor of the torus on a curve has sections on two charts, so the points of `Bun_{N,F}` are
essentially small and descend to subalgebras of finite type, and the twisted cohomology exists on
its de Rham prestack.

## Main results

* `LanglandsStatement.bunUnipotent_points_small_contractible`: the groupoids of points are
  essentially small and the paths over indices of reduced algebras are contractible.
* `LanglandsStatement.exists_isTwistedCohomology_bunUnipotent`.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat

namespace LanglandsStatement

/-- The points of `Bun_{N,F}` form essentially small groupoids, and their paths over the indices
of reduced algebras are contractible. -/
theorem bunUnipotent_points_small_contractible {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k (A := H))
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] (F : SchemeTorsor P.torusGroup C) :
    let N := bunUnipotentStack P C F
    (∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R)) ∧
      ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
        N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
          IsContractible (Eventual.conePoints N.pointsProjection
            (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y) := by
  classical
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨_, _, _, _, -, -, -, c, -, -⟩ :=
    BunUnipotent.exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨π⟩ := HopfAlgebra.BorelTorus.nonempty_presentation hA hinj hr c
  exact ⟨BunUnipotentPoint.essentiallySmall_fiber hA hinj hr c π,
    fun S y hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z _ => BunUnipotentPoint.isFiltered_indexedOver hA hinj hr c π z)
      (ReducedPoints.sliceTarget S) hy⟩

/-- **The twisted cohomology exists on the de Rham prestack of `Bun_{N,F}`**, for every functor
to its sheaves, every twist and every shift. -/
theorem exists_isTwistedCohomology_bunUnipotent {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k (A := H))
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] (F : SchemeTorsor P.torusGroup C) {Y : SSet.{u + 1}}
    (Q : Y ⟶ Prestack.QCoh (bunUnipotentStack P C F).deRham)
    (x : (Prestack.QCoh (bunUnipotentStack P C F).deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ c, IsTwistedCohomology Q x n c := by
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hG P C F
  exact exists_isTwistedCohomology_deRham_field _ hN hpath Q x n

end LanglandsStatement

end
