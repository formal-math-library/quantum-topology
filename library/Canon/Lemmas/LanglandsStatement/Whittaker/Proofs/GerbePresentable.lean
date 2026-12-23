import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsFiltered
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbePointsDescend
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.DeRhamPresentable

/-!
# Crystals on the gerbe of square roots are presentably symmetric monoidal

If the points of a prestack over each algebra form an essentially small groupoid and, over reduced
algebras, descend to subalgebras of finite type, the same holds for the gerbe of square roots of a
line on it, so the crystals on the gerbe form a presentably symmetric monoidal infinity-category.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `LanglandsStatement.isFiltered_indexedOver_squareRootGerbe`
* `LanglandsStatement.isPresentablySymmetricMonoidal_qcoh_squareRootGerbe`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)
  (hD : ∀ y : X.obj, IsReduced (X.p.obj y) →
    ∃ (a : X.obj) (φ : a ⟶ y), Algebra.FiniteType k (X.p.obj a) ∧ Function.Injective (X.p.map φ))
  (hH : ∀ y : X.obj, IsReduced (X.p.obj y) → ∀ {a c : X.obj} (φ : a ⟶ y) (ψ : c ⟶ y),
    Algebra.FiniteType k (X.p.obj a) → Algebra.FiniteType k (X.p.obj c) →
    Function.Injective (X.p.map φ) → Function.Injective (X.p.map ψ) →
    ∃ (d : X.obj) (χ : d ⟶ y) (g : a ⟶ d) (h : c ⟶ d),
      Algebra.FiniteType k (X.p.obj d) ∧ Function.Injective (X.p.map χ) ∧ g ≫ χ = φ ∧ h ≫ χ = ψ)
  (hE : ∀ y : X.obj, IsReduced (X.p.obj y) → ∀ {a d : X.obj} (χ : d ⟶ y) (g g' : a ⟶ d),
    Function.Injective (X.p.map χ) → g ≫ χ = g' ≫ χ → g = g')

omit [CharZero k] in
include hD hH hE in
/-- The descended points of a point of the gerbe over a reduced algebra form a filtered
category. -/
theorem isFiltered_indexedOver_squareRootGerbe (P : SquareRootPoint L)
    (hr : IsReduced (X.p.obj P.point)) :
    IsFiltered (ReducedPoints.IndexedOver (squareRootGerbe L).p P) :=
  have : IsReduced ((squareRootGerbe L).p.obj P) := hr
  ReducedPoints.isFiltered_indexedOver (squareRootGerbe L) (y := P)
    (P.exists_descended (hD _ hr))
    (fun φ ψ hA hC hφ hψ => P.exists_descended_pair (hH _ hr) φ ψ hA hC hφ hψ)
    fun χ g g' hχ h => SquareRootPoint.eq_of_comp_eq (hE _ hr) χ g g' hχ h

include hD hH hE in
/-- **Crystals on the gerbe of square roots form a presentably symmetric monoidal
infinity-category.** -/
theorem isPresentablySymmetricMonoidal_qcoh_squareRootGerbe [Quasicategory (DGAlgebra k)]
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (X.p.Fiber R)) :
    (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u} :=
  (squareRootGerbe L).isPresentablySymmetricMonoidal_qcoh_deRham
    (fun R => have := hN R; essentiallySmall_fiber_squareRootGerbe L R)
    (fun S _y hy => ReducedPoints.isContractible_conePoints_pointsProjection _
      (fun z hz => isFiltered_indexedOver_squareRootGerbe L hD hH hE z hz)
      (ReducedPoints.sliceTarget S) hy) _

end LanglandsStatement
