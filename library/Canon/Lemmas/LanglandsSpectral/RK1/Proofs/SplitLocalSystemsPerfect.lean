import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PerfectEquivalences

/-!
# Local systems that split off the classifying stack are perfect

Local systems equivalent over animated algebras to `(J × O) × Z`, for perfect Artin stacks `J` and
`O` and the classifying stack `Z`, form a perfect Artin stack, as products and equivalences keep
perfect Artin stacks.

## Main results

* `LanglandsSpectral.RK1.isPerfectArtinStack_localSystems_of_split`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral.RK1

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {Z J O : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Split local systems form a perfect Artin stack.** -/
theorem isPerfectArtinStack_localSystems_of_split (hη : IsClassifyingStack k H η)
    (hJ : Prestack.IsPerfectArtinStack J) (hO : Prestack.IsPerfectArtinStack O)
    {Ψ : baseProd (baseProd J.obj O.obj) Z.obj ⟶ (localSystems X Z).obj}
    (hΨ : IsEquivalenceOver (baseProd (baseProd J.obj O.obj) Z.obj).hom
      (localSystems X Z).obj.hom Ψ.left) :
    Prestack.IsPerfectArtinStack (localSystems X Z) := by
  have := animatedAlgebras.quasicategory k
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have h := isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_prod_of_perfect hJ hO)
    (isPerfectArtinStack_of_isClassifyingStack hη)
  have : Quasicategory (baseProd (baseProd J.obj O.obj) Z.obj).left :=
    quasicategory_of_leftFibrations (Prestack.prod (Prestack.prod J O) Z).property
  have : Quasicategory (localSystems X Z).obj.left :=
    quasicategory_of_leftFibrations (localSystems X Z).property
  exact isPerfectArtinStack_of_equivalence
    (ObjectProperty.homMk Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z)
    hΨ.isEquivalence h

end LanglandsSpectral.RK1

end
