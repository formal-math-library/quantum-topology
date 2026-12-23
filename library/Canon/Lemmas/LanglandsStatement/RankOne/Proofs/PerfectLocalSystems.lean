import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PerfectArtinInvariance
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Split stacks of local systems are perfect

If the local systems with values in a classifying stack `Z` of an affine algebraic group split as
`(J × O) × Z` with `J` and `O` perfect Artin stacks, as they do for the multiplicative group, then
they form a perfect Artin stack, in particular one with affine diagonal.

## Main results

* `LanglandsStatement.isPerfectArtinStack_localSystems_of_product`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Local systems that are the product of two perfect Artin stacks and the classifying stack
form a perfect Artin stack.** -/
theorem isPerfectArtinStack_localSystems_of_product (hη : IsClassifyingStack k H η)
    {J O : Prestack k} (hJ : Prestack.IsPerfectArtinStack J) (hO : Prestack.IsPerfectArtinStack O)
    {Ψ : baseProd (baseProd J.obj O.obj) Z.obj ⟶ (localSystems X Z).obj}
    (hΨ : IsEquivalenceOver (baseProd (baseProd J.obj O.obj) Z.obj).hom
      (localSystems X Z).obj.hom Ψ.left) :
    Prestack.IsPerfectArtinStack (localSystems X Z) := by
  have := animatedAlgebras.quasicategory k
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have h := Prestack.isPerfectArtinStack_prod (Prestack.isPerfectArtinStack_prod hJ hO)
    (isPerfectArtinStack_of_isClassifyingStack hη)
  let Ψ' : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z := ObjectProperty.homMk Ψ
  have : Quasicategory (baseProd (baseProd J.obj O.obj) Z.obj).left :=
    quasicategory_of_leftFibrations (Prestack.prod (Prestack.prod J O) Z).property
  have : Quasicategory (localSystems X Z).obj.left :=
    quasicategory_of_leftFibrations (localSystems X Z).property
  exact h.map_of_isEquivalence Ψ' hΨ.isEquivalence

end LanglandsStatement

end
