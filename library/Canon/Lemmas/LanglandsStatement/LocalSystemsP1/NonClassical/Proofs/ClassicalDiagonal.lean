import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassicalTrivialisingCone
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.DerivedGeometry.Sieves.RelativeStacks
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.ClassicalPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginFibre

/-!
# The self-intersection of the origin on points over ordinary algebras

Let `z : BG ⟶ Q` be the origin of the adjoint quotient.  On points over ordinary algebras the
first projection of the self-intersection of `z` followed by the diagonal is the identity: such a
point of `BG` is locally trivial along discrete algebras, and over the trivial torsor the
self-intersection is that of the origin of an affine space, which is contractible there.

## Main results

* `LanglandsStatement.LocalSystemsP1.NonClassicalClause.areNaturallyEquivalentOver_classicalPoints`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **First projection followed by diagonal is the identity on points over ordinary algebras**,
given that the loops at the trivial torsor are `G`. -/
theorem areNaturallyEquivalentOver_classicalPoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG Q : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ BG}
    {η' : (adjointQuotient k H).animatedPoints ⟶ Q} {z : BG ⟶ Q}
    (hη : IsUniversalMapTo IsDerivedStack η) (hη' : IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
      ((torsorArrows η).app _ (universalPair R))) :
    AreNaturallyEquivalentOver (pathFibreProduct z z).hom
      (classicalPointsInclusion (pathFibreProduct z z) ≫ pathFibreProduct.fst z z ≫
        pathFibreProduct.lift (𝟙 BG) (𝟙 BG) rfl).left
      (classicalPointsInclusion (pathFibreProduct z z)).left := by
  have := animatedAlgebras.quasicategory k
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have := hη.1.innerFibration
  have : Quasicategory BG.left := quasicategory_of_innerFibration BG.hom
  have hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V) := fun V hV =>
    isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV (leftFibrations_sliceEnd _)
  obtain ⟨W, φ, e, η'', -, z₁, hz₁, ηc, u, hφ, he, hη'', hze, -, -, hu, -, horigin⟩ :=
    ProjectiveLine.exists_adjointQuotient_originFibre η η' z hη hη' hz hk hM hloop
      (Prestack.isDerivedStack_spec hT _)
  obtain ⟨-, -, -, hZ⟩ := ProjectiveLine.exists_originFibre η z φ e z₁ hz₁ ηc u hη.1 hη'.1 hη''.1
    hφ he hze hu horigin hk
  refine areNaturallyEquivalentOver_classicalPoints_diagonal_of_rigidified z hη.1 hη'.1
    (rlp_slice_torsorVertex H η hη.1 hk) _ hZ fun y R hy => ?_
  obtain ⟨c, b₀, t, ht, hty, hs⟩ := exists_discrete_descentCone_torsor hT H hη y hy
  have hres : ∀ {V : Over (animatedAlgebras k : SSet.{u + 1})}, IsDerivedStack V →
      Restricts c.inclusion V := fun hV =>
    (isLocalAlong_iff_restricts c.inclusion hV.1).1 ((isDerivedStack_iff hV.1).1 hV c)
  exact ⟨c.diagram, c.cone, c.inclusion, inferInstance, b₀, t,
    hres (isDerivedStack_pathFibreProduct z z hη.2.1 hη.2.1 hη'.2.1), hres hη.2.1, ht, hty, hs⟩

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
