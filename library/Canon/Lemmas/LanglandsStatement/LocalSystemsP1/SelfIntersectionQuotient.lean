import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.FiniteType
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.SelfIntersection
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.ReductiveLoops
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# The self-intersection of the origin of the adjoint quotient

Let `G` be an affine algebraic group over a field of characteristic zero with Lie algebra `𝔤`.  The
self-intersection `pt/G ×_{𝔤/G} pt/G` of the origin of the adjoint quotient is the quotient by `G`
of the derived self-intersection `pt ×_𝔤 pt` of the origin of the Lie algebra.

## Main result

* `LanglandsStatement.exists_isQuotientStack_selfIntersection`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **`pt/G ×_{𝔤/G} pt/G` is the quotient by `G` of `pt ×_𝔤 pt`.**  Let `L` be the Lie algebra of
`G = Spec H` as a derived stack, `Q` its quotient by the adjoint action and `z : pt/G ⟶ Q` a map
that extends the origin.  The origin `o : pt ⟶ L` and the trivial torsor `π : pt ⟶ pt/G` have the
same image under a projection `a : L ⟶ Q`, and the map `pt ×_L pt ⟶ pt/G ×_Q pt/G` that they induce
is the projection to the quotient stack. -/
theorem exists_isQuotientStack_selfIntersection {BG Q L : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {ηL : (ClassicalPrestack.ofFunctor (lieAlgebraFunctor k H)).animatedPoints ⟶ L.obj}
    (hL : IsUniversalMapTo IsDerivedStack ηL)
    {ηQ : (adjointQuotient k H).animatedPoints ⟶ Q.obj} (hQ : IsUniversalMapTo IsDerivedStack ηQ)
    {z : BG ⟶ Q} (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z.hom).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ ηQ).left) :
    ∃ (o : Prestack.point k ⟶ L) (π : Prestack.point k ⟶ BG) (a : L ⟶ Q) (h : π ≫ z = o ≫ a),
      o.hom.left.app _ ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) = ηL.left.app (op ⦋0⦌) (ComposableArrows.mk₀
          ((lieAlgebraFunctor k H).elementsMk (.of k k) (1 : (pointReduction k H _).ker))) ∧
      IsTrivialTorsorPoint k H η π ∧
      AreNaturallyEquivalentOver Q.obj.hom (ηL ≫ a.hom).left
        (ClassicalPrestack.animatedPointsMap (adjointActedFunctor k H).atlas ≫ ηQ).left ∧
      IsQuotientStack k H (IntegralKernel.fibreProductMap π π a h h) :=
  DerivedGeometry.exists_isQuotientStack_selfIntersection (adjointActedFunctor k H) hη
    (isDerivedStack_relativeMaps_torsorVertex
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) η hη.2.1)
    (isInitialOver_torsorArrows_of_finiteType hη) hL hQ (zeroSection k H) hz

end LanglandsStatement
