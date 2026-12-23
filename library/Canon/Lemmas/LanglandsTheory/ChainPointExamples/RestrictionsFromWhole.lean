import Canon.LanglandsStatement.SatakeFunctor.ChainPoint

/-!
# Restrictions are determined by those from larger discs

In a chain the identification of two bundles on a smaller disc is the only map of bundles there
that is compatible with their restrictions from a larger disc, such as the disc around all the
points with nothing removed.  So the composite of the steps is no further datum.

## Main results

* `LanglandsTheory.ChainPointExamples.restrict_hom_eq`
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsTheory.ChainPointExamples

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **The restriction between two nodes is determined by their restrictions from a third**: a map
of the bundles over the same map of discs that gives the same composite is the restriction. -/
theorem restrict_hom_eq (A : ChainPoint.{u, w} X G) {N n n' : ChainNode A.operation}
    (h₀ : N ≤ n) (h : n ≤ n')
    (m : SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom A.disjoint h))
      (A.torsor n') (A.torsor n))
    (e : m.hom ≫ (A.restrict h₀).hom = (A.restrict (h₀.trans h)).hom) :
    m.hom = (A.restrict h).hom :=
  (A.restrict h₀).isPullback.hom_ext (e.trans (A.restrict_trans h₀ h).symm)
    (m.isPullback.w.trans (A.restrict h).isPullback.w.symm)

end LanglandsTheory.ChainPointExamples
