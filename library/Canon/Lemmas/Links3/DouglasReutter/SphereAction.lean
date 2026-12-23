import Canon.DouglasReutter.CanonicalState
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Lemmas.DouglasReutter.SimplexBoundary

/-!
# The 10j action of the lines on the 4-sphere

* `DouglasReutter.canonicalValue_simplexBoundary`: over the 2-category of words graded by an abelian
  group, the 10j action of the canonical associated state of a state of lines on the boundary of the
  5-simplex is `1` for a 2-cocycle and `0` otherwise.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

open scoped Classical in
/-- On the boundary of the 5-simplex the 10j action of the canonical associated state of the
lines of a function `g` is `1` if `g` is a 2-cocycle, and `0` if it is not. -/
theorem canonicalValue_simplexBoundary {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type}
    [Field k] [IsAlgClosed k] (c : Bichar G k) (h : (semistrict c).IsPrefusion k)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4)
    (hT : ∀ t : (TriangulationB.simplexBoundaryB 4).Simplex 3,
      Nat.card {s : (TriangulationB.simplexBoundaryB 4).Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (g : (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex.OrdTriangle →
      G) :
    (lineState c _ g).canonicalValue h (pivotal c) oT hT =
      if ∀ κ : (TriangulationB.simplexBoundaryB
          4).complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2 then 1 else 0 := by
  simp only [State.canonicalValue, State.tenJProduct_eq_finprod_ite]
  refine (finsum_finprod_tenJ_lineState c h oT _ _ _ fun κ =>
    (lineState c _ g).pairing_dualFamily h (pivotal c) κ _).trans ?_
  by_cases hg : ∀ κ : (TriangulationB.simplexBoundaryB
      4).complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2
  · refine (if_pos hg).trans (Eq.trans (Eq.trans (finprod_congr fun ξ => ?_)
      (simplexBoundaryB.finprod_crossing c oT hg)) (if_pos hg).symm)
    by_cases hξ : ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1
    · exact (if_pos hξ).trans (if_pos hξ).symm
    · exact (if_neg hξ).trans (if_neg hξ).symm
  · exact (if_neg hg).trans (if_neg hg).symm

end DouglasReutter
