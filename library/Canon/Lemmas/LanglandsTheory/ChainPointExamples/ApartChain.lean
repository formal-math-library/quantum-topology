import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures

/-!
# A chain over two clusters

Two different rational points have disjoint graphs, so they carry a chain over two clusters.

## Main results

* `LanglandsTheory.ChainPointExamples.exists_apart_chain`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  InfinityCat

namespace LanglandsTheory.ChainPointExamples

variable {k : Type u} [Field k]

/-- Two labels in separate clusters, as the identity of their colour. -/
abbrev apartStep : FactorisationOperation.{w} :=
  FactorisationOperation.identity ⟨1, ⊥, true⟩

/-- **A chain over two clusters**: two different rational points have disjoint graphs, so the
trivial bundles on their discs form a chain over two clusters, with nodes and a nonzero algebra. -/
theorem exists_apart_chain {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {p q : testScheme (CommAlgCat.of k k) ⟶ X} (h : p ≠ q) :
    ∃ A : ChainPoint.{u, w} X G, A.operation = apartStep ∧ Nontrivial A.algebra ∧
      HEq A.points (![p, q] : Fin 2 → _) ∧ Nonempty (ChainNode A.operation) := by
  have hx : IsClusterDisjoint X (FactorisationOperation.colour apartStep.{w})
      (![p, q] : Fin 2 → _) := by
    intro i j hij t _ e
    refine hij ?_
    have := RepresentationPointsFixtures.isIso_residue (k := k) t
    have he := (cancel_epi ((testScheme (CommAlgCat.of k k)).left.fromSpecResidueField t)).1
      (by simpa using e.symm : _ ≫ ((![p, q] : Fin 2 → _) i).left =
        _ ≫ ((![p, q] : Fin 2 → _) j).left)
    have e' := Over.OverMorphism.ext he
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e' h | exact absurd e'.symm h
  exact ⟨ChainPoint.Sanity.trivialPoint apartStep (![p, q] : Fin 2 → _) hx, rfl,
    inferInstanceAs (Nontrivial k), HEq.rfl,
    ⟨⟨Set.univ, ∅, ∅, rfl, Set.empty_subset _, Set.empty_subset _, fun _ _ _ h => h.elim⟩⟩⟩

end LanglandsTheory.ChainPointExamples

end
