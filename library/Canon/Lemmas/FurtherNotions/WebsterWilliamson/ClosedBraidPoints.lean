import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosedBraid
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UniversalScheme

/-!
# Points of the quotient stack of the closure of a braid word

Consider the diagram of the closure of a braid word with labels one. Its quotient stack is
connected, and for every set of crossings it has a geometric point that lies exactly in the big
cells of these crossings: there the minors of the crossings are units.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_geometricPoint_closedBraid`
* `FurtherNotions.WebsterWilliamson.exists_universal_closedBraid`
-/

open CategoryTheory WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k F : Type) [Field k] [Field F] [Algebra k F]

/-- There is a geometric point in the big cells of the crossings outside a given set `J`. -/
theorem exists_geometricPoint_closedBraid [Fintype k] [IsAlgClosure k F]
    (J : Finset (Fin w.length)) : ∃ P : GeometricPoint (diagramStack (closedBraid w 1) k) F,
      ∀ a : Fin w.length, IsUnit (LabelledDiagram.minor (D := closedBraid w 1) a P.point) ↔
        a ∉ J := by
  obtain ⟨P, hP, -⟩ := exists_rationalPoint (k := k) (w := w) F J
  have hφ : IsIsomorphism (closedBraidMap w k) := fun _ _ _ ↦
    ⟨bijective_closedBraidMap_onGroup w k, bijective_closedBraidMap_onPoints w k⟩
  let P' : GeometricPoint (diagramStack (closedBraid w 1) k) F :=
    ⟨(lisseMap F hφ.isEquivalence.isSmooth).obj P.scheme, P.2⟩
  have h : P'.point = (closedBraidMap w k).onPoints P.point :=
    ((closedBraidMap w k).onPoints_mapPoint P.value P.scheme.point).symm
  refine ⟨P', fun a ↦ ?_⟩
  rw [h]
  exact (iff_of_eq (congrArg IsUnit (minor_closedBraidMap w k a P.point))).trans
    ((mem_openPart_iff (c := braidStack.letter w k a)).trans (hP a).not)

/-- All schemes over the quotient stack have maps to an irreducible one. -/
theorem exists_universal_closedBraid [PerfectField k] [Algebra.IsAlgebraic k F] :
    ∃ p₀ : LisseEtale (diagramStack (closedBraid w 1) k) F,
      IsDomain p₀.ring ∧ ∀ p, Nonempty (p ⟶ p₀) := by
  have hφ : IsIsomorphism (closedBraidMap w k) := fun _ _ _ ↦
    ⟨bijective_closedBraidMap_onGroup w k, bijective_closedBraidMap_onPoints w k⟩
  have : Fact (closedBraidMap w k).IsEquivalence := ⟨hφ.isEquivalence⟩
  let G := lisseMap F hφ.isEquivalence.isSmooth
  exact ⟨G.obj (braidStack.universalScheme w k F),
    inferInstanceAs (IsDomain (braidStack.universalScheme w k F).ring), fun p ↦
      (braidStack.nonempty_hom_universalScheme w k F (G.objPreimage p)).map
        ((G.objObjPreimageIso p).inv ≫ G.map ·)⟩

end FurtherNotions.WebsterWilliamson
