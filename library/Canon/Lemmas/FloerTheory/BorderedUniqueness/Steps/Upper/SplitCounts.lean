/-
Split quotients by the counts of the capped pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle

/-!
# Split counts

A glued diagram has split counts when, with marks chosen off given thin sets, near a split path over
a good right path every regular path has the pairs of a chord-free generator and a generator of the
right piece as a split quotient, with the hat differentials of the capped pieces at the right path
on the second coordinate.  One thin set that the marks avoid serves all given ones.

## Main definitions

* `FloerTheory.BorderedUniqueness.HasSplitCounts`: these diagrams.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- **Split counts.**  Near split paths the quotient of the pairs is split, with the hat matrices
of the capped pieces at the right path on the second coordinate. -/
def HasSplitCounts {A : Type} [Fintype A] [DecidableEq A] (eL : A → L.Generator)
    (dA : Matrix A A (ZMod 2)) : Prop :=
  ∀ [Fintype (gluedBased L H).Generator] [Fintype (MatchedGenerator L H eL)]
    [DecidableEq (MatchedGenerator L H eL)]
    (e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (gluedBased L H).Generator), (∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) →
    ∃ F : Set (GluedSurface L H), IsClosed F ∧ interior F = ∅ ∧ gluedBasepoint L H ∉ F ∧
      ∀ X : Set (GluedSurface L H), IsClosed X → interior X = ∅ →
        ∃ Q : Set (GluedSurface L H), Q.Finite ∧ Disjoint Q (X ∪ F) ∧
          Q ⊆ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) ∧
          ∀ (M : Set (GluedSurface L H)) (D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)),
            Q ⊆ M → Disjoint M F → (∀ i, (D₁ i).marked = M) →
            ∃ N ∈ 𝓝 (complexStructurePath
                (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
              ∀ J₁ ∈ N, IsGoodRight L H D₁ J₁ →
              ∃ V, IsOpen V ∧ switchSet L H M ⊆ V ∧
                ∀ (U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus))
                  (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
                    (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
                  (D : AnalyticData (gluedBased L H)),
                  IsOpen U → switchSet L H M ⊆ U → U ⊆ V → D.marked = M → D.IsPath P →
                  IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁
                    U P →
                  ∃ O, IsOpen O ∧ P ∈ O ∧
                    ∀ J ∈ O, D.IsPath J → IsRegularBothWays (gluedBased L H) J →
                    ∃ dR : Matrix (MatchedGenerator L H eL) (MatchedGenerator L H eL) (ZMod 2),
                      IsIdemCompatible (matchedIdem L H) (matchedIdem L H) dR ∧
                      IsSplitQuotient e (hatMatrix (gluedBased L H) J) dA dR ∧
                      ∀ (i : Fin 2) y y' (z z' : (cappedBased L H i).Generator),
                        i ∈ H.occupied y.1 → i ∈ H.occupied y'.1 →
                        (∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1.1) →
                        (∀ t, SymmetricProductSpace.mk t = z'.1 →
                          range t = right L H '' y'.1.1) →
                        dR y y' = hatMatrix (cappedBased L H i) J₁ z z'

end FloerTheory.BorderedUniqueness
