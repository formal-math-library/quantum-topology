/-
Uniqueness of the type D invariant of bordered manifolds with torus boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.BaseStep
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.End
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.LeftPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.Moves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceStructure
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.Start
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Exit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Orientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.LeftPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LowerInvariant
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.RangeInvariant
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.Invariant
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.LeftPieceMoves

/-!
# Uniqueness of the type D invariant

Two invariants of one bordered manifold are read off nice diagrams of it.  After stabilisations
these diagrams are joined by isotopies and slides on one surface.  A left piece of the code of
either one has a unit cycle at the first diagram, hence at the second, and this gives a morphism
of the structures that is a homotopy equivalence without chords; there is one in each direction.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_of_isCFD`: **uniqueness of `CFD`**.
-/

open scoped Manifold ContDiff Topology
open Set BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing BorderedFloer.LoopExchange
  BorderedFloer.CurveClassification FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P : Finset (Fin m × ZMod 4)}

/-- Joined diagrams give a morphism of their structures that is an equivalence without chords. -/
theorem hasChordFreeEquivalence_of_joined {K K' : AnalyticBorderedDiagram torusCircle}
    (hK : K.IsProvinciallyAdmissible) (hj : IsJoinedOnSurface K K')
    {γ : Fin 2 → Circle → K.Surface} {low : Fin m → Fin K.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (K.alphaCount + 1)} (h : IsReadCode K γ p₀ edge low up P)
    {N : TypeD (BorderedGenerators p₀ low up)} (hi : ∀ x, N.idem x = generatorIdem low x.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P)
    {γ' : Fin 2 → Circle → K'.Surface} {m' : ℕ}
    {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
    {low' : Fin m' → Fin K'.alphaCount ⊕ Fin 2} {up' : Fin m' → Fin (K'.alphaCount + 1)}
    {P' : Finset (Fin m' × ZMod 4)} (h' : IsReadCode K' γ' p₀' edge' low' up' P')
    {X : TypeD (BorderedGenerators p₀' low' up')} (hXi : ∀ x, X.idem x = generatorIdem low' x.1)
    (hX : X.δ = typeDMatrix p₀' edge' low' up' P') : HasChordFreeEquivalence N X := by
  obtain ⟨L, eL, hL⟩ := exists_leftPiece h N hi
  exact hasChordFreeEquivalence_end h.loopCode h.up_edge hδ hL h' hXi hX
    ((hasUnitCycles_start h hi hδ hL).of_isJoinedOnSurface hL.admissible
      (isRangeInvariant_hasUnitCycle eL _) (inv_translate h.loopCode h.up_edge hδ hL)
      (inv_finger h.loopCode h.up_edge hδ hL) (inv_thin h.loopCode h.up_edge hδ hL)
      (inv_lower h.loopCode h.up_edge hδ hL) hK hj)

/-- Joining through admissible diagrams on one surface is symmetric. -/
theorem isJoinedOnSurface_symm {K K' : AnalyticBorderedDiagram torusCircle}
    (hK : K.IsProvinciallyAdmissible) (hj : IsJoinedOnSurface K K') : IsJoinedOnSurface K' K := by
  induction hj with
  | refl => exact .refl
  | @tail B C hKB hBC ih =>
    refine Relation.ReflTransGen.head ⟨?_, hBC.2.symm⟩ ih
    rcases hKB.cases_tail with rfl | ⟨B', -, hB⟩
    · exact hK
    · exact hB.1

/-- A chain of stabilisations keeps the structure of a nice diagram. -/
theorem hasNiceStructure_of_chain {H K : AnalyticBorderedDiagram torusCircle} {n : ℕ}
    {N : TypeD (Fin n)} (h : HasNiceStructure H N) (hc : Relation.ReflTransGen IsBaseStep H K) :
    HasNiceStructure K N := by
  induction hc with
  | refl => exact h
  | tail _ e ih => exact hasNiceStructure_of_baseStep ih e

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Uniqueness of `CFD`.**  The invariants of one bordered structure of an orientable manifold
are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_isCFD (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    {φ : ℝ × ℝ → M} {n n' : ℕ} {N : TypeD (Fin n)} {N' : TypeD (Fin n')}
    (h : IsCFD ((𝓡∂ 3).boundary M) φ N) (h' : IsCFD ((𝓡∂ 3).boundary M) φ N') :
    N.IsHomotopyEquivalent N' := by
  obtain ⟨o, H, hR, ha, hH, hN⟩ := exists_niceStructure ho h
  obtain ⟨o', H', hR', ha', hH', hN'⟩ := exists_niceStructure ho h'
  obtain rfl : o' = o := orientation_eq_of_isBorderedManifold hR'.1 hR.1
  obtain ⟨K, K', hc, hc', hK, hK', hj⟩ := exists_moves hR hR' ha ha' hH hH'
  obtain ⟨γ, m, p₀, edge, low, up, P, X, hr, hi, hδ, hNX⟩ := hasNiceStructure_of_chain hN hc
  obtain ⟨γ', m', p₀', edge', low', up', P', X', hr', hi', hδ', hNX'⟩ :=
    hasNiceStructure_of_chain hN' hc'
  exact CurveExistence.isHomotopyEquivalent_trans hNX
    (CurveExistence.isHomotopyEquivalent_trans
      ((hasChordFreeEquivalence_of_joined hK hj hr hi hδ hr' hi' hδ').isHomotopyEquivalent
        (hasChordFreeEquivalence_of_joined hK' (isJoinedOnSurface_symm hK hj) hr' hi' hδ' hr hi
          hδ))
      (CurveExistence.isHomotopyEquivalent_symm hNX'))

end FloerTheory.BorderedUniqueness

end
