/-
Diagrams of one bordered manifold with torus boundary are joined after stabilisations.
-/
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BordismModel
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.HeightTransport
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.Moves
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.Realise
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# Moves between diagrams of one bordered manifold

A bordered manifold with torus boundary is a bordism to nothing, on which each of its diagrams
with standard directions at the puncture is the middle level of a height with one maximum.  Two
such diagrams become, after stabilisations, provincially admissible diagrams which isotopies and
slides on one surface join.

## Main results

* `FloerTheory.BorderedUniqueness.exists_moves`: the moves.
-/

open scoped Manifold ContDiff
open BorderedFloer FloerTheory.BorderedMoves FloerTheory.BorderedSides Sutured.EndFlow
open BorderedFloer.AnalyticDiagramTest (torusCircle directions)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The standard directions of the torus circle are the middles of the sides of its polygon. -/
theorem directions_eq_neg_midAngle (q : Fin 4) :
    directions q = -PointedMatchedCircle.midAngle (k := 1) q := by
  fin_cases q <;> simp [directions, PointedMatchedCircle.midAngle] <;> ring

/-- A stabilisation of a diagram with half the chart is a base step. -/
theorem isBaseStep_of_shrunk {A B : AnalyticBorderedDiagram torusCircle}
    (h : Nonempty (BaseStabilisation (BorderedSides.shrunk A) B)) : IsBaseStep A B :=
  ⟨1 / 2, half_mem_Ioc, h⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Diagrams of one bordered manifold with torus boundary**, provincially admissible and with
standard directions, become after stabilisations diagrams joined on one surface. -/
theorem exists_moves {o : Manifold.Orientation (𝓡∂ 3) M} {φ : ℝ × ℝ → M}
    {H H' : AnalyticBorderedDiagram torusCircle} (h : H.Represents o (torusParametrisation φ))
    (h' : H'.Represents o (torusParametrisation φ)) (ha : H.angle = directions)
    (ha' : H'.angle = directions) (hH : H.IsProvinciallyAdmissible)
    (hH' : H'.IsProvinciallyAdmissible) :
    ∃ K K' : AnalyticBorderedDiagram torusCircle, Relation.ReflTransGen IsBaseStep H K ∧
      Relation.ReflTransGen IsBaseStep H' K' ∧ K.IsProvinciallyAdmissible ∧
      K'.IsProvinciallyAdmissible ∧ IsJoinedOnSurface K K' := by
  obtain ⟨N, W, ψ, hW, hmodel⟩ := exists_bordismModel h.1
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel W.carrier
  obtain ⟨f, v, δ, low, high, top, c, e, hf, hc, he, hx⟩ := exists_middle_of_represents W
    (hmodel _ h) (fun q => (congrFun ha q).trans (directions_eq_neg_midAngle q)) hι
  obtain ⟨f', v', δ', low', high', top', c', e', hf', hc', he', hx'⟩ :=
    exists_middle_of_represents W (hmodel _ h')
      (fun q => (congrFun ha' q).trans (directions_eq_neg_midAngle q)) hι
  obtain ⟨K, K', hK, hK', hrest⟩ :=
    exists_isJoinedOnSurface_of_middle hasCappedIsotopies_of_genusOne hι
      hW.isEmbedding_boundary.2.le hf hf' hc hc' he hx hH he' hx' hH' (ha.trans ha'.symm)
  exact ⟨K, K', Relation.ReflTransGen.mono (fun _ _ => isBaseStep_of_shrunk) _ _ hK,
    Relation.ReflTransGen.mono (fun _ _ => isBaseStep_of_shrunk) _ _ hK', hrest⟩

end FloerTheory.BorderedUniqueness

end
