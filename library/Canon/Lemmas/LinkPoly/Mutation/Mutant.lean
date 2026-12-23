/-
Diagram codes of a Conway mutant that differ by a turn of a disc with curls at its ends.
-/
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairCurls
import Canon.Lemmas.LinkPoly.Mutation.Turn
import Canon.Diagram.Presents

/-!
# Codes of a mutant

A link of the 3-sphere and a Conway mutant of it have diagrams whose codes differ by a turn of a
disc with curls at its eight ends, and the orientation is carried along.

## Main statements

* `Knot.Link.IsMutant.exists_discMutation`: such diagrams exist.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- **Codes of a mutant.** -/
theorem IsMutant.exists_discMutation {n : ℕ}
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsMutant L') :
    ∃ (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (P : Diagram.PD) (o : P.Orientation)
      (P' : Diagram.PD) (o' : P'.Orientation) (μ : Diagram.PD.DiscMutation P P'),
      L.IsotopicB K.toSphere ∧ L'.IsotopicB K'.toSphere ∧ P.IsDiagramOf o K ∧
        P'.IsDiagramOf o' K' ∧ μ.cutDisc.IsCurled ∧ μ.Carries o o' := by
  obtain ⟨M, M', hL, hL', ⟨T⟩⟩ := h.exists_turnedPair
  obtain ⟨K, K', Q, D, -, -, hK, hK', hD, hcurl, hcross⟩ := T.exists_generic
  obtain ⟨P, o, P', o', μ, hP, hP', hc, hcar, -⟩ := Q.exists_discMutation_curled hD hcross hcurl
  exact ⟨K, K', P, o, P', o', μ, hL.trans (isotopic_toSphere_iff.2 hK),
    hL'.trans (isotopic_toSphere_iff.2 hK'), hP, hP', hc, hcar⟩

end Link

end Knot
