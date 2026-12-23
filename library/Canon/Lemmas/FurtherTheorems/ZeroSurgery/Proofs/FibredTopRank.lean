/-
The top level of the hat knot complex of a fibred knot.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceModTwo
import Canon.KnotFloer.Proofs.TopFibred
import Canon.Lemmas.Grid.PresentationExists

/-!
# The top level of a fibred knot

The integral knot Floer group of a fibred knot at its genus is infinite cyclic, so modulo two it has
one class that is not zero, and the level of the hat knot complex at the genus has rank at most one.

## Main results

* `FurtherTheorems.ZeroSurgery.levelRank_le_one_of_isFibred`
-/

open scoped Manifold

namespace FurtherTheorems.ZeroSurgery

/-- **The top level of a fibred knot** has rank at most one. -/
theorem levelRank_le_one_of_isFibred
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : Knot.IsFibred K)
    {H : GridConcordance.FilteredComplex} (hH : GridConcordance.IsHatKnotComplex K H) :
    FloerAnalysis.Grid.levelRank H (Knot.genus K) ≤ 1 := by
  obtain ⟨n, G, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨E⟩ := KnotFloer.top_addEquiv_int_of_isFibred_proved K hK G hG S i
  obtain ⟨hone, huniq⟩ := G.zmod_two_of_addEquiv_int S {i} _ E
  exact FarFloer.FibredDetection.levelRank_genus_le_one hG i hone huniq hH

end FurtherTheorems.ZeroSurgery
