/-
Every chart of the boundary of a linked ball shows exactly one link of `ℝ³`.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartStandard
import Canon.Lemmas.FloerLinks.Ball.Comparison

/-!
# The link seen in a chart

A chart of the boundary of a linked ball, defined off a point that does not lie on the link, takes
the link to a link of `ℝ³`.  There is exactly one link of `ℝ³` that is seen in the chart.
-/

open FoamCat Knot
open scoped Manifold

namespace FloerLinks.Ball

/-- **In every chart of the boundary of a linked ball off its link exactly one link is seen.** -/
theorem existsUnique_isLinkInChart {X : BallLink} {p : X.space}
    {ψ : EuclideanSpace ℝ (Fin 3) → X.space} (h : X.IsChart p ψ) :
    ∃! K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents, X.IsLinkInChart ψ K := by
  obtain ⟨c, -, rfl⟩ := exists_linkChart X p ψ h
  exact ⟨c.link, c.isLinkInChart', fun K hK => link_eq_of_isLinkInChart h hK c.isLinkInChart'⟩

end FloerLinks.Ball
