import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Value

/-!
# The `SO(3)` invariant of surgeries on the figure-eight knot

The asymptotics of the `SO(3)` Reshetikhin–Turaev invariant of a surgery on the figure-eight knot
are computed from a double sum, `WRT.FigureEightAsymptotics.surgeryValue`. For every slope and every
odd level `r ≥ 3` this sum is the value of the official invariant `WRT.IsSO3Value` on the surgered
manifold. So the double sum is the official invariant on these manifolds.
-/

open scoped Manifold ContDiff

namespace Published2.Links.FigureEightSurgery

/-- **The double sum is the `SO(3)` invariant**: at an odd level `r ≥ 3`, a number is a value of the
official invariant on the manifold obtained by surgery with slope `p` on the figure-eight knot
exactly when it is the double sum. -/
theorem isSO3Value_iff_eq_surgeryValue
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {r : ℕ} (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hr : Odd r) (h3 : 3 ≤ r) {z : ℂ} :
    WRT.IsSO3Value r M oM z ↔ z = WRT.FigureEightAsymptotics.surgeryValue p r :=
  ⟨WRT.FigureEightAsymptotics.eq_surgeryValue hK hM,
    fun h => h ▸ WRT.FigureEightAsymptotics.isSO3Value_surgeryValue hK hM hr h3⟩

end Published2.Links.FigureEightSurgery
