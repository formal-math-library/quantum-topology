import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel

/-!
# The labelling map of the surface of a framed knot

On the surface of a positively oriented zero-framed tube with tunnels around a knot in the
three-sphere there is a map to the circle that is `1` on the lower circles, which bound discs in
the exterior, has degree zero on every closed curve that bounds a disc in the complement of the
knot, as the circles around the tunnels do, and has degree `p` on the curves of the tube that go
`p` times round the meridian.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsCircleLift.add_two_pi`: lifts grow by the
  degree. -/

open scoped Manifold ContDiff Topology Real

open Set Metric Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

/-- A lift along a closed curve grows by the degree in every turn. -/
theorem IsCircleLift.add_two_pi {S : Type*} [TopologicalSpace S] {f : C(S, Circle)}
    {c : C(Circle, S)} {H : ℝ → ℝ} (hH : IsCircleLift f c H) (θ : ℝ) :
    H (θ + 2 * π) = H θ + Circle.degree (f.comp c) * (2 * π) :=
  Circle.lift_add_two_pi hH.1 hH.2 θ

end FurtherProofs.DInvariant.FloerAnalysis.Surgery
