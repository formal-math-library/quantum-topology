/-
Twin traces on the marked bundles of a web.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.WebHomology.SharpData

/-!
# Twin traces on marked bundles of a web

The connections on the marked bundles of a web with a Hopf link are irreducible over the ball at
infinity without the link.  Twin traces of curves in this region are functions of the connections on
finitely many of these bundles, which have trivialisations over a common part.

## Main result

* `FurtherProofs.WebHomology.exists_twinRegion`
-/

open scoped Manifold
open Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open InstantonWeb hiding Space

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official Orbifold.RegularPart

/-- **A region for twin traces** on finitely many marked bundles of a web. -/
theorem exists_twinRegion [MeasurableSpace ThreeSphere] [BorelSpace ThreeSphere] {K : Web}
    (a : SharpData K) {s : Set (MarkedConnection a.data.atlas (markedBall a.radius)
      (hopfArc a.radius))} (hs : s.Finite) :
    ∃ (O : Opens (RegularPart (𝓡 3) (Bifold a.data.atlas))) (o : Manifold.Orientation (𝓡 3) O)
      (e : OrientedFrame o) (R : Set (Bifold a.data.atlas)) (hR : ∀ z ∈ {y : O | y.1.1 ∈ R},
        ((toRegular a.data.atlas).symm z.1 : ThreeSphere) ∈ markedBall a.radius \ hopfArc a.radius),
      IsFull O ∧ (∃ x, ∀ y : O, y.1.1 ≠ x) ∧ IsOpen R ∧ IsPreconnected R ∧ R.Nonempty ∧
        ∀ α ∈ s, let F := (quaternionBundle a.data.metric a.data.isOriented a.data.convex_domain
            α.isConnection)
          (∀ f, F.IsConnection f → F.IsIrreducibleOver R f) ∧
            ∃ (V : F.Trivialization e) (χ : (ℝ → O) → ℝ), IsSign {y : O | y.1.1 ∈ R} χ ∧
              ∀ (D : TwinData {y : O | y.1.1 ∈ R}) f, F.IsConnection f →
                (D.datum a.data.metric a.data.isOriented a.data.convex_domain hR).eval α.spin
                  (α.form + ofForm a.data.metric a.data.convex_domain α.bundle f) =
                    D.eval e χ (V.connection f) := by
  obtain ⟨hR, hR0, hR'⟩ := isConnected_markedBall_diff a.ball.2
  have := hs.to_subtype
  have : Nonempty (Bifold a.data.atlas) := ⟨hR0.some⟩
  obtain ⟨O, o, e, hO, hx, hV⟩ := exists_trivialization_notMem (Z := {hR0.some})
    (isSlight_compl_regular a.data.atlas) (finite_singleton _) fun α : s =>
      quaternionBundle a.data.metric a.data.isOriented a.data.convex_domain α.1.isConnection
  have hRO : ∀ z ∈ {y : O | (y.1.1 : ThreeSphere) ∈ markedBall a.radius \
      (sharpSet K a.radius ∪ hopfArc a.radius)}, ((toRegular a.data.atlas).symm z.1 : ThreeSphere) ∈
        markedBall a.radius \ hopfArc a.radius := fun z hz => ⟨hz.1, fun h => hz.2 (.inr h)⟩
  refine ⟨O, o, e, _, hRO, hO, ⟨_, hx⟩, hR, hR', hR0, fun α hα =>
    ⟨fun f hf => isIrreducibleOver_diff a.ball.2 α.isMarking _ _ _ α.isConnection hf, ?_⟩⟩
  obtain ⟨V⟩ := hV ⟨α, hα⟩
  exact ⟨V, exists_isSign _ _ _ α.isConnection α.spin V hRO⟩

end FurtherProofs.WebHomology
