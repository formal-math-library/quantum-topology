/-
Visible webs have instanton homology.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Homology
import Canon.Lemmas.FurtherProofs.WebHomology.MarkedConnection
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialFrame
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible
import Canon.Lemmas.FurtherProofs.WebHomology.Slight
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Visible webs have instanton homology

The bundle of a visible web over its orbifold is that of a marked connection.  So its homology
modulo two shows that the official one does not vanish.

## Main result

* `FurtherProofs.WebHomology.nontrivial_of_isVisible`
-/

open scoped Manifold ContDiff Quaternion
open Set
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb Orbifold Orbifold.Official Orbifold.OrbifoldSpace

/-- **Visible webs have instanton homology.** -/
theorem nontrivial_of_isVisible {K : Web} (h : IsVisible (Manifold.sphereOrientation 3)
    (toSphere '' K.carrier) (toSphere '' K.vertices)) (a : SharpData K) :
    Nontrivial a.homology := by
  have ha := a.orientedData.2.2
  obtain ⟨φ, hφ, -, -, hK, hB', hw⟩ := exists_isHopfBall a.ball.2
  have hB : IsBifold (N := Bifold a.data.atlas) (sharpSet K a.radius) (toSphere '' K.vertices) :=
    isBifold_official (isWeb_sharpSet a.ball.2) a.data.atlas ha
  let o : Manifold.Orientation (𝓡 3) (Bifold a.data.atlas) := Manifold.sphereOrientation 3
  let φ' : OpenPartialHomeomorph (Bifold a.data.atlas) Space := φ
  have h0 : IsVisibleAt o (toSphere '' K.carrier) (toSphere '' K.vertices) φ' := @h φ hφ
  obtain ⟨T, F, hT, ht, hm, Y, j, hj, hj', hY, hex⟩ := h0 (hK ▸ hB)
  obtain ⟨c, U, hU, hc⟩ := exists_markedConnection hφ hK (isWeb_sharpSet a.ball.2) ha ht hm hB' hw
    a.data.metric a.data.isOriented a.data.convex_domain
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have h1 (y) (hy : y ∈ (regular : Set (Cover (𝓡 3) (Bifold a.data.atlas)))) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (proj : _ → Bifold a.data.atlas) y :=
    (hB.isLocalDiffeomorphAt ((hB.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp)
  have h2 : (metricFrame a.data.metric a.data.isOriented a.data.convex_domain).IsPositive T
      (.refl (Bifold a.data.atlas)) :=
    MetricFrame.IsOver.isPositive_of_isLift
      (isOver_metricFrame_sphere a.orientedData.2.1 _ _ _) hT h1 h1
      (fun y hy _ => ⟨mdifferentiableAt_id, Manifold.Orientation.preservesAt_id _ _⟩)
      fun x _ => ⟨_, isLift_refl x⟩
  have h3 := h2.trans hY.symm.isPositive
  have h4 := hc.trans hY.symm.isCovered
  rw [OpenPartialHomeomorph.refl_trans] at h3 h4
  exact nontrivial_homology (isFree_data a) a.data.convex_domain hB.isSlight (c := c) hex hj' hj h3
    hU (by simpa only [LinearIsometryEquiv.trans_refl] using h4)

end FurtherProofs.WebHomology
