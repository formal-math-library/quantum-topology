/-
Data for the instanton homology of a web exist.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GoodPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.InnerRegion
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible

/-!
# Data for `J♯`

The flat connections on the marked bundles of a web with a Hopf link are irreducible over the ball
at infinity, so there are good perturbations.

## Main results

* `FurtherProofs.WebHomology.isConnected_markedBall_diff`: the ball at infinity without the link.
* `FurtherProofs.WebHomology.nonempty_sharpData`
-/

open scoped Manifold ContDiff
open Set Metric
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official

section

variable {K : Web} {r : ℝ} (hr : IsBallRadius K r)
include hr

/-- **The ball at infinity without the web and the arc** is open and connected. -/
theorem isConnected_markedBall_diff : IsOpen (markedBall r \ (sharpSet K r ∪ hopfArc r)) ∧
    IsConnected (markedBall r \ (sharpSet K r ∪ hopfArc r)) := by
  obtain ⟨A, -⟩ := GaugeAnalysis.WebAtlas.exists_sharpAtlas hr
  obtain ⟨φ, -, hφ, -, -, hball, -⟩ := exists_isHopfBall hr
  have hs : ball 0 1 ⊆ φ.symm.source := fun y _ => hφ.ge (mem_univ y)
  have h0 : IsOpen (markedBall r) := hball ▸ φ.symm.isOpen_image_of_subset_source isOpen_ball hs
  have hS : IsSlight (𝓡 3) (OrbifoldSpace.proj ⁻¹' ((sharpSet K r ∪ hopfArc r)ᶜ : Set (Bifold A)) :
      Set (Over A))ᶜ := by
    rw [preimage_compl, compl_compl]
    exact isSlight_preimage A (isSlight_hopfArc r)
  refine ⟨h0.sdiff ((isWeb_sharpSet hr).isClosed.union (isSlight_hopfArc r).isClosed),
    (dense_of_isSlight (X := Bifold A) hS).inter_open_nonempty _ h0
      (hball ▸ (nonempty_ball.2 one_pos).image _), ?_⟩
  exact isPreconnected_of_isSlight (X := Bifold A) hS h0 <|
    hball ▸ (convex_ball 0 1).isPreconnected.image _ (φ.symm.continuousOn.mono hs)

/-- **The ball at infinity** has a region away from the web and the arc over which the flat
connections on all marked bundles are irreducible. -/
private theorem exists_ballRegion [MeasurableSpace ThreeSphere] [BorelSpace ThreeSphere]
    {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)} (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) :
    ∃ R : Set ThreeSphere, IsOpen R ∧ closure R ⊆ markedBall r \ (sharpSet K r ∪ hopfArc r) ∧
      IsPreconnected R ∧ R.Nonempty ∧ ∀ (c : MarkedConnection A (markedBall r) (hopfArc r)) a,
        (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical a →
          (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R a := by
  obtain ⟨h0, h2, h1⟩ := isConnected_markedBall_diff hr
  have h3 (x : Bifold A) : connectedComponent x = univ :=
    have : PreconnectedSpace (Bifold A) := Subtype.preconnectedSpace
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
    PreconnectedSpace.connectedComponent_eq_univ x
  obtain ⟨R, hR, hRU, hR', hR0, hirr⟩ := Orbifold.exists_inner_region (X := Bifold A)
    (T := metricFrame g ho hA) (isSlight_compl_regular A)
    (Ω := markedBall r \ (sharpSet K r ∪ hopfArc r)) h0
    (fun x => by rwa [h3, inter_univ]) (fun x => by rwa [h3, inter_univ])
    (𝓕 := range fun c : MarkedConnection A (markedBall r) (hopfArc r) =>
      quaternionBundle g ho hA c.isConnection) (by
        rintro _ ⟨c, rfl⟩ a ha
        exact isIrreducibleOver_diff hr c.isMarking g ho hA c.isConnection ha.1)
  simp only [h3, inter_univ] at hR' hR0
  exact ⟨R, hR, hRU, hR' h2.some, hR0 h2.some, fun c => hirr _ ⟨c, rfl⟩⟩

end

/-- **Data for `J♯` exist.** -/
theorem nonempty_sharpData (K : Web) : Nonempty (SharpData K) := by
  borelize ThreeSphere
  obtain ⟨r, hr⟩ := GaugeAnalysis.WebAtlas.exists_isBallRadius K
  obtain ⟨A, ho, hpos, hA, hcone, ⟨g⟩⟩ := GaugeAnalysis.WebAtlas.exists_sharpAtlas hr
  obtain ⟨R, hR, hRU, hR', hR0, hirr⟩ := exists_ballRegion hr g ho hA
  have : ConnectedSpace ThreeSphere := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨π, hπ, -⟩ := exists_isGoodUpTo g ho hA (fun c => hirr c 0) hR hR' hR0 hRU 2
  exact ⟨⟨⟨r, hr⟩, ⟨A, ho, hA, g, π, hπ⟩, hpos, hcone⟩⟩

end FurtherProofs.WebHomology
