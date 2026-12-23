/-
Stabilisation data exist at every small disc of a diagram.
-/
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.JoinedPath
import Canon.Lemmas.FloerAnalysis.Naturality.Plumbing
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Stabilisation data at a disc

A chart of the surface of a diagram whose closed unit disc misses the circles and the basepoint,
with all tuples that meet the disc in the open set of the data, and a nearly symmetric path give a
datum of stretched stabilisations: the torus of two angles with its two circles, connected sums
for all neck parameters and the joined paths of the interpolation.

## Main definitions

* `FloerTheory.StageEdges.datum`: the datum at a disc.

## Main results

* `FloerTheory.StageEdges.exists_stabilisationDatum`: such data exist.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample SymmetricProductSpace

noncomputable section

namespace FloerTheory.StageEdges

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)

/-- The surface of a diagram is compact. -/
theorem compactSpace_surface : CompactSpace D.Surface :=
  (D.isDiagram.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr D.isDiagram.complexStructure.range_eq)).symm)).compactSpace

/-- The two circles of the torus summand cross positively. -/
theorem velocity_newLower_newUpper (s t : Circle) :
    0 < ((starRingEnd ℂ) (velocity newLower s) * velocity newUpper t).im := by
  rw [newLower, newUpper, TorusCircles.velocity_meridianCurve, TorusCircles.velocity_longitudeCurve]
  simp

variable {D} {z : OpenPartialHomeomorph D.Surface ℂ}
  (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
  (hz : closedBall (0 : ℂ) 1 ⊆ z.target)

include hzm hz in
/-- The connected sum with the torus for a neck parameter. -/
theorem exists_torusSum (ε : Ioo (0 : ℝ) (1 / 4)) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace ℂ A) (_ : RiemannSurface A)
      (_ : Nonempty A) (e₁ : OpenPartialHomeomorph D.Surface A)
      (e₂ : OpenPartialHomeomorph AngleTorus A), IsPlumbing z torusCoordinate ε.1 e₁ e₂ :=
  exists_neckSum hzm (IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)) hz
    closedBall_subset_target ε.2.1 (by linarith [ε.2.2])

variable (hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
  (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
  {J : D.StructurePath}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)

include hnear in
/-- The tuples which meet the open disc lie in the open set of the data. -/
theorem mem_nearDiagonal_of_points (x : D.SymProduct)
    (hx : ∃ a ∈ points x, a ∈ z.symm '' ball 0 1) : x ∈ D.nearDiagonal := by
  obtain ⟨a, ha, had⟩ := hx
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  exact hnear p ⟨k, image_mono ball_subset_closedBall had⟩

/-- **The datum of stretched stabilisations at a disc.** -/
def datum : StabilisationDatum D J where
  chart := z
  chart_mem := hzm
  closedBall_subset := hz
  disjoint_disc := hdisj
  mem_nearDiagonal := hnear
  Torus := AngleTorus
  topology := inferInstanceAs (TopologicalSpace AngleTorus)
  chartedSpace := inferInstanceAs (ChartedSpace ℂ AngleTorus)
  riemannSurface := inferInstanceAs (RiemannSurface AngleTorus)
  isOfType := Surface.isOfType_torus
  lowerCircle := newLower
  upperCircle := newUpper
  isSmoothEmbedding_lowerCircle := TorusCircles.isSmoothEmbedding_meridianCurve _ _
  isSmoothEmbedding_upperCircle := TorusCircles.isSmoothEmbedding_longitudeCurve _ _
  crossing := AngleTorus.mk (Circle.exp π) (Circle.exp π)
  inter_eq := range_newLower_inter_range_newUpper
  positive s t _ := velocity_newLower_newUpper s t
  torusChart := torusCoordinate
  torusChart_mem := IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)
  closedBall_subset_torusChart := closedBall_subset_target
  disjoint_torusDisc := disjoint_disc_circles
  interp := interpolation D J
  contMDiffOn_interp := contMDiffOn_interpolation hJ
  isNearlySymmetric_interp := isNearlySymmetricPathFor_interpolation hJ
  interp_of_one_le _ hr _ hs := interpolation_of_one_le hJ hr hs
  interp_of_le_half _ hr s _ := interpolation_of_le_half hr s
  ConnectedSum ε := (exists_torusSum hzm hz ε).choose
  sumTopology ε := (exists_torusSum hzm hz ε).choose_spec.choose
  sumChartedSpace ε := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose
  sumRiemannSurface ε := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose
  nonemptyConnectedSum ε :=
    (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose_spec.choose
  oldPart ε :=
    (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  newPart ε :=
    (exists_torusSum hzm hz
      ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  isPlumbing ε :=
    (exists_torusSum hzm hz
      ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  path ε :=
    let _ := (exists_torusSum hzm hz ε).choose_spec.choose
    let _ := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose
    have := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose
    have := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have := compactSpace_surface D
    joinedPath hz closedBall_subset_target ε.2
      (exists_torusSum hzm hz
        ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec J
  isJoinedPath ε :=
    let _ := (exists_torusSum hzm hz ε).choose_spec.choose
    let _ := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose
    have := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose
    have := (exists_torusSum hzm hz ε).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have := compactSpace_surface D
    isJoinedPath_joinedPath hz closedBall_subset_target ε.2
      (exists_torusSum hzm hz
        ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      (IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)) (diag_subset_and_hermitian D).1
      (mem_nearDiagonal_of_points hnear) (diag_subset_and_hermitian D).2 hJ

include hzm hz hdisj hnear hJ in
/-- **Stabilisation data exist at every such disc, for every nearly symmetric path.** -/
theorem exists_stabilisationDatum : ∃ K : StabilisationDatum D J, K.chart = z :=
  ⟨datum hzm hz hdisj hnear hJ, rfl⟩

end FloerTheory.StageEdges

end
