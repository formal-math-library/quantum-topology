/-
The conjugate of a datum of stabilisation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.HeegaardFloer.Conjugation.JoinedPath
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Conjugate stabilisations

A stabilisation datum of a diagram with a path gives one of the conjugate diagram with the
conjugate path: the torus and all connected sums are replaced by their conjugate surfaces, the
two new circles change places, which keeps their crossing positive, and the interpolating paths
are conjugated.

## Main definitions

* `FloerAnalysis.StabilisationDatum.conjugate K`: the conjugate datum.
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.StabilisationDatum

open HeegaardFloer HeegaardFloer.Conjugation

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}

/-- The crossing of the new circles is a point of the torus of a datum. -/
instance (K : StabilisationDatum D J) : Nonempty K.Torus := ⟨K.crossing⟩

/-- **The conjugate datum**: conjugate surfaces, exchanged new circles and conjugate paths. -/
def conjugate (K : StabilisationDatum D J) :
    StabilisationDatum (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) where
  chart := antiChart (toConj D.Surface).symm K.chart
  chart_mem := antiChart_mem_maximalAtlas (S := ConjSurface D.Surface)
    (isAntiBiholomorphic_toConj (S := D.Surface)).symm K.chart_mem
  closedBall_subset z hz := ⟨mem_univ _, show conj z ∈ _ ∧ _ from
    ⟨K.closedBall_subset (by simpa using hz), mem_univ _⟩⟩
  disjoint_disc := by
    have h := (disjoint_image_iff (toConj D.Surface).injective).2 K.disjoint_disc
    simp only [image_union, image_iUnion, image_singleton, ← range_comp] at h
    rw [union_comm (⋃ i, range _) (⋃ i, range _)] at h
    exact h.mono_left (antiChart_symm_image_closedBall (toConj D.Surface).symm K.chart 1).le
  mem_nearDiagonal p hp := by
    obtain ⟨k, hk⟩ := hp
    obtain ⟨q, hq, hqp⟩ :=
      (antiChart_symm_image_closedBall (toConj D.Surface).symm K.chart 1).le hk
    refine ⟨_, K.mem_nearDiagonal ((toConj D.Surface).symm ∘ p) ⟨k, ?_⟩,
      (symHomeomorph_mk _ _).trans rfl⟩
    exact Set.mem_of_eq_of_mem ((toConj D.Surface).symm_apply_eq.2 hqp.symm) hq
  Torus := ConjSurface K.Torus
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  isOfType := K.isOfType
  lowerCircle := toConj K.Torus ∘ K.upperCircle
  upperCircle := toConj K.Torus ∘ K.lowerCircle
  isSmoothEmbedding_lowerCircle := K.isSmoothEmbedding_upperCircle.diffeomorph_comp
    (surfaceDiffeomorph isAntiBiholomorphic_toConj)
  isSmoothEmbedding_upperCircle := K.isSmoothEmbedding_lowerCircle.diffeomorph_comp
    (surfaceDiffeomorph isAntiBiholomorphic_toConj)
  crossing := toConj K.Torus K.crossing
  inter_eq := by
    rw [range_comp, range_comp, ← image_inter (toConj K.Torus).injective, inter_comm, K.inter_eq,
      image_singleton]
  positive s t hst := by
    rw [velocity_toConj, velocity_toConj, Complex.conj_conj, mul_comm]
    exact K.positive t s ((toConj K.Torus).injective hst).symm
  torusChart := antiChart (toConj K.Torus).symm K.torusChart
  torusChart_mem := antiChart_mem_maximalAtlas isAntiBiholomorphic_toConj.symm K.torusChart_mem
  closedBall_subset_torusChart z hz := ⟨mem_univ _, show conj z ∈ _ ∧ _ from
    ⟨K.closedBall_subset_torusChart (by simpa using hz), mem_univ _⟩⟩
  disjoint_torusDisc := by
    rw [antiChart_symm_image_closedBall, Homeomorph.symm_symm]
    have h := (disjoint_image_iff (toConj K.Torus).injective).2 K.disjoint_torusDisc
    simp only [image_union, ← range_comp] at h
    rwa [union_comm] at h
  interp r := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) (K.interp r)
  contMDiffOn_interp := contMDiffOn_conjPath (isAntiBiholomorphic_conjugateHomeomorph D)
    (fun r _ => (K.isNearlySymmetric_interp r).1) K.contMDiffOn_interp
  isNearlySymmetric_interp r :=
    (isConjugateTriple_conjugateDiagram D).isNearlySymmetricPathFor_conjPath
      (K.isNearlySymmetric_interp r)
  interp_of_one_le r hr s hs :=
    congrArg (conjField (isAntiBiholomorphic_conjugateHomeomorph D))
      (K.interp_of_one_le r hr (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  interp_of_le_half r hr s hs :=
    (congrArg (conjField (isAntiBiholomorphic_conjugateHomeomorph D))
      (K.interp_of_le_half r hr (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)).trans
      (conjField_complexStructure _)
  ConnectedSum ε := ConjSurface (K.ConnectedSum ε)
  sumTopology _ := inferInstance
  sumChartedSpace _ := inferInstance
  sumRiemannSurface _ := inferInstance
  nonemptyConnectedSum _ := inferInstance
  oldPart ε := conjPartial (K.oldPart ε)
  newPart ε := conjPartial (K.newPart ε)
  isPlumbing ε := isPlumbing_conj (K.isPlumbing ε)
  path ε := conjPath isAntiBiholomorphic_toConj (K.path ε)
  isJoinedPath ε := isJoinedPath_conj (K.isPlumbing ε) ε.2.1.le
    (ε.2.2.le.trans (by norm_num)) (K.isJoinedPath ε)

end FloerAnalysis.StabilisationDatum
