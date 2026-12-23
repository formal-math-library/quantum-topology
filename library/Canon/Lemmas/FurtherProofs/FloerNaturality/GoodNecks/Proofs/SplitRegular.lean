/-
The stretched path of a generic path is regular in all classes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Collar
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ConstantCarried
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.EdgeSheets
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.CollarCarried
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GoodEdge
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SplitFamily

/-!
# Regularity of stretched paths

The split paths of the paths of a diagram have enough directions of perturbation at every disc of
the model that is not constant: a functional that annihilates the range of the linearised equation
and the velocities is carried by the new point near an edge, hence by the crossing of the two new
circles, hence is zero.  So the split path of a generic path is regular in all classes, and the
stretched paths of a generic path are.

## Main results

* `FurtherProofs.FloerNaturality.eq_zero_of_splitVelocities`: the directions.
* `FurtherProofs.FloerNaturality.exists_isGδ_dense_isMinusRegular_splitPath`: split paths.
* `FurtherProofs.FloerNaturality.hasGoodNecks`: stretched paths.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open FurtherTheory.FloerNaturality.Placement
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A' : AnalyticData (modelDiagram D c hc hdis)} {J' : A'.PathsOf}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin (D.d + 1) → ℂ) → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1) → Fin (D.d + 1) → ℂ}
  {V' : Set ((ℝ × ℝ) × (Fin (D.d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {ρ R : ℝ} {ξ : StripSections (D.d + 1) p}
  {l : Lp (Fin (D.d + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- **The split paths have enough directions** at a disc that is not constant: a functional that
annihilates the range of the linearised equation and the velocities of the split paths is zero. -/
theorem eq_zero_of_splitVelocities (hp : 2 < p) (hp' : p ≠ ⊤) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0)
    (hχ1 : ∀ t, (∀ᶠ e in 𝓝 (newMap c (torusLower t)), χ e = 1) ∧
      ∀ᶠ e in 𝓝 (newMap c (torusUpper t)), χ e = 1) {J : A.PathsOf}
    (hP : J'.1 = splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
    (hu : IsDisc A' J' x y u) (hne : ∃ z z', u z ≠ u z')
    (hΦ : IsDiscChart (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (lowerTorus (modelDiagram D c hc hdis)) (upperTorus (modelDiagram D c hc hdis))
      x.1 y.1 Φ Ψ V' W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hl : ∀ ξ', l (linearisation Φ (splitPath (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) χ J.1) ξ ξ') = 0)
    {V : A.DirectionOf →
      EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hV0 : ∀ (Z : A.DirectionOf) (s : ℝ), (∀ x, Z.1 s x = 0) → ∀ x, V Z s x = 0)
    (hV1 : ∀ Z : A.DirectionOf, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ (splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c)).source, χ q.2 = 1 →
      ∀ (a : Fin D.d → ℂ) (τ : ℂ), V Z s (splitChart (oldPiece c) (isOpen_torusBand c)
          (disjoint_oldPiece_torusBand c) q) (splitDeriv (oldPiece c) (isOpen_torusBand c)
            (disjoint_oldPiece_torusBand c) q (a, τ)) =
        splitDeriv (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) q
          ((Z.1 s q.1 (J.1 s q.1 a) : Fin D.d → ℂ) - J.1 s q.1 (Z.1 s q.1 a), 0))
    (hlV : ∀ (Z : A.DirectionOf) (hm : MemLp (chartVelocity Φ (V Z) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip)), l (hm.toLp _) = 0) : l = 0 := by
  obtain ⟨E, hE, hnd⟩ := exists_finite_nodup hu
  obtain ⟨δ, hδ, v, b, x₀, y₀, hcol, hsol⟩ := exists_collar hP hχ1 hu
  have hpt : ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ), q ∈ openStrip ∧ b q ∈ torusBand c ∧
      appendPoint (SymmetricProductSpace.map (oldPiece c) (v q), b q) = stripForm u q := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hcol q hq
    rw [splitChart_source] at h1
    exact ⟨⟨⟨hq.1.1, hq.1.2.trans_le hδ.2⟩, hq.2⟩, h1.2, h2⟩
  by_cases hv : ∀ δ' ∈ Ioc (0 : ℝ) δ, ∃ q ∈ Ioo (0 : ℝ) δ' ×ˢ univ, v q ≠ x₀.1
  · by_contra hl0
    have key := forall_isCarried_crossing hp hp' hAV hχ hχI hχ0 hP hu hΦ hsec hl hl0 hE hnd
      fun δ₁ hδ₁ => ?_
    · obtain ⟨q, hq⟩ := (hE.countable.dense_compl ℝ).inter_open_nonempty _ isOpen_openStrip
        ⟨(1 / 2, 0), by norm_num [openStrip]⟩
      exact hl0 (eq_zero_of_constantSheet hp hp' hAV hχ hχI hχ0
        ((hχ1 1).1.mono fun e h => h.trans (hχ1 1).1.self_of_nhds.symm) hP hu hΦ hsec hl
        (forall_mem_of_openStrip hE (isClosed_setOf_mem_points _) fun q hq => (key q hq).1)
        (hE.measure_zero _) hnd hq (key q hq).2)
    · have hδ' : min δ δ₁ ∈ Ioc (0 : ℝ) δ := ⟨lt_min hδ.1 hδ₁, min_le_left _ _⟩
      have hsub : Ioo (0 : ℝ) (min δ δ₁) ×ˢ (univ : Set ℝ) ⊆ Ioo (0 : ℝ) δ ×ˢ univ :=
        prod_mono (Ioo_subset_Ioo_right hδ'.2) Subset.rfl
      obtain ⟨q, hq, h⟩ := exists_isCarried_collar hp hp' hAV hχ hχI hχ0 hP hu hΦ hsec hl hV0 hV1
        hlV ⟨hδ'.1, hδ'.2.trans hδ.2⟩ (fun q hq => hcol q (hsub hq)) (hsol _ hδ') (hv _ hδ')
      obtain ⟨h1, h2, h3⟩ := hpt q (hsub hq)
      refine ⟨q, h1, hq.1.2.trans_le (min_le_right _ _), b q, h2, ?_, h⟩
      rw [← h3, points_appendPoint]
      exact Multiset.mem_cons_self _ _
  · push Not at hv
    obtain ⟨δ', hδ', hv⟩ := hv
    obtain ⟨z, z', hz⟩ := hne
    have key := forall_eq_of_constantOthers hAV hχ hχI hχ0 hP hu hE hnd hδ'.1
      (x' := SymmetricProductSpace.map (oldPiece c) x₀.1) fun q hq hqδ => ?_
    · exact absurd ((key z).trans (key z').symm) hz
    · have hq' : q ∈ Ioo (0 : ℝ) δ' ×ˢ (univ : Set ℝ) := ⟨⟨hq.1.1, hqδ⟩, hq.2⟩
      obtain ⟨-, h2, h3⟩ := hpt q ⟨⟨hq.1.1, hqδ.trans_le hδ'.2⟩, hq.2⟩
      exact ⟨b q, h2, hv q hq' ▸ h3⟩

/-- **The split path of a generic path is regular** in all classes. -/
theorem exists_isGδ_dense_isMinusRegular_splitPath (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {A : AnalyticData D}
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal) {χ : ModelSurface c → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ torusCore c, χ e = 0)
    (hχ1 : ∀ t, (∀ᶠ e in 𝓝 (newMap c (torusLower t)), χ e = 1) ∧
      ∀ᶠ e in 𝓝 (newMap c (torusUpper t)), χ e = 1) :
    ∃ G : Set A.PathsOf, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, (modelDiagram D c hc hdis).IsMinusRegular p
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1) := by
  have : BaireSpace A.PathsOf :=
    baireSpace_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset
  have : FirstCountableTopology A.PathsOf := firstCountableTopology_isNearlySymmetricPathFor
  obtain ⟨A', hσ, V, hcont, hsm, hder, hV0, hV1⟩ := exists_splitFamily c hc hdis A hAV hχ hχI hχ0
  exact exists_isGδ_dense_isMinusRegular (D := modelDiagram D c hc hdis) (A := A') hp hp' hcont
    (fun J {_} y => A.directionFamily J y) (fun J {_} y => (A.directionFamily_spec J y).2.2.1)
    (fun J {_} y => (A.directionFamily_spec J y).2.2.2.1) hsm V hder
    fun J x y u hu hne Φ Ψ V' W ρ R hΦ ξ hsec l hl hlV =>
      eq_zero_of_splitVelocities hp hp' hAV hχ hχI hχ0 hχ1 rfl hu hne hΦ hsec hl (hV0 J) (hV1 J) hlV

/-- The cut-off of the stretched path is one near the two coordinate circles of the torus. -/
theorem eventually_torusFunction_eq_one {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {y : AngleTorus}
    (hy : y ∈ crossNbhd 1) (hys : y ∉ (torusCoordinates.coord 0).source) :
    ∀ᶠ e in 𝓝 (newMap c y), torusFunction c modelCutoff e = 1 := by
  have hs : y ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates hys
  have ht := (newMap c).map_source hs
  filter_upwards [(newMap c).open_target.mem_nhds ht, ((newMap c).continuousAt_symm ht)
    ((isOpen_crossNbhd 1).mem_nhds (((newMap c).left_inv hs).symm ▸ hy))] with e h1 h2
  rw [torusFunction, if_pos h1]
  exact modelCutoff_eq_one
    (disjoint_right.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) h2)

/-- **The stretched path of a generic path is regular** in all classes. -/
theorem hasGoodNecks (X : BasedThreeManifold) [Fact (1 ≤ (3 : ℝ≥0∞))] : HasGoodNecks X := by
  intro D hd z hzm hz hdisj hnear r hr
  have := (pointed D hd).isOfType.compactSpace
  have hc := neckCoordinates_target hzm hz hr
  obtain ⟨hχ, hχ0⟩ := contMDiff_torusFunction (X := (pointed D hd).Surface)
    (c := neckCoordinates hzm hz hr) hc contMDiff_modelCutoff fun e he => modelCutoff_eq_zero he
  refine exists_isGδ_dense_isMinusRegular_splitPath (D := pointed D hd) (A := data D hd)
    (by norm_num) (by norm_num) hc
    (disjoint_neckCoordinates hd hzm hz hdisj hr) (fun x ⟨a, ha, hao⟩ => ?_) hχ (fun e => ?_) hχ0
    fun t => ⟨eventually_torusFunction_eq_one hc
      ((torusCircles_subset_crossNbhd one_pos).1 ⟨t, rfl⟩) (mk_notMem_torusCoord_source t).1,
        eventually_torusFunction_eq_one hc
      ((torusCircles_subset_crossNbhd one_pos).2 ⟨t, rfl⟩) (mk_notMem_torusCoord_source t).2⟩
  · obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨v, hv, hve⟩ := not_not.1 hao
    exact hnear p ⟨k, neckCoordinates_source_subset hzm hz hr (hve ▸
      ((neckCoordinates hzm hz hr).coord 0).map_target (hc ▸ ball_subset_ball (by norm_num) hv))⟩
  · rw [torusFunction]
    split_ifs
    exacts [FloerTheory.StageEdges.radiusStep_mem_Icc _, ⟨le_rfl, zero_le_one⟩]

end FurtherProofs.FloerNaturality

end
