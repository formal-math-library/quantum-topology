/-
Loops of hyperbolic manifolds and the thick part.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.CompactVolume
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry

/-!
# Short loops and the thick part

A loop shorter than the radius of a chart ball is contractible, so every point of a hyperbolic
manifold lies in the `ε`-thick part for small `ε`. A compact hyperbolic manifold is complete of
finite volume.

## Main results

* `Hyperbolic.ManifoldStructure.exists_mem_thickPart`: every point is thick for some `ε > 0`.
* `Hyperbolic.ManifoldStructure.exists_thickPart_eq_univ`: a compact manifold is all thick for
  some `ε > 0`.
* `Hyperbolic.ManifoldStructure.thinPart_union_thickPart`: the two parts cover the manifold.
* `Hyperbolic.ManifoldStructure.isCompleteOfFiniteVolume_of_compactSpace`: compact hyperbolic
  manifolds are complete of finite volume.
-/

open Set Topology Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic.ManifoldStructure

variable {n d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The two parts cover the manifold. -/
theorem thinPart_union_thickPart (S : ManifoldStructure d M) (ε : ℝ) :
    S.thinPart ε ∪ S.thickPart ε = univ :=
  eq_univ_of_forall fun x => (em (x ∈ S.thickPart ε)).symm.imp_left fun h => by
    simp only [thickPart, mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨γ, hγ, hl⟩ := h
    exact ⟨γ, hγ, hl.le⟩

/-- The thick parts shrink as `ε` grows. -/
theorem thickPart_anti (S : ManifoldStructure d M) {ε ε' : ℝ} (h : ε ≤ ε') :
    S.thickPart ε' ⊆ S.thickPart ε :=
  fun _ hx γ hγ => (ENNReal.ofReal_le_ofReal h).trans (hx γ hγ)

/-- In a simply connected manifold every point is thick. -/
theorem thickPart_eq_univ [SimplyConnectedSpace M] (S : ManifoldStructure d M) (ε : ℝ) :
    S.thickPart ε = univ :=
  eq_univ_of_forall fun _ γ hγ => absurd (SimplyConnectedSpace.paths_homotopic γ _) hγ

/-- The distance from the initial point of a path to any of its points is at most its length. -/
theorem pathEDist_le_pathLength (S : ManifoldStructure d M) {x y : M} (γ : Path x y)
    (t : unitInterval) : S.pathEDist x (γ t) ≤ S.pathLength γ := by
  have h := eVariationOn.edist_le (fun t => show S.Metrized from γ t)
    (mem_univ (0 : unitInterval)) (mem_univ t)
  refine le_trans (le_of_eq ?_) h
  change S.pathEDist x (γ t) = S.pathEDist (γ 0) (γ t)
  rw [γ.source]

/-- Around every point the points are thick for one `ε > 0`: short loops are contractible. -/
theorem exists_thickPart_mem_nhds (S : ManifoldStructure (n + 1) M) (x : M) :
    ∃ ε > 0, S.thickPart ε ∈ 𝓝 x := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_atlas x
  have hpos : IsOpen (Space.coord '' φ.target) :=
    Space.isOpenEmbedding_coord.isOpenMap _ φ.open_target
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hpos (Space.coord (φ x))
    (mem_image_of_mem _ (φ.map_source hx))
  have hnhds : Space.coord ⁻¹' Metric.ball (Space.coord (φ x)) ρ ∈ 𝓝 (φ x) :=
    Space.isOpenEmbedding_coord.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hρ)
  obtain ⟨r₀, hr₀, hrsub₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hnhds (φ.open_target.mem_nhds (φ.map_source hx)))
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, r₀ = r + r := ⟨r₀ / 2, half_pos hr₀, (add_halves r₀).symm⟩
  refine ⟨r, hr, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hx,
    (φ.continuousAt hx).preimage_mem_nhds (Metric.closedBall_mem_nhds (φ x) hr)]
    with y hy hyball γ hγ
  refine not_lt.1 fun hlt => hγ ?_
  have hrsub : Metric.closedBall (φ y) r ⊆
      Space.coord ⁻¹' Metric.ball (Space.coord (φ x)) ρ ∩ φ.target :=
    (Metric.closedBall_subset_closedBall' (add_le_add_right
      (Metric.mem_closedBall.1 hyball) r)).trans hrsub₀
  have hmem : ∀ t, γ t ∈ φ.source ∧
      Space.coord (φ (γ t)) ∈ Metric.ball (Space.coord (φ x)) ρ := fun t => by
    obtain ⟨hs, hd⟩ := S.edist_chart_le_pathEDist hφ hy (fun z hz => (hrsub hz).2)
      ((S.pathEDist_le_pathLength γ t).trans_lt hlt)
    refine ⟨hs, (hrsub (Metric.mem_closedBall'.2 ?_)).1⟩
    have := hd.trans ((S.pathEDist_le_pathLength γ t).trans hlt.le)
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at this
  let L : unitInterval × unitInterval → EuclideanSpace ℝ (Fin (n + 1)) := fun p =>
    (1 - (p.1 : ℝ)) • Space.coord (φ (γ p.2)) + (p.1 : ℝ) • Space.coord (φ y)
  have hL : ∀ p, L p ∈ Space.coord '' φ.target := fun p => hρsub <|
    (convex_ball _ _) (hmem p.2).2 (hrsub (Metric.mem_closedBall_self hr.le)).1 (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)
  have hLc : Continuous L := by
    have h1 : Continuous fun t => Space.coord (φ (γ t)) :=
      Space.isOpenEmbedding_coord.continuous.comp
        (φ.continuousOn.comp_continuous γ.continuous fun t => (hmem t).1)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (h1.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  choose q hq hqL using hL
  have hqc : Continuous q := by
    rw [Space.isOpenEmbedding_coord.isEmbedding.continuous_iff]
    exact hLc.congr fun p => (hqL p).symm
  have hq_eq : ∀ p z, L p = Space.coord z → q p = z := fun p z h =>
    Space.isOpenEmbedding_coord.injective ((hqL p).trans h)
  refine ⟨{
    toFun := fun p => φ.symm (q p)
    continuous_toFun := φ.continuousOn_symm.comp_continuous hqc hq
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · change φ.symm (q (0, t)) = γ t
    rw [hq_eq _ (φ (γ t)) (by simp [L]), φ.left_inv (hmem t).1]
  · change φ.symm (q (1, t)) = Path.refl y t
    rw [hq_eq _ (φ y) (by simp [L]), φ.left_inv hy]
    rfl
  · change φ.symm (q (s, t)) = γ t
    have hγt : γ t = y := by
      rcases ht with rfl | rfl
      · exact γ.source
      · exact γ.target
    rw [hq_eq _ (φ y) (by simp [L, hγt, ← add_smul]), φ.left_inv hy, hγt]

/-- Every point lies in the thick part for some `ε > 0`. -/
theorem exists_mem_thickPart (S : ManifoldStructure (n + 1) M) (x : M) :
    ∃ ε > 0, x ∈ S.thickPart ε :=
  (S.exists_thickPart_mem_nhds x).imp fun _ h => ⟨h.1, mem_of_mem_nhds h.2⟩

/-- A compact hyperbolic manifold is all `ε`-thick for some `ε > 0`. -/
theorem exists_thickPart_eq_univ [CompactSpace M] (S : ManifoldStructure (n + 1) M) :
    ∃ ε > 0, S.thickPart ε = univ := by
  suffices h : ∃ ε > 0, univ ⊆ S.thickPart ε from h.imp fun _ h => ⟨h.1, univ_subset_iff.1 h.2⟩
  refine isCompact_univ.induction_on (p := fun s => ∃ ε > 0, s ⊆ S.thickPart ε)
    ⟨1, one_pos, empty_subset _⟩ (fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, hst.trans h⟩) ?_ fun x _ => ?_
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    exact ⟨min ε ε', lt_min hε hε', union_subset (h.trans (S.thickPart_anti (min_le_left _ _)))
      (h'.trans (S.thickPart_anti (min_le_right _ _)))⟩
  · obtain ⟨ε, hε, h⟩ := S.exists_thickPart_mem_nhds x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ε, hε, subset_rfl⟩

/-- A compact hyperbolic manifold has finite volume. -/
theorem hasFiniteVolume_of_compactSpace [CompactSpace M] (S : ManifoldStructure (n + 1) M) :
    S.HasFiniteVolume :=
  S.exists_cover_tsum_volume_lt_top

/-- A compact hyperbolic manifold is complete of finite volume. -/
theorem isCompleteOfFiniteVolume_of_compactSpace [CompactSpace M]
    (S : ManifoldStructure (n + 1) M) : S.IsCompleteOfFiniteVolume :=
  ⟨S.completeSpace_of_compactSpace, S.hasFiniteVolume_of_compactSpace⟩

end Hyperbolic.ManifoldStructure
