/-
The overlap of two patches and the cover of a closed manifold by patches.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Patch
import Canon.Lemmas.GaugeAnalysis.Marking.Sections

/-!
# Overlaps of patches

Two patches have a canonical change of coordinates over the points they share.  It extends
smoothly beyond the closed cubes, so that it has bounded derivatives on the overlap.  Without
singular set every point of the manifold is the centre of a patch, so a closed manifold is covered
by finitely many.

## Main definitions

* `GaugeAnalysis.Patch.overlapMap`, `GaugeAnalysis.Patch.overlap`.

## Main results

* `GaugeAnalysis.Patch.contDiffOn_overlapMap`: the change extends smoothly beyond the cubes.
* `GaugeAnalysis.exists_finite_patches`: a closed manifold is covered by finitely many half cubes.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S}

namespace Patch

variable (a b : Patch A)

/-- The points under a patch depend continuously on the point of its source. -/
theorem continuousOn_point : ContinuousOn a.point a.source :=
  (A.continuousOn_chart a.index).comp a.contDiffOn_toFun.continuousOn fun _x hx => (a.mapsTo hx).1

/-- The map of a patch has a smooth inverse near each of its values. -/
theorem exists_inverse {x : Coord 3} (hx : x ∈ a.source) :
    ∃ (V : Set (Coord 3)) (g : Coord 3 → Coord 3), IsOpen V ∧ a.toFun x ∈ V ∧
      ContDiffOn ℝ ∞ g V ∧ g (a.toFun x) = x ∧ ∀ y ∈ V, g y ∈ a.source ∧ a.toFun (g y) = y := by
  have hd : ∀ z ∈ a.source, ∃ D : Coord 3 ≃L[ℝ] Coord 3,
      HasFDerivAt a.toFun (D : Coord 3 →L[ℝ] Coord 3) z := fun z hz => by
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ a.toFun z).toLinearMap
      (a.bijective_fderiv z hz)).toContinuousLinearEquiv, ?_⟩
    exact ((a.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      (a.isOpen_source.mem_nhds hz)).hasFDerivAt
  have hc : ∀ z ∈ a.source, ContDiffAt ℝ ∞ a.toFun z := fun z hz =>
    a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hz)
  obtain ⟨D, hD⟩ := hd x hx
  set T := (hc x hx).toOpenPartialHomeomorph _ hD (by simp) with hT
  have hxT : x ∈ T.source := (hc x hx).mem_toOpenPartialHomeomorph_source hD (by simp)
  refine ⟨T.target ∩ T.symm ⁻¹' a.source, T.symm,
    T.symm.isOpen_inter_preimage a.isOpen_source,
    ⟨by simpa [hT] using T.map_source hxT, ?_⟩, fun y hy => ?_, ?_, fun y hy =>
      ⟨hy.2, by simpa [hT] using T.right_inv hy.1⟩⟩
  · rw [mem_preimage, show a.toFun x = T x by simp [hT], T.left_inv hxT]
    exact hx
  · obtain ⟨D', hD'⟩ := hd _ hy.2
    refine (T.contDiffAt_symm hy.1 (f₀' := D') ?_ ?_).contDiffWithinAt
    · simpa [hT] using hD'
    · simpa [hT] using hc _ hy.2
  · rw [show a.toFun x = T x by simp [hT]]
    exact T.left_inv hxT

/-- A patch maps open sets to open sets of the manifold. -/
theorem isOpen_image {U : Set (Coord 3)} (hU : IsOpen U) (hUs : U ⊆ a.source) :
    IsOpen (a.point '' U) := by
  have h : IsOpen (a.toFun '' U) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨V, g, hV, hxV, hg, hgx, hgV⟩ := a.exists_inverse (hUs hx)
    refine mem_of_superset (inter_mem (hV.mem_nhds hxV)
      ((hg.continuousOn.continuousAt (hV.mem_nhds hxV)).preimage_mem_nhds
        (hU.mem_nhds (hgx.symm ▸ hx)))) fun y hy => ⟨g y, hy.2, (hgV y hy.1).2⟩
  rw [show a.point '' U = A.chart a.index '' (a.toFun '' U) from (image_image (A.chart a.index) a.toFun U).symm]
  exact A.isOpen_image a.index _ h (image_subset_iff.2 fun x hx => (a.mapsTo (hUs hx)).1)

/-- The points of the first source over the second one. -/
def overlapDomain : Set (Coord 3) :=
  a.source ∩ a.point ⁻¹' (b.point '' b.source)

/-- The change of coordinates, on the overlap of the sources. -/
def overlapMap : Coord 3 → Coord 3 :=
  fun x => Function.invFunOn b.point b.source (a.point x)

/-- The change of coordinates lies over the identity. -/
theorem overlapMap_spec {x : Coord 3} (hx : x ∈ a.overlapDomain b) :
    a.overlapMap b x ∈ b.source ∧ b.point (a.overlapMap b x) = a.point x := by
  obtain ⟨y, hy, hyx⟩ := hx.2
  exact Function.invFunOn_pos ⟨y, hy, hyx⟩

/-- The overlap of the sources is open. -/
theorem isOpen_overlapDomain : IsOpen (a.overlapDomain b) :=
  a.continuousOn_point.isOpen_inter_preimage a.isOpen_source (b.isOpen_image b.isOpen_source subset_rfl)

/-- **The change of coordinates is smooth on the overlap of the sources.** -/
theorem contDiffOn_overlapMap [IsManifold I ∞ M] :
    ContDiffOn ℝ ∞ (a.overlapMap b) (a.overlapDomain b) := by
  intro x hx
  obtain ⟨hy, hyx⟩ := a.overlapMap_spec b hx
  set y := a.overlapMap b x
  obtain ⟨V, τ, hV, hyV, -, himo, hτ, hτs⟩ := exists_chartInverse A (b.mapsTo hy)
  obtain ⟨W, g, hW, hyW, hg, hgy, hgW⟩ := b.exists_inverse hy
  have hax : ContMDiffAt 𝓘(ℝ, Coord 3) I ∞ a.point x :=
    (A.contMDiffAt_chart a.index _ (a.mapsTo hx.1).1 (a.mapsTo hx.1).2).comp x
      (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hx.1)).contMDiffAt
  have hmem : A.chart b.index '' V ∈ 𝓝 (a.point x) :=
    himo.mem_nhds ⟨_, hyV, hyx⟩
  have hτx : τ (a.point x) = b.toFun y := by rw [← hyx]; exact hτ _ hyV
  have h1 : ContDiffAt ℝ ∞ (fun z => τ (a.point z)) x :=
    contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt hmem).comp x hax)
  have h2 : ContDiffAt ℝ ∞ (fun z => g (τ (a.point z))) x :=
    (hτx.symm ▸ hg.contDiffAt (hW.mem_nhds hyW) : ContDiffAt ℝ ∞ g (τ (a.point x))).comp x h1
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(a.isOpen_overlapDomain b).mem_nhds hx,
    hax.continuousAt.preimage_mem_nhds hmem,
    h1.continuousAt.preimage_mem_nhds
      (hW.mem_nhds (show τ (a.point x) ∈ W by rwa [hτx]))] with z hz hzV hzW
  obtain ⟨hm, hmz⟩ := a.overlapMap_spec b hz
  refine b.injOn_chart hm (hgW _ hzW).1 ?_
  show b.point _ = b.point _
  obtain ⟨v, hv, hvz⟩ := hzV
  rw [hmz]
  show a.point z = A.chart b.index (b.toFun (g (τ (a.point z))))
  rw [(hgW _ hzW).2]
  show a.point z = A.chart b.index (τ (a.point z))
  rw [← hvz, hτ v hv]

variable [IsManifold I ∞ M]

/-- **The overlap of two patches**, inside the cubes of half-width `r`. -/
def overlap (r : ℝ) (hr : r ≤ 1) : PatchLink a b where
  set := cube 3 r ∩ a.point ⁻¹' (b.point '' cube 3 r)
  map := a.overlapMap b
  isOpen_set := (a.continuousOn_point.mono (a.cube_subset hr)).isOpen_inter_preimage
    (isOpen_cube r) (b.isOpen_image (isOpen_cube r) (b.cube_subset hr))
  subset_cube _ hx μ := (hx.1 μ).trans_le hr
  mapsTo x hx := by
    obtain ⟨y, hy, hyx⟩ := hx.2
    obtain ⟨hm, hmx⟩ := a.overlapMap_spec b ⟨a.cube_subset hr hx.1, y, b.cube_subset hr hy, hyx⟩
    rw [b.injOn_chart hm (b.cube_subset hr hy) (hmx.trans hyx.symm)]
    exact fun μ => (hy μ).trans_le hr
  contDiffOn_map := (a.contDiffOn_overlapMap b).mono fun _ hx =>
    ⟨a.cube_subset hr hx.1, image_mono (b.cube_subset hr) hx.2⟩
  point_eq x hx := (a.overlapMap_spec b
    ⟨a.cube_subset hr hx.1, image_mono (b.cube_subset hr) hx.2⟩).2

omit [IsManifold I ∞ M] in
/-- The closure of a cube inside the closed unit cube is compact. -/
theorem isCompact_closure_cube (r : ℝ) : IsCompact (closure (cube 3 r)) :=
  ((Metric.isBounded_closedBall (x := (0 : Coord 3)) (r := |r| * 3)).subset fun _ hx =>
    mem_closedBall_zero_iff.2 (norm_le_of_mem_cube hx)).isCompact_closure

/-- The overlap has compact closure in the overlap of the sources. -/
theorem exists_isCompact_overlap [T2Space M] (r : ℝ) (hr : r ≤ 1) :
    ∃ K, IsCompact K ∧ (a.overlap b r hr).set ⊆ K ∧ K ⊆ a.overlapDomain b := by
  have ha : closure (cube 3 r) ⊆ a.source :=
    (closure_mono (show cube 3 r ⊆ cube 3 1 from fun _ hx μ => (hx μ).trans_le hr)).trans a.closure_subset
  have hb : closure (cube 3 r) ⊆ b.source :=
    (closure_mono (show cube 3 r ⊆ cube 3 1 from fun _ hx μ => (hx μ).trans_le hr)).trans b.closure_subset
  refine ⟨closure (cube 3 r) ∩ a.point ⁻¹' (b.point '' closure (cube 3 r)), ?_,
    inter_subset_inter subset_closure (preimage_mono (image_mono subset_closure)),
    fun x hx => ⟨ha hx.1, image_mono hb hx.2⟩⟩
  exact (isCompact_closure_cube r).of_isClosed_subset
    ((a.continuousOn_point.mono ha).preimage_isClosed_of_isClosed isClosed_closure
      ((isCompact_closure_cube r).image_of_continuousOn (b.continuousOn_point.mono hb)).isClosed)
    inter_subset_left

end Patch

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Without singular set every point is the centre of a patch. -/
theorem exists_patch {A : BifoldAtlas 3 I M (∅ : Set M)} (p : M) :
    ∃ a : Patch A, a.point 0 = p := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨σ, -, -, -, W, hW, hinj, -⟩ := Marking.exists_injOn_chartSection i hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hW ((A.isOpen_domain i).mem_nhds hx))
  set c : ℝ := ε / 8 with hc
  have hc0 : 0 < c := by positivity
  set φ : Coord 3 → Coord 3 := fun z => x + c • z
  have hd : ∀ z, HasFDerivAt φ (c • ContinuousLinearMap.id ℝ (Coord 3)) z := fun z =>
    ((hasFDerivAt_id z).const_smul c).const_add x
  have hmem : ∀ z ∈ Metric.ball (0 : Coord 3) 4, φ z ∈ W ∩ A.domain i := fun z hz => hball (by
    rw [Metric.mem_ball, dist_eq_norm, show φ z - x = c • z by simp [φ], norm_smul,
      Real.norm_eq_abs, abs_of_pos hc0]
    nlinarith [mem_ball_zero_iff.1 hz, norm_nonneg z])
  refine ⟨{ index := i
            toFun := φ
            source := Metric.ball 0 4
            isOpen_source := Metric.isOpen_ball
            closure_subset := fun z hz => ?_
            contDiffOn_toFun := (show ContDiff ℝ ∞ φ from
              contDiff_const.add (contDiff_id.const_smul c)).contDiffOn
            mapsTo := fun z hz => Marking.isRegularPoint_of_mem_domain (hmem z hz).2
            bijective_fderiv := fun z _ => ?_
            injOn_chart := fun z hz z' hz' h => ?_ }, by simp [Patch.point, φ]⟩
  · have h : ‖z‖ ≤ |(1 : ℝ)| * 3 := by
      have hmono := closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (norm_le_of_mem_cube hy))
        Metric.isClosed_closedBall hz
      exact mem_closedBall_zero_iff.1 hmono
    rw [mem_ball_zero_iff]
    norm_num at h
    linarith
  · rw [(hd z).fderiv]
    exact ⟨fun v w h => (smul_right_injective (Coord 3) hc0.ne') h,
      fun v => ⟨c⁻¹ • v, by simp [smul_smul, hc0.ne']⟩⟩
  · have := hinj (hmem z hz).1 (hmem z' hz').1 h
    exact smul_right_injective (Coord 3) hc0.ne' (add_left_cancel this)

/-- **A closed manifold is covered by finitely many half cubes.** -/
theorem exists_finite_patches [CompactSpace M] (A : BifoldAtlas 3 I M (∅ : Set M)) :
    ∃ s : Finset (Patch A), ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2) := by
  choose a ha using fun p : M => exists_patch (A := A) p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (a p).point '' cube 3 (1 / 2))
    (fun p => (a p).isOpen_image (isOpen_cube _) ((a p).cube_subset (by norm_num)))
    fun p _ => mem_iUnion.2 ⟨p, 0, zero_mem_cube (by norm_num), ha p⟩
  classical
  refine ⟨t.image a, fun p => ?_⟩
  obtain ⟨q, hq, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  exact ⟨a q, Finset.mem_image_of_mem a hq, hp⟩

end GaugeAnalysis
