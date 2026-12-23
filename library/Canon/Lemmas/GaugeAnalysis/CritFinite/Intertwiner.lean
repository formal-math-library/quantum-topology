/-
Bundles with close changes of frames on patches are isomorphic by the averaged intertwiner.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.PatchOverlap
import Canon.Lemmas.GaugeAnalysis.Marking.Isomorphism
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The averaged intertwiner

Let two bifold bundles have frames on finitely many patches that cover a closed manifold, and let
their changes of frames `g` and `g'` on the overlaps be close.  On each patch the average of the
`star g' * g` by a partition of unity is then near one, and its nearest rotation is an intertwiner
of the frames: it glues to an isomorphism of the bundles.  The average is a sum of products of the
changes of frames with fixed functions, which is what makes the bounds on it linear.

## Main definitions

* `GaugeAnalysis.nearestRotation`, `GaugeAnalysis.retractionRadius`.
* `GaugeAnalysis.Patch.frameChange`, `GaugeAnalysis.Patch.average`, `GaugeAnalysis.Patch.intertwiner`.

## Main results

* `GaugeAnalysis.exists_patchPartition`: the partition of unity.
* `GaugeAnalysis.exists_isBundleIso_intertwiner`: the intertwiner is an isomorphism of the bundles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The retraction onto the rotations, restricted to a ball about one. -/
theorem exists_nearestRotation : ∃ (r : End3 → End3) (ε : ℝ), 0 < ε ∧
    ContDiffOn ℝ ∞ r (ball 1 ε) ∧ (∀ X ∈ ball (1 : End3) ε, IsRotation (r X)) ∧ r 1 = 1 ∧
    ∀ R R', IsRotation R → IsRotation R' → ∀ X ∈ ball (1 : End3) ε,
      r (R * X * R') = R * r X * R' := by
  obtain ⟨N, r, ε, -, hε, hball, hs, hrot, hfix, hmul⟩ := exists_rotationRetraction
  have h1 : IsRotation (1 : End3) := ⟨by simp, det_one_end⟩
  refine ⟨r, ε, hε, hs.mono (hball 1 h1), fun X hX => hrot X (hball 1 h1 hX), hfix 1 h1,
    fun R R' hR hR' X hX => ?_⟩
  obtain ⟨hRX, heq, -, -⟩ := hmul R hR X (hball 1 h1 hX)
  rw [(hmul R' hR' _ hRX).2.2.2, heq]

/-- The rotation nearest to an endomorphism near a rotation. -/
def nearestRotation : End3 → End3 :=
  exists_nearestRotation.choose

/-- The radius about one of the endomorphisms that have a nearest rotation. -/
def retractionRadius : ℝ :=
  exists_nearestRotation.choose_spec.choose

/-- The radius is positive. -/
theorem retractionRadius_pos : 0 < retractionRadius :=
  exists_nearestRotation.choose_spec.choose_spec.1

/-- The nearest rotation depends smoothly on the endomorphism. -/
theorem contDiffOn_nearestRotation :
    ContDiffOn ℝ ∞ nearestRotation (ball 1 retractionRadius) :=
  exists_nearestRotation.choose_spec.choose_spec.2.1

/-- It is a rotation. -/
theorem isRotation_nearestRotation {X : End3} (hX : X ∈ ball (1 : End3) retractionRadius) :
    IsRotation (nearestRotation X) :=
  exists_nearestRotation.choose_spec.choose_spec.2.2.1 X hX

/-- It fixes one. -/
theorem nearestRotation_one : nearestRotation 1 = 1 :=
  exists_nearestRotation.choose_spec.choose_spec.2.2.2.1

/-- It commutes with multiplication by rotations on either side. -/
theorem nearestRotation_mul_mul {R R' X : End3} (hR : IsRotation R) (hR' : IsRotation R')
    (hX : X ∈ ball (1 : End3) retractionRadius) :
    nearestRotation (R * X * R') = R * nearestRotation X * R' :=
  exists_nearestRotation.choose_spec.choose_spec.2.2.2.2 R R' hR hR' X hX

/-- Cubes grow with their half-width. -/
theorem cube_mono {n : ℕ} {r r' : ℝ} (h : r ≤ r') : cube n r ⊆ cube n r' :=
  fun _ hx μ => (hx μ).trans_le h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P Q : BifoldBundle A}

/-- Frames on the patches of a family: smooth fields of rotations on the cubes. -/
def IsFrameField (s : Finset (Patch A)) (u : Patch A → Coord 3 → End3) : Prop :=
  ∀ b ∈ s, ContDiffOn ℝ ∞ (u b) (cube 3 1) ∧ ∀ x ∈ cube 3 1, IsRotation (u b x)

namespace Patch

variable (a b c : Patch A)

/-- The point of a patch under a point of the manifold. -/
def pointInv (p : M) : Coord 3 :=
  Function.invFunOn a.point a.source p

/-- The inverse undoes the map of the patch. -/
theorem pointInv_point {x : Coord 3} (hx : x ∈ a.source) : a.pointInv (a.point x) = x :=
  a.injOn_chart.leftInvOn_invFunOn hx

/-- The inverse lands over the point. -/
theorem point_pointInv {p : M} (hp : p ∈ a.point '' a.source) :
    a.pointInv p ∈ a.source ∧ a.point (a.pointInv p) = p :=
  Function.invFunOn_pos hp

/-- Over a point of a smaller cube the inverse lies in that cube. -/
theorem pointInv_mem {r : ℝ} (hr : r ≤ 1) {p : M} (hp : p ∈ a.point '' cube 3 r) :
    a.pointInv p ∈ cube 3 r := by
  obtain ⟨x, hx, rfl⟩ := hp
  rwa [a.pointInv_point (a.cube_subset hr hx)]

/-- The map of a patch to the manifold is smooth. -/
theorem contMDiffAt_point {x : Coord 3} (hx : x ∈ a.source) :
    ContMDiffAt 𝓘(ℝ, Coord 3) I ∞ a.point x :=
  (A.contMDiffAt_chart a.index _ (a.mapsTo hx).1 (a.mapsTo hx).2).comp x
    (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hx)).contMDiffAt

variable [IsManifold I ∞ M]

/-- The inverse of a patch is smooth. -/
theorem contMDiffOn_pointInv :
    ContMDiffOn I 𝓘(ℝ, Coord 3) ∞ a.pointInv (a.point '' a.source) := by
  rintro p ⟨x, hx, rfl⟩
  obtain ⟨V, τ, hV, hxV, -, himo, hτ, hτs⟩ := exists_chartInverse A (a.mapsTo hx)
  obtain ⟨W, g, hW, hxW, hg, hgx, hgW⟩ := a.exists_inverse hx
  have hmem : A.chart a.index '' V ∈ 𝓝 (a.point x) := himo.mem_nhds ⟨_, hxV, rfl⟩
  have hτx : τ (a.point x) = a.toFun x := hτ _ hxV
  have h1 : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ τ (a.point x) := hτs.contMDiffAt hmem
  have h2 : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ (g ∘ τ) (a.point x) :=
    (hτx.symm ▸ (hg.contDiffAt (hW.mem_nhds hxW)).contMDiffAt :
      ContMDiffAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ g (τ (a.point x))).comp _ h1
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hmem,
    h1.continuousAt.preimage_mem_nhds (hW.mem_nhds (show τ (a.point x) ∈ W by rwa [hτx]))]
    with q ⟨z, hz, hzq⟩ hqW
  subst hzq
  rw [mem_preimage, hτ z hz] at hqW
  rw [Function.comp_apply, hτ z hz]
  have he : a.point (g z) = A.chart a.index z := congrArg (A.chart a.index) (hgW z hqW).2
  exact he ▸ a.pointInv_point (hgW z hqW).1

/-- The section of the chart that a patch gives. -/
def section_ : Marking.ChartSection A where
  index := a.index
  baseSet := a.point '' a.source
  toFun p := a.toFun (a.pointInv p)
  isOpen_baseSet := a.isOpen_image a.isOpen_source subset_rfl
  mapsTo _ hp := (a.mapsTo (a.point_pointInv hp).1).1
  chart_toFun _ hp := (a.point_pointInv hp).2
  contMDiffOn_toFun := a.contDiffOn_toFun.contMDiffOn.comp a.contMDiffOn_pointInv
    fun _ hp => (a.point_pointInv hp).1

/-- The change of the frames `u` of the bundle from the patch `a` to the patch `b`. -/
def frameChange (P : BifoldBundle A) (u : Patch A → Coord 3 → End3) (x : Coord 3) : End3 :=
  (a.overlap b 1 le_rfl).change P (u a) (u b) x

/-- A point of a smaller overlap lies in the larger one. -/
theorem overlap_mono {r r' : ℝ} (hr : r ≤ r') (hr' : r' ≤ 1) :
    (a.overlap b r (hr.trans hr')).set ⊆ (a.overlap b r' hr').set :=
  inter_subset_inter (cube_mono hr) (preimage_mono (image_mono (cube_mono hr)))

/-- The changes of frames are rotations. -/
theorem isRotation_frameChange {s : Finset (Patch A)} (ha : a ∈ s) (hb : b ∈ s)
    {u : Patch A → Coord 3 → End3} (hu : IsFrameField s u) {x : Coord 3}
    (hx : x ∈ (a.overlap b 1 le_rfl).set) : IsRotation (a.frameChange b P u x) :=
  (a.overlap b 1 le_rfl).isRotation_change (hu a ha).2 (hu b hb).2 hx

/-- The cocycle law of the changes of frames. -/
theorem frameChange_comp {s : Finset (Patch A)} (hc : c ∈ s) {u : Patch A → Coord 3 → End3}
    (hu : IsFrameField s u) {x : Coord 3} (hxb : x ∈ (a.overlap b 1 le_rfl).set)
    (hxc : x ∈ (a.overlap c 1 le_rfl).set) :
    a.frameChange b P u x =
      c.frameChange b P u (c.pointInv (a.point x)) * a.frameChange c P u x := by
  set y := c.pointInv (a.point x)
  have hy : c.point y = a.point x := (a.overlap c 1 le_rfl).point_eq x hxc
  have hy1 : y ∈ cube 3 1 := (a.overlap c 1 le_rfl).mapsTo hxc
  have hz1 : b.pointInv (a.point x) ∈ cube 3 1 := (a.overlap b 1 le_rfl).mapsTo hxb
  have hz : b.point (b.pointInv (a.point x)) = a.point x :=
    (a.overlap b 1 le_rfl).point_eq x hxb
  have hT := P.transition_comp a.index c.index b.index (a.toFun x) (c.toFun y)
    (b.toFun (b.pointInv (a.point x))) (a.mapsTo (a.cube_subset le_rfl hxb.1))
    (c.mapsTo (c.cube_subset le_rfl hy1)) (b.mapsTo (b.cube_subset le_rfl hz1)) hy.symm
    (hy.trans hz.symm)
  show star (u b (b.pointInv (a.point x))) *
      P.transition a.index b.index (a.toFun x) (b.toFun (b.pointInv (a.point x))) * u a x =
    (star (u b (b.pointInv (c.point y))) *
      P.transition c.index b.index (c.toFun y) (b.toFun (b.pointInv (c.point y))) * u c y) *
    (star (u c y) * P.transition a.index c.index (a.toFun x) (c.toFun y) * u a x)
  rw [hy, ← hT]
  simp only [mul_assoc, ← mul_assoc (u c y) (star (u c y)),
    mul_star_of_isRotation ((hu c hc).2 y hy1), one_mul]

variable {s : Finset (Patch A)} (ρ : SmoothPartitionOfUnity s I M univ)
  {u w : Patch A → Coord 3 → End3}

/-- The average on the patch of the products of the changes of frames of the two bundles. -/
def average (P Q : BifoldBundle A) (u w : Patch A → Coord 3 → End3) (x : Coord 3) : End3 :=
  ∑ b : s, ρ b (a.point x) • (star (a.frameChange b Q w x) * a.frameChange b P u x)

/-- The nearest rotation to the average. -/
def intertwiner (P Q : BifoldBundle A) (u w : Patch A → Coord 3 → End3) (x : Coord 3) : End3 :=
  nearestRotation (a.average ρ P Q u w x)

omit [IsManifold I ∞ M] in
/-- The weights of a point add up to one. -/
theorem sum_weight (p : M) : ∑ b : s, ρ b p = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one (mem_univ p)

variable {ρ} (hρ : ρ.IsSubordinate fun b : s => b.1.point '' cube 3 (3 / 4))

include hρ

/-- Where a patch has weight, it overlaps. -/
theorem mem_overlap_of_mem_tsupport (b : s) {x : Coord 3} (hx : x ∈ cube 3 (3 / 4))
    (h : a.point x ∈ tsupport (ρ b)) :
    x ∈ (a.overlap b.1 (7 / 8) (by norm_num)).set :=
  ⟨cube_mono (by norm_num) hx, image_mono (cube_mono (by norm_num)) (hρ b h)⟩

/-- A patch with non-zero weight overlaps. -/
theorem mem_overlap_of_weight_ne_zero (b : s) {x : Coord 3} (hx : x ∈ cube 3 (3 / 4))
    (h : ρ b (a.point x) ≠ 0) : x ∈ (a.overlap b.1 (7 / 8) (by norm_num)).set :=
  a.mem_overlap_of_mem_tsupport hρ b hx (subset_tsupport _ h)

/-- The average less one, through the differences of the changes of frames. -/
theorem average_sub_one (ha : a ∈ s) (hw : IsFrameField s w) {x : Coord 3}
    (hx : x ∈ cube 3 (3 / 4)) :
    a.average ρ P Q u w x - 1 = ∑ b : s, ρ b (a.point x) •
      (star (a.frameChange b Q w x) * (a.frameChange b P u x - a.frameChange b Q w x)) := by
  have h1 : (1 : End3) = ∑ b : s, ρ b (a.point x) • (1 : End3) := by
    rw [← Finset.sum_smul, sum_weight, one_smul]
  rw [average, h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (ρ b (a.point x)) 0 with h | h
  · simp [h]
  rw [← smul_sub, mul_sub, (isRotation_frameChange (P := Q) a b.1 ha b.2 hw
    (a.overlap_mono b.1 (by norm_num) le_rfl (a.mem_overlap_of_weight_ne_zero hρ b hx h))).1]

/-- The average is as near one as the changes of frames are to each other. -/
theorem norm_average_sub_one_le (ha : a ∈ s) (hw : IsFrameField s w) {η : ℝ}
    (hclose : ∀ b ∈ s, ∀ x ∈ (a.overlap b (7 / 8) (by norm_num)).set,
      ‖a.frameChange b P u x - a.frameChange b Q w x‖ ≤ η)
    {x : Coord 3} (hx : x ∈ cube 3 (3 / 4)) : ‖a.average ρ P Q u w x - 1‖ ≤ η := by
  rw [a.average_sub_one hρ ha hw hx]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, sum_weight, one_mul] : ∑ b : s, ρ b (a.point x) * η = η))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg b _)]
  rcases eq_or_ne (ρ b (a.point x)) 0 with h | h
  · simp [h]
  have hov := a.mem_overlap_of_weight_ne_zero hρ b hx h
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg b _)
  rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (mem_unitary_of_isRotation
    (isRotation_frameChange a b.1 ha b.2 hw (a.overlap_mono b.1 (by norm_num) le_rfl hov))))]
  exact hclose b b.2 x hov

/-- The averages on two patches. -/
theorem average_change (hc : c ∈ s) (hu : IsFrameField s u) (hw : IsFrameField s w)
    {x : Coord 3} (hx : x ∈ cube 3 (3 / 4)) (hxc : a.point x ∈ c.point '' cube 3 (3 / 4)) :
    a.average ρ P Q u w x = star (a.frameChange c Q w x) *
      c.average ρ P Q u w (c.pointInv (a.point x)) * a.frameChange c P u x := by
  have hac : x ∈ (a.overlap c 1 le_rfl).set :=
    ⟨cube_mono (by norm_num) hx, image_mono (cube_mono (by norm_num)) hxc⟩
  have hpt : c.point (c.pointInv (a.point x)) = a.point x :=
    (c.point_pointInv (image_mono (c.cube_subset (by norm_num)) hxc)).2
  simp only [average, hpt, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (ρ b (a.point x)) 0 with h | h
  · simp [h]
  have hab := a.overlap_mono b.1 (by norm_num) le_rfl (a.mem_overlap_of_weight_ne_zero hρ b hx h)
  rw [a.frameChange_comp b.1 c hc hu hab hac, a.frameChange_comp b.1 c hc hw hab hac, star_mul]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- The average is smooth. -/
theorem contDiffOn_average (ha : a ∈ s) (hu : IsFrameField s u) (hw : IsFrameField s w) :
    ContDiffOn ℝ ∞ (a.average ρ P Q u w) (cube 3 (3 / 4)) := by
  refine ContDiffOn.sum fun b _ x hx => ContDiffAt.contDiffWithinAt ?_
  have hxs := a.cube_subset (by norm_num) hx
  by_cases h : a.point x ∈ tsupport (ρ b)
  · have hm := a.overlap_mono b.1 (by norm_num) le_rfl (a.mem_overlap_of_mem_tsupport hρ b hx h)
    have hρs : ContDiffAt ℝ ∞ (fun y => ρ b (a.point y)) x :=
      contMDiffAt_iff_contDiffAt.1 ((ρ b).contMDiff.contMDiffAt.comp x (a.contMDiffAt_point hxs))
    refine hρs.smul (ContDiffAt.mul ?_ ?_)
    · exact ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn
        ((a.overlap b.1 1 le_rfl).contDiffOn_change (P := Q) (hw a ha).1 (hw b b.2).1)).contDiffAt
          ((a.overlap b.1 1 le_rfl).isOpen_set.mem_nhds hm)
    · exact ((a.overlap b.1 1 le_rfl).contDiffOn_change (P := P) (hu a ha).1
        (hu b b.2).1).contDiffAt ((a.overlap b.1 1 le_rfl).isOpen_set.mem_nhds hm)
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : End3)) ?_
    filter_upwards [(a.contMDiffAt_point hxs).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

end Patch

/-- A finite family of patches whose cubes cover has a subordinate partition of unity. -/
theorem exists_patchPartition [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] (s : Finset (Patch A))
    (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) :
    ∃ ρ : SmoothPartitionOfUnity s I M univ,
      ρ.IsSubordinate fun b : s => b.1.point '' cube 3 (3 / 4) :=
  SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ _
    (fun b => b.1.isOpen_image (isOpen_cube _) (b.1.cube_subset (by norm_num)))
    fun p _ => by
      obtain ⟨a, ha, hp⟩ := hcov p
      exact mem_iUnion.2 ⟨⟨a, ha⟩, image_mono (cube_mono (by norm_num)) hp⟩

variable [IsManifold I ∞ M] {s : Finset (Patch A)} {ρ : SmoothPartitionOfUnity s I M univ}
  {u w : Patch A → Coord 3 → End3}

/-- **Close bundles are isomorphic.**  If the changes of frames of `P` and `Q` are nearer each
other than the radius of the retraction, the intertwiners glue to an isomorphism from `P` to `Q`,
whose components they are in the frames `u` and `w`. -/
theorem exists_isBundleIso_intertwiner [FiniteDimensional ℝ E]
    (hρ : ρ.IsSubordinate fun b : s => b.1.point '' cube 3 (3 / 4))
    (hu : IsFrameField s u) (hw : IsFrameField s w) {η : ℝ}
    (hηr : η < retractionRadius)
    (hclose : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ (a.overlap b (7 / 8) (by norm_num)).set,
      ‖a.frameChange b P u x - a.frameChange b Q w x‖ ≤ η) :
    ∃ τ, P.IsBundleIso Q τ ∧ ∀ a ∈ s, ∀ x ∈ cube 3 (3 / 4),
      star (w a x) * τ a.index (a.toFun x) * u a x = a.intertwiner ρ P Q u w x := by
  have hball : ∀ a ∈ s, ∀ x ∈ cube 3 (3 / 4),
      a.average ρ P Q u w x ∈ ball (1 : End3) retractionRadius := fun a ha x hx =>
    mem_ball_iff_norm.2 ((a.norm_average_sub_one_le hρ ha hw (hclose a ha) hx).trans_lt hηr)
  let V : s → Set M := fun a => a.1.point '' cube 3 (3 / 4)
  have hVs : ∀ a : s, V a ⊆ a.1.section_.baseSet := fun a =>
    image_mono (a.1.cube_subset (by norm_num))
  have hy : ∀ (a : s), ∀ p ∈ V a, a.1.pointInv p ∈ cube 3 (3 / 4) ∧
      a.1.pointInv p ∈ cube 3 1 ∧ a.1.point (a.1.pointInv p) = p := fun a p hp =>
    ⟨a.1.pointInv_mem (by norm_num) hp, cube_mono (by norm_num) (a.1.pointInv_mem (by norm_num) hp),
      (a.1.point_pointInv (hVs a hp)).2⟩
  let h : s → M → End3 := fun a p => w a (a.1.pointInv p) *
    a.1.intertwiner ρ P Q u w (a.1.pointInv p) * star (u a (a.1.pointInv p))
  have hrot : ∀ a : s, ∀ p ∈ V a, IsRotation (h a p) := fun a p hp => by
    obtain ⟨h1, h2, -⟩ := hy a p hp
    exact isRotation_mul (isRotation_mul ((hw a a.2).2 _ h2)
      (isRotation_nearestRotation (hball a a.2 _ h1))) (isRotation_star ((hu a a.2).2 _ h2))
  have hsm : ∀ a : s, ∀ p ∈ V a, ContMDiffAt I 𝓘(ℝ, End3) ∞ (h a) p := fun a p hp => by
    obtain ⟨h1, -, -⟩ := hy a p hp
    have hopen := isOpen_cube (n := 3) (3 / 4)
    have hg : ContDiffOn ℝ ∞ (fun x => w a x * a.1.intertwiner ρ P Q u w x * star (u a x))
        (cube 3 (3 / 4)) :=
      (((hw a a.2).1.mono (cube_mono (by norm_num))).mul (contDiffOn_nearestRotation.comp
        (a.1.contDiffOn_average hρ a.2 hu hw) fun x hx => hball a a.2 x hx)).mul
          ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn
            ((hu a a.2).1.mono (cube_mono (by norm_num))))
    exact (hg.contDiffAt (hopen.mem_nhds h1)).contMDiffAt.comp p (a.1.contMDiffOn_pointInv.contMDiffAt
      ((a.1.isOpen_image a.1.isOpen_source subset_rfl).mem_nhds (hVs a hp)))
  have hconj : ∀ a b : s, ∀ p ∈ V a, p ∈ V b →
      h a p * Marking.cocycle P a.1.section_ b.1.section_ p =
        Marking.cocycle Q a.1.section_ b.1.section_ p * h b p := by
    intro a b p hpa hpb
    obtain ⟨ha1, ha2, hap⟩ := hy a p hpa
    obtain ⟨hb1, hb2, hbp⟩ := hy b p hpb
    have hba : b.1.point (b.1.pointInv p) ∈ a.1.point '' cube 3 (3 / 4) := hbp.symm ▸ hpa
    have hov : b.1.pointInv p ∈ (b.1.overlap a.1 1 le_rfl).set :=
      ⟨hb2, image_mono (cube_mono (by norm_num)) hba⟩
    have e : b.1.intertwiner ρ P Q u w (b.1.pointInv p) =
        star (b.1.frameChange a Q w (b.1.pointInv p)) * a.1.intertwiner ρ P Q u w (a.1.pointInv p) *
          b.1.frameChange a P u (b.1.pointInv p) := by
      rw [Patch.intertwiner, b.1.average_change a.1 hρ a.2 hu hw hb1 hba, hbp,
        nearestRotation_mul_mul
          (isRotation_star (b.1.isRotation_frameChange a.1 b.2 a.2 hw hov))
          (b.1.isRotation_frameChange a.1 b.2 a.2 hu hov) (hball a a.2 _ ha1)]
      rfl
    have hF : ∀ (R : BifoldBundle A) (v : Patch A → Coord 3 → End3),
        b.1.frameChange a R v (b.1.pointInv p) = star (v a (a.1.pointInv p)) *
          Marking.cocycle R a.1.section_ b.1.section_ p * v b (b.1.pointInv p) := fun R v => by
      show star (v a (a.1.pointInv (b.1.point (b.1.pointInv p)))) *
        R.transition b.1.index a.1.index _ (a.1.toFun (a.1.pointInv (b.1.point (b.1.pointInv p)))) *
          _ = _
      rw [hbp]
      rfl
    have hwb := mul_star_of_isRotation ((hw b b.2).2 _ hb2)
    have hub := mul_star_of_isRotation ((hu b b.2).2 _ hb2)
    have hT := mul_star_of_isRotation (Marking.isRotation_cocycle (P := Q) (hVs a hpa) (hVs b hpb))
    show h a p * _ = _ * h b p
    simp only [h, e, hF, star_mul, star_star, mul_assoc, hub, mul_one]
    simp only [← mul_assoc (w b (b.1.pointInv p)) (star (w b (b.1.pointInv p))), hwb, one_mul,
      ← mul_assoc (Marking.cocycle Q a.1.section_ b.1.section_ p)
        (star (Marking.cocycle Q a.1.section_ b.1.section_ p)), hT]
  obtain ⟨τ, hτ, hτv⟩ := Marking.exists_isBundleIso_of_sections (P := P) (Q := Q)
    (fun a : s => a.1.section_) (V := V)
    (fun a => a.1.isOpen_image (isOpen_cube _) (a.1.cube_subset (by norm_num))) hVs
    (fun p => by
      obtain ⟨b, hb⟩ : ∃ b : s, ρ b p ≠ 0 := by
        by_contra hne
        push Not at hne
        have h1 := Patch.sum_weight ρ p
        simp [hne] at h1
      exact ⟨b, hρ b (subset_tsupport _ hb)⟩)
    h hrot hsm hconj
  refine ⟨τ, hτ, fun a ha x hx => ?_⟩
  have hx1 : x ∈ cube 3 1 := cube_mono (by norm_num) hx
  have := hτv ⟨a, ha⟩ (a.point x) ⟨x, hx, rfl⟩
  simp only [h, Patch.section_, a.pointInv_point (a.cube_subset le_rfl hx1)] at this
  rw [this]
  simp only [mul_assoc, ((hu a ha).2 x hx1).1, mul_one, ← mul_assoc (star (w a x)) (w a x),
    ((hw a ha).2 x hx1).1, one_mul]

end GaugeAnalysis

end
