import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified
import Canon.Lemmas.HigherFusion.Ribbon.Framings.WallExtension
import Canon.Lemmas.Topology.ClosedMapNormal

/-!
# Wall data of framings

A framing of the spaces of frames of a constructible bundle embeds the tangent spaces of the walls
into `ℝ³`.  The wall data that turn it into a solid framing are linear maps of the tangent spaces of
the manifolds that extend it, matrices that on the walls are the projections to the images of the
tangent spaces of the walls, and functions that vanish on the walls alone.  Wall data over a closed
set of parameters extend to all parameters.

## Main definitions

* `HigherFusion.WalledBundle.IsTotalMap A f`: functions on the unzips that are one function on the
  total space.
* `HigherFusion.WalledBundle.IsWallData φ A E S h`: wall data over the parameters in `A`.

## Main results

* `HigherFusion.WalledBundle.exists_isWallData`
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n} {i j : Fin (n + 1)} {A : Set P.Point}

/-- The total space of a constructible bundle is perfectly normal. -/
instance : PerfectlyNormalSpace B.TotalSpace := by
  have (j : Fin (n + 1)) : TopologicalSpace.MetrizableSpace (P.prod (cube j)).Point :=
    (Function.LeftInverse.isEmbedding (P.prod (cube j)).retract_vec
      (P.prod (cube j)).continuous_retract (P.prod (cube j)).continuous_vec).metrizableSpace
  let _ (j : Fin (n + 1)) := TopologicalSpace.metrizableSpaceMetric (B.unzip j).space
  let _ : MetricSpace (Σ j, (B.unzip j).space) := Metric.Sigma.metricSpace
  refine perfectlyNormalSpace_of_isClosedMap (f := fun z : Σ j, (B.unzip j).space => toTotal z.2)
    (continuous_sigma fun j => continuous_toTotal) (fun s hs => ?_)
    fun z => (exists_toTotal_eq z).elim fun j ⟨x, hx⟩ => ⟨⟨j, x⟩, hx⟩
  have e : (fun z : Σ j, (B.unzip j).space => toTotal z.2) '' s =
      ⋃ j, toTotal '' {x | ⟨j, x⟩ ∈ s} := by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨⟨j, x⟩, hx, rfl⟩
      exact mem_iUnion.2 ⟨j, x, hx, rfl⟩
    · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact ⟨⟨j, x⟩, hx, rfl⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun j => (B.isProperMap_toTotal j).isClosedMap _
    (hs.preimage continuous_sigmaMk)

/-- Continuity on a part of the total space can be tested on closed parts of the unzips. -/
theorem continuousOn_totalSpace {Y : Type*} [TopologicalSpace Y] {C : Set B.TotalSpace}
    {D : ∀ j, Set (B.unzip j).space} (hD : ∀ j, IsClosed (D j))
    (hC : ∀ z ∈ C, ∃ j, ∃ x ∈ D j, toTotal x = z) {f : B.TotalSpace → Y}
    (hf : ∀ j, ContinuousOn (fun x => f (toTotal x)) (D j)) : ContinuousOn f C := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  choose u hu e using fun j => continuousOn_iff_isClosed.1 (hf j) t ht
  refine ⟨⋃ j, toTotal '' (u j ∩ D j), isClosed_iUnion_of_finite fun j =>
    (B.isProperMap_toTotal j).isClosedMap _ ((hu j).inter (hD j)), Set.ext fun z =>
      and_congr_left fun hz => ⟨fun hz' => ?_, fun hz' => ?_⟩⟩
  · obtain ⟨j, x, hx, rfl⟩ := hC z hz
    exact mem_iUnion.2 ⟨j, x, (e j).le ⟨hz', hx⟩, rfl⟩
  · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hz'
    exact ((e j).ge hx).1

/-- Over the parameters in `A` the functions `f` on the unzips are one continuous function on the
total space. -/
structure IsTotalMap {Y : Type*} [TopologicalSpace Y] (A : Set P.Point)
    (f : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Y) : Prop where
  continuousOn : ∀ j, ContinuousOn (f j) {w ∈ (B.unzip j).space | w.2.1 ∈ A}
  link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A →
    w.2.2 ∈ face i j → f i (B.link i j h w, w.2.1, lower h w.2.2) = f j w

/-- A continuous function on the total space gives functions on the unzips. -/
theorem exists_isTotalMap {Y : Type*} [TopologicalSpace Y] [Zero Y] (F : C(B.TotalSpace, Y)) :
    ∃ f : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Y, IsTotalMap univ f ∧
      (∀ j, ∀ w ∉ (B.unzip j).space, f j w = 0) ∧
        ∀ j (x : (B.unzip j).space), f j x = F (toTotal x) := by
  classical
  let f (j : Fin (n + 1)) (w : (P.prod (cube j)).Points (B.unzip j).dim) : Y :=
    if hw : w ∈ (B.unzip j).space then F (toTotal ⟨w, hw⟩) else 0
  have hf (j) (x : (B.unzip j).space) : f j x = F (toTotal x) := dif_pos x.2
  refine ⟨f, ⟨fun j => ?_, fun i j h w hw _ hi => ?_⟩, fun j w hw => dif_neg hw, hf⟩
  · refine ContinuousOn.mono (continuousOn_iff_continuous_domRestrict.2 ?_) fun w hw => hw.1
    exact (F.continuous.comp continuous_toTotal).congr fun x => (hf j x).symm
  · rw [hf j ⟨w, hw⟩, ← toTotal_toUnzip ⟨h, hi⟩]
    exact hf i (B.toUnzip i j ⟨⟨w, hw⟩, h, hi⟩)

/-- Functions over a closed set of parameters and functions on the walls come from functions on the
total space. -/
theorem IsTotalMap.exists_continuousMap {Y : Type} [TopologicalSpace Y] [TietzeExtension.{0} Y]
    (hA : IsClosed A) {f g : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Y}
    (hf : IsTotalMap A f) (hg : ∀ j, ContinuousOn (g j) (B.unzip j).wall)
    (hgl : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (B.unzip j).wall, w.2.2 ∈ face i j →
      g i (B.link i j h w, w.2.1, lower h w.2.2) = g j w)
    (hfg : ∀ j, ∀ w ∈ (B.unzip j).wall, w.2.1 ∈ A → f j w = g j w) :
    ∃ F : C(B.TotalSpace, Y), (∀ j (x : (B.unzip j).space), x.1.2.1 ∈ A →
      F (toTotal x) = f j x) ∧ ∀ j (x : (B.unzip j).space), x.1 ∈ (B.unzip j).wall →
        F (toTotal x) = g j x := by
  classical
  let G (z : B.TotalSpace) : Y := if (base z).1 ∈ A then f z.1 z.2.1 else g z.1 z.2.1
  have hGf (j) (x : (B.unzip j).space) (hx : x.1.2.1 ∈ A) : G (toTotal x) = f j x := by
    obtain ⟨i, h, hm⟩ := exists_toUnzip x
    rw [toTotal_eq h hm]
    exact (if_pos hx).trans (hf.link i j h.1 x x.2 hx h.2)
  have hGg (j) (x : (B.unzip j).space) (hx : x.1 ∈ (B.unzip j).wall) : G (toTotal x) = g j x := by
    by_cases hxA : x.1.2.1 ∈ A
    · rw [hGf j x hxA, hfg j x hx hxA]
    · obtain ⟨i, h, hm⟩ := exists_toUnzip x
      rw [toTotal_eq h hm]
      exact (if_neg hxA).trans (hgl i j h.1 x hx h.2)
  have hD (j) : IsClosed {x : (B.unzip j).space | x.1.2.1 ∈ A} := hA.preimage (by fun_prop)
  have hW (j) : IsClosed {x : (B.unzip j).space | x.1 ∈ (B.unzip j).wall} :=
    (B.isManifold j).isClosed_wall (isClosed_overCube P j)
  have hc : IsClosed ({z : B.TotalSpace | (base z).1 ∈ A} ∪ B.walls) :=
    (hA.preimage (continuous_fst.comp continuous_base)).union B.isClosed_walls
  have hG : ContinuousOn G ({z : B.TotalSpace | (base z).1 ∈ A} ∪ B.walls) := by
    refine continuousOn_totalSpace (fun j => (hD j).union (hW j)) (fun z hz => ?_) fun j => ?_
    · exact ⟨z.1, ⟨z.2, z.2.2.1⟩, hz, toTotal_eq_totalPoint z.2.2.2⟩
    · refine ContinuousOn.union_of_isClosed ?_ ?_ (hD j) (hW j)
      · exact ((hf.continuousOn j).comp continuous_subtype_val.continuousOn
          fun x hx => ⟨x.2, hx⟩).congr fun x hx => hGf j x hx
      · exact ((hg j).comp continuous_subtype_val.continuousOn fun x hx => hx).congr
          fun x hx => hGg j x hx
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hc ⟨_, hG.domRestrict⟩
  have hF (z) (hz : z ∈ {z : B.TotalSpace | (base z).1 ∈ A} ∪ B.walls) : F z = G z :=
    DFunLike.congr_fun hF ⟨z, hz⟩
  refine ⟨F, fun j x hx => (hF _ (.inl ?_)).trans (hGf j x hx), fun j x hx =>
    (hF _ (.inr (toTotal_mem_walls hx))).trans (hGg j x hx)⟩
  exact (congrArg (fun b => b.1 ∈ A) (base_toTotal x)).mpr hx

/-- Over the parameters in `A` the linear maps `E` of the tangent spaces to `ℝ³` extend the framing
`φ` of the walls, the matrices `S` are on the walls the projections to the images of the tangent
spaces of the walls, and the functions `h` vanish on the walls alone. -/
structure IsWallData (φ : B.frames.Framing 3) (A : Set P.Point) (E : ∀ j : Fin (n + 1),
      (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ)
    (S : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → ℝ) : Prop where
  isWallExtensionAt : ∀ j, IsWallExtensionAt φ A E j
  isTotalMap_proj : IsTotalMap A S
  isTotalMap_dist : IsTotalMap A h
  isProjectionMatrix : ∀ j, ∀ w ∈ (B.unzip j).wall, w.2.1 ∈ A →
    IsProjectionMatrix ((fun v => E j (w, v)) '' (B.unzip j).tangent w) (S j w)
  nonneg : ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → 0 ≤ h j w
  eq_zero_iff : ∀ j, ∀ w ∈ (B.unzip j).space, w.2 ∈ overStratum P j → w.2.1 ∈ A →
    (h j w = 0 ↔ w ∈ (B.unzip j).wall)

variable {φ : B.frames.Framing 3} {E : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
  {S : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ}
  {h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → ℝ}

/-- The framing embeds the tangent spaces of the walls. -/
theorem IsWallExtensionAt.injOn_tangent (hE : ∀ i ≤ j, IsWallExtensionAt φ A E i)
    {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).wall) (hA : w.2.1 ∈ A) :
    InjOn (fun v => E j (w, v)) ((B.unzip j).tangent w) := by
  obtain ⟨m, x, rfl, hx⟩ := (B.isManifold j).exists_tangentFrame ((B.isManifold j).subset hw)
  obtain ⟨y, hy⟩ := exists_isImage_of_mem_wall x hw
  intro v hv v' hv' e
  obtain ⟨u, rfl⟩ := hx v hv
  obtain ⟨u', rfl⟩ := hx v' hv'
  refine congrArg _ ((φ.map m y).2 ?_)
  rw [map_of_isImage hE hw hA hy, map_of_isImage hE hw hA hy]
  exact congrArg _ e

/-- The projections to the images of the tangent spaces of the walls are continuous. -/
theorem IsWallExtensionAt.exists_wallProjection (hE : ∀ i ≤ j, IsWallExtensionAt φ univ E i) :
    ∃ π : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn π (B.unzip j).wall ∧ ∀ w ∈ (B.unzip j).wall,
        IsProjectionMatrix ((fun v => E j (w, v)) '' (B.unzip j).tangent w) (π w) := by
  have hW := B.isManifold j
  have ht {w} (hw : w ∈ (B.unzip j).wall) {v} (hv : v ∈ (B.unzip j).tangent w) :
      (w, v) ∈ (B.unzip j).tangents := ⟨hW.subset hw, tangentConeAt_mono (fun _ h => h.1) hv⟩
  -- the images of frames of the walls
  let V (K : Matrix (Fin (B.unzip j).dim) (Fin 2) ℝ)
      (w : (P.prod (cube j)).Points (B.unzip j).dim) : Matrix (Fin 3) (Fin 2) ℝ :=
    .of fun a k => E j (w, K *ᵥ Pi.single k 1) a
  have hV {K} {w} (hw : w ∈ (B.unzip j).wall) (hK : Function.Injective (K *ᵥ ·) ∧
      range (K *ᵥ ·) = (B.unzip j).tangent w) : Function.Injective (V K w *ᵥ ·) ∧
        range (V K w *ᵥ ·) = (fun v => E j (w, v)) '' (B.unzip j).tangent w := by
    obtain ⟨M, hM⟩ := (hE j le_rfl).exists_matrix w (mem_univ _)
    have hr (u) : K *ᵥ u ∈ (B.unzip j).tangent w := hK.2.le ⟨u, rfl⟩
    have e : V K w = M * K := by
      ext a k
      refine (congrFun (hM _ (ht hw (hr _))) a).trans ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    have e : (V K w *ᵥ ·) = fun u => E j (w, K *ᵥ u) := funext fun u => by
      rw [e, ← Matrix.mulVec_mulVec, hM _ (ht hw (hr u))]
    rw [e, ← hK.2, ← range_comp]
    exact ⟨fun u u' h => hK.1 (injOn_tangent hE hw (mem_univ _) (hr u) (hr u') h), rfl⟩
  have hex (w : (P.prod (cube j)).Points (B.unzip j).dim) : ∃ π : Matrix (Fin 3) (Fin 3) ℝ,
      w ∈ (B.unzip j).wall →
        IsProjectionMatrix ((fun v => E j (w, v)) '' (B.unzip j).tangent w) π := by
    by_cases hw : w ∈ (B.unzip j).wall
    · obtain ⟨K, -, hK⟩ := hW.exists_wallMatrix hw
      obtain ⟨hi, hr⟩ := hV hw (hK.self_of_nhdsWithin hw)
      exact ⟨_, fun _ => hr ▸ (isProjectionMatrix_range hi).2⟩
    · exact ⟨0, (absurd · hw)⟩
  choose π hπ using hex
  refine ⟨π, fun w hw => ?_, hπ⟩
  obtain ⟨K, hKc, hK⟩ := hW.exists_wallMatrix hw
  obtain ⟨N, hN, hNK⟩ := eventually_iff_exists_mem.1 (hK.and eventually_mem_nhdsWithin)
  have hwN : w ∈ N := mem_of_mem_nhdsWithin hw hN
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hN
  have hc : ContinuousWithinAt (fun z => V (K z) z) N w := by
    refine continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun k =>
      (continuous_apply a).continuousAt.comp_continuousWithinAt ?_
    refine ((hE j le_rfl).continuousOn _ ⟨ht hw ((hNK w hwN).1.2.le ⟨_, rfl⟩), mem_univ _⟩).comp
      (f := fun z => (z, K z *ᵥ Pi.single k 1)) (continuousWithinAt_id.prodMk ?_)
        fun z hz => ⟨ht (hNK z hz).2 ((hNK z hz).1.2.le ⟨_, rfl⟩), mem_univ _⟩
    exact (continuous_id.matrix_mulVec continuous_const).continuousAt.comp_continuousWithinAt
      hKc.continuousWithinAt
  have hm {a b c : ℕ} : Continuous fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
  refine (hm.continuousAt.comp_continuousWithinAt (hc.prodMk (continuousWithinAt_leftInverse hc
    (hV hw (hNK w hwN).1).1))).congr_of_mem (fun z hz => ?_) hwN
  obtain ⟨hi, hr⟩ := hV (hNK z hz).2 (hNK z hz).1
  rw [(hπ z (hNK z hz).2).unique (hr ▸ (isProjectionMatrix_range hi).2)]
  simp only [Function.comp_apply, Matrix.mul_assoc]

/-- **Wall data extend from a closed set of parameters.** -/
theorem exists_isWallData (hA : IsClosed A) (H : IsWallData φ A E S h) :
    ∃ E' S' h', IsWallData φ univ E' S' h' ∧ (∀ j, (B.unzip j).IsTangentMap (E' j)) ∧
      (∀ j, ∀ w ∉ (B.unzip j).space, S' j w = 0 ∧ h' j w = 0) ∧
        (∀ j, ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A → E' j x = E j x) ∧
          ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → S' j w = S j w ∧ h' j w = h j w := by
  obtain ⟨E₀, hE₀, hEE₀⟩ := exists_isWallExtensionAt hA H.isWallExtensionAt
  let E' (j) := (B.unzip j).tangents.indicator (E₀ j)
  have e (j) : ∀ x ∈ (B.unzip j).tangents, E' j x = E₀ j x := fun x hx => indicator_of_mem hx _
  have hE' (j) : IsWallExtensionAt φ univ E' j := (hE₀ j).congr fun i _ x hx _ => e i x hx
  have hEE' (j) : ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A → E' j x = E j x :=
    fun x hx hA => (e j x hx).trans (hEE₀ j x hx hA)
  have ht {j} {w} (hw : w ∈ (B.unzip j).wall) {v} (hv : v ∈ (B.unzip j).tangent w) :
      (w, v) ∈ (B.unzip j).tangents :=
    ⟨(B.isManifold j).subset hw, tangentConeAt_mono (fun _ h => h.1) hv⟩
  -- the projections on the walls
  choose π hπ hπE using fun j => IsWallExtensionAt.exists_wallProjection (j := j) fun i _ => hE' i
  have hlink (i j) (h : i ≤ j) : ∀ w ∈ (B.unzip j).wall, w.2.2 ∈ face i j →
      π i (B.link i j h w, w.2.1, lower h w.2.2) = π j w := fun w hw hi => by
    obtain ⟨L, hL, hs⟩ := (B.isLinkMap i j h).submersion w ((B.isManifold j).subset hw) hi
    have hm := ((B.isLinkMap i j h).injOn_wall (B.isManifold j) (B.isManifold i) hw hi hL).1
    refine (hπE i _ ((B.isLinkMap i j h).mapsTo_wall w hw hi)).unique ?_
    rw [hs.antisymm hm.image_subset, image_image]
    refine (congrArg (IsProjectionMatrix · _) (image_congr fun v hv => ?_)).mp (hπE j w hw)
    exact (hE' j).link i h (w, v) (ht hw hv) (mem_univ _) hi L hL
  have hSπ (j) : ∀ w ∈ (B.unzip j).wall, w.2.1 ∈ A → S j w = π j w := fun w hw hA =>
    (H.isProjectionMatrix j w hw hA).unique ((congrArg (IsProjectionMatrix · _)
      (image_congr fun v hv => hEE' j _ (ht hw hv) hA)).mp (hπE j w hw))
  have := TietzeExtension.of_tvs.{0} ℝ (E := Matrix (Fin 3) (Fin 3) ℝ)
  obtain ⟨F, hF, hFπ⟩ := H.isTotalMap_proj.exists_continuousMap hA hπ hlink hSπ
  obtain ⟨S', hS', hS'0, hS'F⟩ := exists_isTotalMap F
  -- the functions that vanish on the walls
  have hh (j) : ∀ w ∈ (B.unzip j).wall, w.2.1 ∈ A → h j w = 0 := fun w hw hA => by
    have hw' := (B.isManifold j).subset hw
    obtain ⟨i, hi, hm⟩ := exists_toUnzip ⟨w, hw'⟩
    rw [← H.isTotalMap_dist.link i j hi.1 w hw' hA hi.2]
    exact (H.eq_zero_iff i _ ((B.isLinkMap i j hi.1).mapsTo w hw' hi.2) hm hA).2
      ((B.isLinkMap i j hi.1).mapsTo_wall w hw hi.2)
  obtain ⟨G, hG, hG0⟩ := H.isTotalMap_dist.exists_continuousMap hA (g := fun _ _ => 0)
    (fun _ => continuousOn_const) (fun _ _ _ _ _ _ => rfl) hh
  obtain ⟨f, hf, hf'⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance
    _ ((hA.preimage (continuous_fst.comp continuous_base)).union B.isClosed_walls)
  obtain ⟨h', hh', hh'0, hh'F⟩ := exists_isTotalMap
    (⟨fun z => |G z| + f z, by fun_prop⟩ : C(B.TotalSpace, ℝ))
  have hf (z) : f z = 0 ↔ (base z).1 ∈ A ∨ z ∈ B.walls := Set.ext_iff.1 hf.symm z
  have hb {j} (x : (B.unzip j).space) : (base (toTotal x)).1 = x.1.2.1 :=
    congrArg Prod.fst (base_toTotal x)
  refine ⟨E', S', h', ⟨hE', hS', hh', fun j w hw _ => ?_, fun j w hw _ => ?_,
    fun j w hw ho _ => ?_⟩, fun j => ⟨fun x hx => indicator_of_notMem hx _,
      (hE' j).continuousOn.mono fun x hx => ⟨hx, mem_univ _⟩,
        fun w => (hE' j).exists_matrix w (mem_univ _)⟩, fun j w hw => ⟨hS'0 j w hw, hh'0 j w hw⟩,
          hEE', fun j w hw hA => ⟨(hS'F j ⟨w, hw⟩).trans (hF j ⟨w, hw⟩ hA), ?_⟩⟩
  · exact ((hS'F j ⟨w, (B.isManifold j).subset hw⟩).trans (hFπ j _ hw)) ▸ hπE j w hw
  · exact (hh'F j ⟨w, hw⟩).ge.trans' (add_nonneg (abs_nonneg _) (hf' _).1)
  · have h1 : toTotal ⟨w, hw⟩ ∈ B.walls ↔ w ∈ (B.unzip j).wall := by
      rw [toTotal_eq_totalPoint (x := ⟨w, hw⟩) ho]
      rfl
    rw [hh'F j ⟨w, hw⟩]
    change |G _| + f _ = 0 ↔ _
    rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (hf' _).1, abs_eq_zero, hf, hb, h1]
    exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun hA => (H.eq_zero_iff j w hw ho hA).1
      ((hG j ⟨w, hw⟩ hA).symm.trans h1)) id, fun h => ⟨hG0 j ⟨w, hw⟩ h, .inr h⟩⟩
  · rw [hh'F j ⟨w, hw⟩]
    change |G _| + f _ = _
    rw [(hf _).2 (.inl ((hb ⟨w, hw⟩).symm ▸ hA)), add_zero, hG j ⟨w, hw⟩ hA,
      abs_of_nonneg (H.nonneg j w hw hA)]

end WalledBundle

end HigherFusion

end
