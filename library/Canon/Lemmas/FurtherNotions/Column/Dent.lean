/-
The region of a three-manifold with a dent under a disc of a column: a 2-handle attachment
homeomorphic to the manifold.
-/
import Canon.Lemmas.FurtherNotions.Column.Basic
import Canon.Lemmas.Skein.Relative.DentNhd

/-!
# The region with a dent under a disc of a column

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  The complement of the open disc times
`[0, 1]` and the closed disc times `[3/4, 1]` form the region `FurtherNotions.Column.dented Φ`: the
manifold `W` with a dent under the disc, in the bottom face of the column.  This file shows that the
closed disc times `[3/4, 1]` is a 2-handle attached along the circle at height `7/8`, with a small
neighbourhood at the heights above `5/8`, that the region is homeomorphic to `W`, and that framed
points on the circle below height `5/8` are framed points of the region.

## Main results

* `FurtherNotions.Column.IsColumn.isTwoHandleAttachment`: the handle attachment.
* `FurtherNotions.Column.IsColumn.isHandleNhd_collar`: the neighbourhood of the handle.
* `FurtherNotions.Column.IsColumn.nonempty_homeomorph`: the region with a dent is homeomorphic to `W`.
* `FurtherNotions.Column.IsColumn.isFramedPoints_dented`: framed points on the circle below height
  `5/8`.
-/

open Set Function Skein Skein.DiscHandle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

/-! ### The handle -/

section Handle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- The parametrisation of the handle over the disc of a column: the disc factor of the standard
handle `D² × [-1, 1]` is the disc of the plane, and the interval `[-1, 1]` goes affinely to the
heights `[3/4, 1]`. -/
def handleMap (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (p : EuclideanSpace ℝ (Fin 3)) :
    W :=
  Φ (discHandleMap id p)

/-- The circle of the disc at height `7/8`, along which the handle is attached. -/
def attachingCircle (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) : Set W :=
  Φ '' (Metric.sphere 0 1 ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8})

/-- The points over the disc of radius `4` at the heights above `5/8`. -/
def collar (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) : Set W :=
  Φ '' Dent.collar id

namespace IsColumn

/-- The map `FurtherNotions.Column.handleMap Φ` presents the closed disc times `[3/4, 1]` as a 2-handle
attached to the complement of the open disc times `[0, 1]`. -/
theorem isHandleParam [T2Space W] (hΦ : IsColumn I Φ) :
    IsHandleParam I (outer Φ) (handle Φ) (attachingCircle Φ) (handleMap Φ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isHandleParam_discHandleMap
    (Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)
      (M := EuclideanSpace ℝ (Fin 2)))
  simp only [image_id] at h4 h5 h6
  refine ⟨hΦ.contMDiff.comp_contMDiffOn h1, fun p hp => ?_,
    hΦ.injective.comp_injOn h3, ?_, ?_, ?_⟩
  · have h7 := mfderiv_comp_mfderivWithin p (hΦ.contMDiff.mdifferentiableAt (by simp))
      ((h1 p hp).mdifferentiableWithinAt (by simp)) (SlabBand.uniqueMDiffOn_solidCylinder p hp)
    have h8 := (hΦ.bijective_mfderiv (discHandleMap id p)).1.comp (h2 p hp)
    change Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (Φ ∘ discHandleMap id)
      standardHandle p)
    rw [h7]
    exact h8
  · rw [handle, h4, ← image_comp]
    rfl
  · rw [show handleMap Φ = Φ ∘ discHandleMap id from rfl, image_comp, ← h5,
      image_inter hΦ.injective, handle]
    ext x
    refine and_congr_right fun hx => ?_
    obtain ⟨p, hp, rfl⟩ := hx
    rw [apply_mem_outer_iff hΦ.injective, hΦ.injective.mem_set_image, mem_prod, mem_compl_iff,
      mem_ball_zero_iff, not_lt, and_iff_left (mem_univ _)]
  · rw [attachingCircle, h6, ← image_comp]
    rfl

/-- **The handle attachment of the dent.**  The region with a dent under the disc of a column is
obtained from the complement of the open disc times `[0, 1]` by attaching the closed disc times
`[3/4, 1]` as a 2-handle along the circle of the disc at height `7/8`. -/
theorem isTwoHandleAttachment [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ) :
    IsTwoHandleAttachment I (outer Φ) (handle Φ) (attachingCircle Φ) (dented Φ) :=
  ⟨⟨hΦ.finrank_eq, handleMap Φ, hΦ.isHandleParam⟩, rfl⟩

/-- The closure of the collar stays in the column. -/
theorem closure_collar_subset [T2Space W] (hΦ : IsColumn I Φ) :
    closure (collar Φ) ⊆ Φ '' closure (Dent.collar id) := by
  have hc : IsCompact (closure (Dent.collar (id : EuclideanSpace ℝ (Fin 2) → _))) :=
    (Dent.isHandleNhd_collar (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) finrank_euclideanSpace_fin
      (Manifold.IsSmoothEmbedding.id)).2.2.1
  exact closure_minimal (image_mono subset_closure)
    (hc.image hΦ.contMDiff.continuous).isClosed

/-- The closure of the collar stays at the heights from `5/8` on. -/
theorem height_of_mem_closure_collar [T2Space W] (hΦ : IsColumn I Φ) {x : W}
    (hx : x ∈ closure (collar Φ)) : x ∈ range Φ ∧ 5 / 8 ≤ height Φ x := by
  obtain ⟨p, hp, rfl⟩ := hΦ.closure_collar_subset hx
  rw [height_apply hΦ.injective]
  exact ⟨mem_range_self p, Dent.snd_of_mem_closure_collar hp⟩

/-- The collar is a small neighbourhood of the handle over the disc. -/
theorem isHandleNhd_collar [T2Space W] (hΦ : IsColumn I Φ) :
    IsHandleNhd I (handleMap Φ) (collar Φ) := by
  obtain ⟨h1, h2, h3, V, κ, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    Dent.isHandleNhd_collar (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) finrank_euclideanSpace_fin
      (Manifold.IsSmoothEmbedding.id)
  have hinv : ∀ p, invFun Φ (Φ p) = p := leftInverse_invFun hΦ.injective
  have himg : (κ ∘ invFun Φ) '' collar Φ = κ '' Dent.collar id := by
    rw [collar, ← image_comp]
    exact image_congr fun p _ => by simp only [comp_apply, hinv]
  refine ⟨hΦ.isOpenEmbedding.isOpenMap _ h1, ?_,
    (h3.image hΦ.contMDiff.continuous).of_isClosed_subset isClosed_closure
      hΦ.closure_collar_subset, Φ '' V, κ ∘ invFun Φ, hΦ.isOpenEmbedding.isOpenMap _ h4,
    hΦ.closure_collar_subset.trans (image_mono h5), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show handleMap Φ = Φ ∘ discHandleMap id from rfl, image_comp]
    exact image_mono h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    simp only [comp_apply, hinv] at h
    rw [h6 hp hq h]
  · rintro _ ⟨p, hp, rfl⟩
    have hκ : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ (invFun Φ (Φ p)) := by
      rw [hinv]
      exact (h7 p hp).contMDiffAt (h4.mem_nhds hp)
    exact (hκ.comp (Φ p) (hΦ.contMDiffAt_invFun _ (mem_range_self p))).contMDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    have hκ : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ p :=
      ((h7 p hp).contMDiffAt (h4.mem_nhds hp)).mdifferentiableAt (by simp)
    rw [mfderiv_comp_of_eq hκ
      ((hΦ.contMDiffAt_invFun _ (mem_range_self p)).mdifferentiableAt (by simp)) (hinv p)]
    have h12 := h8 p hp
    rw [← hinv p] at h12
    exact h12.comp (LeftInverse.injective (hΦ.mfderiv_mfderiv_invFun p))
  · intro p hp
    simp only [comp_apply, handleMap, hinv]
    exact h9 hp
  · rwa [himg]
  · rwa [himg]

end IsColumn

end Handle

/-! ### Filling the dent -/

section Fill

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

namespace IsColumn

/-- A continuous self-map of the plane times `[0, 1]` which moves no point over the complement of a
disc gives a continuous self-map of `W`, the identity outside the column. -/
theorem continuous_implant (hΦ : IsColumn I Φ)
    {h : EuclideanSpace ℝ (Fin 2) × unitInterval → EuclideanSpace ℝ (Fin 2) × unitInterval}
    (hh : Continuous h) {r : ℝ}
    (hid : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, p.1 ∉ id '' Metric.closedBall 0 r →
      h p = p) :
    Continuous (Manifold.implant Φ (invFun Φ) h) := by
  have hC : IsClosed (Φ '' (Metric.closedBall 0 r ×ˢ univ)) :=
    (((isCompact_closedBall _ _).prod isCompact_univ).image hΦ.contMDiff.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range Φ
  · refine ((hΦ.contMDiff.continuous.comp hh).continuousAt.comp
      (hΦ.contMDiffAt_invFun x hx).continuousAt).congr ?_
    filter_upwards [hΦ.isOpen_range.mem_nhds hx] with y hy
    exact (Manifold.implant_of_mem h hy).symm
  · refine continuousAt_id.congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun h1 => hx (image_subset_range _ _ h1)] with y hy
    refine (Manifold.implant_of_notMem_image (leftInverse_invFun hΦ.injective)
      (C := Metric.closedBall 0 r ×ˢ univ) (fun p hp => hid p ?_) hy).symm
    rw [image_id]
    exact fun h1 => hp ⟨h1, mem_univ _⟩

/-- **The region with a dent is the whole manifold.**  The region of `W` with a dent under the disc
of a column is homeomorphic to `W`: the dent is filled by the rescaling along the rays from the
point `(0, -1)` of the plane times the line. -/
theorem nonempty_homeomorph (hΦ : IsColumn I Φ) : Nonempty (dented Φ ≃ₜ W) := by
  have hinv : ∀ p, invFun Φ (Φ p) = p := leftInverse_invFun hΦ.injective
  have hid : Topology.IsOpenEmbedding (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    .id
  have hmem : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, Φ p ∈ dented Φ ↔
      p ∈ (id '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
        (id '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} := fun p => by
    rw [apply_mem_dented_iff hΦ.injective, Dent.mem_dent_iff,
      ← Dent.notMem_image_ball_iff injective_id]
    rfl
  have hdig : ∀ y, Manifold.implant Φ (invFun Φ) (Dent.digMap id) y ∈ dented Φ := fun y => by
    by_cases hy : y ∈ range Φ
    · obtain ⟨p, rfl⟩ := hy
      rw [Manifold.implant_apply hinv, hmem]
      exact Dent.digMap_mem injective_id p
    · rw [Manifold.implant_of_notMem _ hy]
      exact mem_dented_of_notMem_range hy
  exact ⟨{
    toFun := fun x => Manifold.implant Φ (invFun Φ) (Dent.fillMap id) x
    invFun := fun y => ⟨Manifold.implant Φ (invFun Φ) (Dent.digMap id) y, hdig y⟩
    left_inv := fun x => Subtype.ext (by
      obtain ⟨x, hx⟩ := x
      by_cases hy : x ∈ range Φ
      · obtain ⟨p, rfl⟩ := hy
        simp only [Manifold.implant_apply hinv]
        rw [Dent.digMap_fillMap injective_id ((hmem p).1 hx)]
      · simp only [Manifold.implant_of_notMem _ hy])
    right_inv := Manifold.implant_implant hinv (Dent.fillMap_digMap injective_id)
    continuous_toFun := (hΦ.continuous_implant (Dent.continuous_fillMap hid)
      fun p hp => Dent.fillMap_eq_self injective_id hp).comp continuous_subtype_val
    continuous_invFun := (hΦ.continuous_implant (Dent.continuous_digMap hid)
      fun p hp => Dent.digMap_eq_self injective_id hp).subtype_mk _ }⟩

/-! ### Framed points -/

omit [T2Space W] in
/-- The circle of the disc at a height below `3/4` lies on the boundary of the region with a dent:
its points are limits of points of the dent. -/
theorem mem_regionBoundary_dented (hΦ : IsColumn I Φ)
    {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : ‖p.1‖ = 1) (ht : (p.2 : ℝ) < 3 / 4) :
    Φ p ∈ regionBoundary I (dented Φ) := by
  refine Or.inl ⟨subset_closure ((apply_mem_dented_iff hΦ.injective).2 (Or.inl hp.ge)),
    fun hint => ?_⟩
  have hc : Continuous fun r : ℝ => Φ (r • p.1, p.2) :=
    hΦ.contMDiff.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  have h2 : Filter.Tendsto (fun r : ℝ => Φ (r • p.1, p.2)) (𝓝[<] 1) (𝓝 (Φ p)) := by
    have := hc.continuousAt (x := (1 : ℝ))
    rw [ContinuousAt, one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), Φ (r • p.1, p.2) ∈ dented Φ :=
    h2.eventually_mem (mem_interior_iff_mem_nhds.1 hint)
  have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), |r| < 1 := by
    have : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with r hr
    exact abs_lt.2 hr
  obtain ⟨r, hr, hr'⟩ := (h1.and h3).exists
  rw [apply_mem_dented_iff hΦ.injective, norm_smul, hp, mul_one, Real.norm_eq_abs] at hr
  rcases hr with hr | hr
  · exact absurd hr' (not_lt.2 hr)
  · exact absurd ht (not_lt.2 hr)

omit [T2Space W] in
/-- The boundary circle of the disc below height `5/8` lies on the boundary of the region with a
dent. -/
theorem lowCircle_subset_regionBoundary (hΦ : IsColumn I Φ) :
    lowCircle Φ ⊆ regionBoundary I (dented Φ) := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 : (p.2 : ℝ) < 5 / 8 := hp.2
  exact hΦ.mem_regionBoundary_dented (mem_sphere_zero_iff_norm.1 hp.1) (by linarith)

/-- **Framed points of the region with a dent.**  Framed points of the complement of the open disc
times `[0, 1]` which lie on the circle of the disc below height `5/8` are framed points of the
region with a dent. -/
theorem isFramedPoints_dented [IsManifold I ∞ W] (hΦ : IsColumn I Φ) {k : ℕ}
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ) :
    IsFramedPoints I (dented Φ) ξ :=
  ⟨hξ.1, hξ.2.1, hξ.2.2.1, fun i t ht => hΦ.lowCircle_subset_regionBoundary (hc i t ht)⟩

end IsColumn

end Fill

end FurtherNotions.Column
