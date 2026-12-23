/-
Columns in a three-manifold: the plane times the unit interval, embedded as an open set.
-/
import Canon.Lemmas.Manifold.ChartImplant
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.UnitInterval

/-!
# Columns in a three-manifold

A *column* in a three-manifold `W` is a smooth chart `Φ : plane × [0, 1] → W`: an injective smooth
map with open image and smooth inverse.  In an `I`-bundle over a surface the part over an embedded
plane is a column.  This file provides the coordinates of a column, the regions over a disc of the
plane, and the self-maps of `W` which move the plane of a column at every height and fix the
other points.

## Main definitions

* `FurtherNotions.Column.IsColumn I Φ`: `Φ` is a column in `W`.
* `FurtherNotions.Column.shadow Φ`, `FurtherNotions.Column.height Φ`: the coordinates of the points of the
  column.
* `FurtherNotions.Column.outer Φ`: the complement of the open disc times `[0, 1]`;
  `FurtherNotions.Column.handle Φ`: the closed disc times `[3/4, 1]`;
  `FurtherNotions.Column.dented Φ`: their union;
  `FurtherNotions.Column.cocore Φ w`: the segment `{w} × [3/4, 1]`, a cocore of the handle;
  `FurtherNotions.Column.line Φ w`: the vertical line over `w`;
  `FurtherNotions.Column.lowCircle Φ`: the boundary circle of the disc below height `5/8`.
* `FurtherNotions.Column.planeLift Φ G`: the self-map `Φ (z, t) ↦ Φ (G (z, t), t)` of `W`.

## Main results

* `FurtherNotions.Column.IsColumn.contMDiff_planeLift`: smoothness of the lifted maps in a parameter
  and the point.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

/-! ### Columns -/

section Basic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A **column** in a three-manifold `W` with boundary: an injective smooth map `Φ` of the plane
times the unit interval to `W`, with open image and with a smooth inverse on its image. Both faces of
the column lie in the boundary of `W`, so that a manifold without boundary has none. -/
structure IsColumn (I : ModelWithCorners ℝ E H) (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) :
    Prop where
  /-- A column is injective. -/
  injective : Injective Φ
  /-- The image of a column is open. -/
  isOpen_range : IsOpen (range Φ)
  /-- A column is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) I ∞ Φ
  /-- The inverse of a column is smooth at the points of the column. -/
  contMDiffAt_invFun : ∀ x ∈ range Φ,
    ContMDiffAt I (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞ (invFun Φ) x

end Basic

/-! ### The coordinates of a column -/

section Coordinates

variable {W : Type*}

/-- The point of the plane under a point of the column. -/
def shadow (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (x : W) : EuclideanSpace ℝ (Fin 2) :=
  (invFun Φ x).1

/-- The height of a point of the column. -/
def height (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (x : W) : ℝ :=
  (invFun Φ x).2

variable {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- The point of the plane under `Φ p` is the first coordinate of `p`. -/
theorem shadow_apply (hΦ : Injective Φ) (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    shadow Φ (Φ p) = p.1 := by
  rw [shadow, leftInverse_invFun hΦ p]

/-- The height of `Φ p` is the second coordinate of `p`. -/
theorem height_apply (hΦ : Injective Φ) (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    height Φ (Φ p) = p.2 := by
  rw [height, leftInverse_invFun hΦ p]

/-- A point of the column is determined by the point of the plane under it and its height. -/
theorem eq_apply (hΦ : Injective Φ) {x : W} (hx : x ∈ range Φ) {v : EuclideanSpace ℝ (Fin 2)}
    {t : unitInterval} (hv : shadow Φ x = v) (ht : height Φ x = t) : x = Φ (v, t) := by
  obtain ⟨p, rfl⟩ := hx
  rw [shadow_apply hΦ] at hv
  rw [height_apply hΦ] at ht
  rw [← hv, ← Subtype.ext ht]

/-! ### The regions over the disc -/

/-- The complement of the open unit disc times `[0, 1]`. -/
def outer (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) : Set W :=
  (Φ '' (Metric.ball 0 1 ×ˢ univ))ᶜ

/-- The closed unit disc times `[3/4, 1]`. -/
def handle (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) : Set W :=
  Φ '' (Metric.closedBall 0 1 ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})

/-- The region with a dent under the disc: the complement of the open disc times `[0, 1]` with
the handle, the closed disc times `[3/4, 1]`. -/
def dented (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) : Set W :=
  outer Φ ∪ handle Φ

/-- The cocore of the handle over the point `w` of the disc: the segment `{w} × [3/4, 1]`. -/
def cocore (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (w : EuclideanSpace ℝ (Fin 2)) :
    Set W :=
  Φ '' ({w} ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})

/-- The vertical line of the column over the point `w` of the plane. -/
def line (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (w : EuclideanSpace ℝ (Fin 2)) :
    Set W :=
  Φ '' ({w} ×ˢ univ)

/-- The boundary circle of the disc at the heights below `5/8`. -/
def lowCircle (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) : Set W :=
  Φ '' (Metric.sphere 0 1 ×ˢ {t : unitInterval | (t : ℝ) < 5 / 8})

/-- A point of the column lies outside the open disc times `[0, 1]` exactly when its first
coordinate does not lie in the open disc. -/
theorem apply_mem_outer_iff (hΦ : Injective Φ) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} :
    Φ p ∈ outer Φ ↔ 1 ≤ ‖p.1‖ := by
  rw [outer, mem_compl_iff, hΦ.mem_set_image, mem_prod, mem_ball_zero_iff,
    and_iff_left (mem_univ _), not_lt]

/-- The points outside the column lie outside the open disc times `[0, 1]`. -/
theorem mem_outer_of_notMem_range {x : W} (hx : x ∉ range Φ) : x ∈ outer Φ :=
  fun h => hx (image_subset_range _ _ h)

/-- The points of the column in the handle. -/
theorem apply_mem_handle_iff (hΦ : Injective Φ) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} :
    Φ p ∈ handle Φ ↔ ‖p.1‖ ≤ 1 ∧ 3 / 4 ≤ (p.2 : ℝ) := by
  rw [handle, hΦ.mem_set_image, mem_prod, mem_closedBall_zero_iff, mem_ofPred_eq]

/-- The points of the column in the region with a dent: those over the complement of the open
disc and those at height at least `3/4`. -/
theorem apply_mem_dented_iff (hΦ : Injective Φ) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} :
    Φ p ∈ dented Φ ↔ 1 ≤ ‖p.1‖ ∨ 3 / 4 ≤ (p.2 : ℝ) := by
  rw [dented, mem_union, apply_mem_outer_iff hΦ, apply_mem_handle_iff hΦ]
  constructor
  · exact Or.imp_right And.right
  · rintro (h | h)
    · exact Or.inl h
    · exact (le_total 1 ‖p.1‖).imp_right fun h1 => ⟨h1, h⟩

/-- The points outside the column lie in the region with a dent. -/
theorem mem_dented_of_notMem_range {x : W} (hx : x ∉ range Φ) : x ∈ dented Φ :=
  Or.inl (mem_outer_of_notMem_range hx)

/-- The points of the column on the cocore over `w`. -/
theorem apply_mem_cocore_iff (hΦ : Injective Φ) {p : EuclideanSpace ℝ (Fin 2) × unitInterval}
    {w : EuclideanSpace ℝ (Fin 2)} : Φ p ∈ cocore Φ w ↔ p.1 = w ∧ 3 / 4 ≤ (p.2 : ℝ) := by
  rw [cocore, hΦ.mem_set_image, mem_prod, mem_singleton_iff, mem_ofPred_eq]

/-- The complement of the open disc times `[0, 1]` does not meet the cocores over the points of
the open disc. -/
theorem disjoint_outer_cocore {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1) :
    Disjoint (outer Φ) (cocore Φ w) :=
  disjoint_left.2 fun _ hx hc => hx (image_mono (prod_mono
    (singleton_subset_iff.2 (mem_ball_zero_iff.2 hw)) (subset_univ _)) hc)

/-- A cocore is a part of a vertical line. -/
theorem cocore_subset_line (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    (w : EuclideanSpace ℝ (Fin 2)) : cocore Φ w ⊆ line Φ w :=
  image_mono (prod_mono subset_rfl (subset_univ _))

/-- The vertical lines lie in the column. -/
theorem line_subset_range (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    (w : EuclideanSpace ℝ (Fin 2)) : line Φ w ⊆ range Φ :=
  image_subset_range _ _

/-- The point of the plane under a point of the vertical line over `w` is `w`. -/
theorem shadow_of_mem_line (hΦ : Injective Φ) {w : EuclideanSpace ℝ (Fin 2)} {x : W}
    (hx : x ∈ line Φ w) : shadow Φ x = w := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [shadow_apply hΦ]
  exact hp.1

/-- The points of the boundary circle of the disc below height `5/8` have a height below `5/8`. -/
theorem height_lt_of_mem_lowCircle (hΦ : Injective Φ) {x : W} (hx : x ∈ lowCircle Φ) :
    height Φ x < 5 / 8 := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [height_apply hΦ]
  exact hp.2

/-- The boundary circle of the disc lies in the complement of the open disc times `[0, 1]`. -/
theorem lowCircle_subset_outer (hΦ : Injective Φ) : lowCircle Φ ⊆ outer Φ := by
  rintro _ ⟨p, hp, rfl⟩
  exact (apply_mem_outer_iff hΦ).2 (mem_sphere_zero_iff_norm.1 hp.1).ge

/-- The boundary circle of the disc below height `5/8` does not meet the cocores. -/
theorem disjoint_lowCircle_cocore (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (lowCircle Φ) (cocore Φ w) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hmem
  have h1 : (p.2 : ℝ) < 5 / 8 := hp.2
  linarith [((apply_mem_cocore_iff hΦ).1 hmem).2]

/-! ### Maps which preserve the heights -/

/-- The self-map of `W` which sends the point `Φ (z, t)` of the column to `Φ (G (z, t), t)` and
fixes the other points. -/
def planeLift (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) (x : W) : W :=
  Manifold.implant Φ (invFun Φ) (fun q => (G (q.1, (q.2 : ℝ)), q.2)) x

/-- The lifted map on the column. -/
theorem planeLift_apply (hΦ : Injective Φ)
    (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    planeLift Φ G (Φ p) = Φ (G (p.1, (p.2 : ℝ)), p.2) := by
  rw [planeLift, Manifold.implant_apply (leftInverse_invFun hΦ)]

/-- The lifted map fixes the points outside the column. -/
theorem planeLift_of_notMem (G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)) {x : W}
    (hx : x ∉ range Φ) : planeLift Φ G x = x :=
  Manifold.implant_of_notMem _ hx

/-- The lifted map fixes the points `Φ (z, t)` of the column with `G (z, t) = z`. -/
theorem planeLift_eq_self (hΦ : Injective Φ)
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} {x : W}
    (h : G (shadow Φ x, height Φ x) = shadow Φ x) : planeLift Φ G x = x := by
  by_cases hx : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hx
    rw [shadow_apply hΦ, height_apply hΦ] at h
    rw [planeLift_apply hΦ, h]
  · exact planeLift_of_notMem _ hx

/-- The lift of the first projection is the identity. -/
theorem planeLift_fst (hΦ : Injective Φ) (x : W) : planeLift Φ Prod.fst x = x :=
  planeLift_eq_self hΦ rfl

/-- If `G' (·, t)` is a right inverse of `G (·, t)` at every height `t`, the lift of `G'` is a
right inverse of the lift of `G`. -/
theorem planeLift_planeLift (hΦ : Injective Φ)
    {G G' : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, G (G' p, p.2) = p.1) (x : W) :
    planeLift Φ G (planeLift Φ G' x) = x :=
  Manifold.implant_implant (leftInverse_invFun hΦ) (fun q => by rw [h (q.1, (q.2 : ℝ))]) x

end Coordinates

/-! ### Smoothness -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

namespace IsColumn

/-- A column is an open embedding. -/
theorem isOpenEmbedding (hΦ : IsColumn I Φ) : Topology.IsOpenEmbedding Φ := by
  refine .of_continuous_injective_isOpenMap hΦ.contMDiff.continuous hΦ.injective fun s hs => ?_
  have h1 : Φ '' s = range Φ ∩ invFun Φ ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, by rwa [mem_preimage, leftInverse_invFun hΦ.injective p]⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      rw [mem_preimage, leftInverse_invFun hΦ.injective p] at hp
      exact mem_image_of_mem Φ hp
  rw [h1]
  exact ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hΦ.contMDiffAt_invFun x hx).continuousAt.continuousWithinAt) hΦ.isOpen_range hs

/-- The points of the column above the height `3/4` are interior points of the region with a
dent. -/
theorem apply_mem_interior_dented (hΦ : IsColumn I Φ)
    {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : 3 / 4 < (p.2 : ℝ)) :
    Φ p ∈ interior (dented Φ) := by
  have hopen : IsOpen (Φ '' (univ ×ˢ {t : unitInterval | 3 / 4 < (t : ℝ)})) :=
    hΦ.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val))
  refine interior_maximal ?_ hopen (mem_image_of_mem Φ (mk_mem_prod (mem_univ _) hp))
  rintro _ ⟨q, hq, rfl⟩
  exact (apply_mem_dented_iff hΦ.injective).2 (Or.inr (le_of_lt hq.2))

/-- The point of the plane under a point of the column depends smoothly on the point. -/
theorem contMDiffAt_shadow (hΦ : IsColumn I Φ) {x : W} (hx : x ∈ range Φ) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (shadow Φ) x :=
  contMDiffAt_fst.comp x (hΦ.contMDiffAt_invFun x hx)

/-- The point of the plane under a moving point of the column depends smoothly on the parameter when
the moving point does. -/
theorem contDiffAt_shadow (hΦ : IsColumn I Φ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : P → W} {s : P} (hγ : ContMDiffAt 𝓘(ℝ, P) I ∞ γ s) (hs : γ s ∈ range Φ) :
    ContDiffAt ℝ ∞ (fun s => shadow Φ (γ s)) s :=
  contMDiffAt_iff_contDiffAt.1 ((hΦ.contMDiffAt_shadow hs).comp s hγ)

/-- The height of a point of the column depends smoothly on the point. -/
theorem contMDiffAt_height (hΦ : IsColumn I Φ) {x : W} (hx : x ∈ range Φ) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (height Φ) x :=
  contMDiff_subtypeVal_Icc.contMDiffAt.comp x
    (contMDiffAt_snd.comp x (hΦ.contMDiffAt_invFun x hx))

/-- The height of a moving point of the column depends smoothly on the parameter when the moving
point does. -/
theorem contDiffAt_height (hΦ : IsColumn I Φ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : P → W} {s : P} (hγ : ContMDiffAt 𝓘(ℝ, P) I ∞ γ s) (hs : γ s ∈ range Φ) :
    ContDiffAt ℝ ∞ (fun s => height Φ (γ s)) s :=
  contMDiffAt_iff_contDiffAt.1 ((hΦ.contMDiffAt_height hs).comp s hγ)

/-- A cocore is closed. -/
theorem isClosed_cocore [T2Space W] (hΦ : IsColumn I Φ) (w : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (cocore Φ w) :=
  ((isCompact_singleton.prod (isClosed_le continuous_const
    continuous_subtype_val).isCompact).image hΦ.contMDiff.continuous).isClosed

/-- The differential of a column followed by the differential of the inverse is the identity. -/
theorem mfderiv_invFun_mfderiv (hΦ : IsColumn I Φ) (p : EuclideanSpace ℝ (Fin 2) × unitInterval)
    (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) p) :
    mfderiv I (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) (invFun Φ) (Φ p)
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) I Φ p v) = v := by
  have h3 := mfderiv_comp p
    ((hΦ.contMDiffAt_invFun _ (mem_range_self p)).mdifferentiableAt (by simp))
    (hΦ.contMDiff.mdifferentiableAt (by simp))
  rw [(leftInverse_invFun hΦ.injective).comp_eq_id, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 v).symm

/-- The differential of the inverse of a column followed by the differential of the column is the
identity. -/
theorem mfderiv_mfderiv_invFun (hΦ : IsColumn I Φ) (p : EuclideanSpace ℝ (Fin 2) × unitInterval)
    (u : TangentSpace I (Φ p)) :
    mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) I Φ p
      (mfderiv I (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) (invFun Φ) (Φ p) u) = u := by
  have h4 := mfderiv_comp_of_eq
    (hΦ.contMDiff.mdifferentiableAt (x := p) (by simp))
    ((hΦ.contMDiffAt_invFun _ (mem_range_self p)).mdifferentiableAt (by simp))
    (leftInverse_invFun hΦ.injective p)
  have h5 : Φ ∘ invFun Φ =ᶠ[𝓝 (Φ p)] id := by
    filter_upwards [hΦ.isOpen_range.mem_nhds (mem_range_self p)] with x hx
    exact invFun_eq hx
  rw [h5.mfderiv_eq, mfderiv_id, leftInverse_invFun hΦ.injective p] at h4
  exact (DFunLike.congr_fun h4 u).symm

/-- The differential of a column is bijective. -/
theorem bijective_mfderiv (hΦ : IsColumn I Φ) (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    Bijective (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) I Φ p) :=
  ⟨(LeftInverse.injective (hΦ.mfderiv_invFun_mfderiv p)),
    (RightInverse.surjective (hΦ.mfderiv_mfderiv_invFun p))⟩

/-- The interior points of the manifold in a column lie strictly between the heights `0` and `1`. -/
theorem mem_Ioo_of_isInteriorPoint (hΦ : IsColumn I Φ)
    {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : I.IsInteriorPoint (Φ p)) :
    (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h1 := ((hΦ.contMDiffAt_invFun _ (mem_range_self p)).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun v => ⟨_, hΦ.mfderiv_invFun_mfderiv p v⟩) hp
  rw [leftInverse_invFun hΦ.injective p] at h1
  have h2 : p ∈ (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)).interior
    (EuclideanSpace ℝ (Fin 2) × unitInterval) := h1
  rw [ModelWithCorners.interior_prod] at h2
  have h3 : p.2 ∉ ({⊥, ⊤} : Set unitInterval) := by
    rw [← boundary_Icc, ← ModelWithCorners.compl_interior]
    exact not_not.2 h2.2
  exact (eq_endpoints_or_mem_Ioo_of_mem_Icc p.2.2).elim
    (fun h => absurd (Or.inl (Subtype.ext h)) h3)
    fun h => h.elim (fun h => absurd (Or.inr (Subtype.ext h)) h3) id

/-- A manifold with a column has dimension three. -/
theorem finrank_eq (hΦ : IsColumn I Φ) : Module.finrank ℝ E = 3 := by
  have h1 := (LinearEquiv.ofBijective (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) I Φ
    (0, 0)).toLinearMap (hΦ.bijective_mfderiv (0, 0))).finrank_eq
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact h1.symm.trans h2

/-- **Smoothness of the lifted maps.**  If `G (v, z, t)` is smooth and `G (v, z, t) = z` for `z`
outside a compact set `K` of the plane, the lifted maps form a smooth family of self-maps of `W`,
smooth in the parameter `v` and the point together. -/
theorem contMDiff_planeLift [T2Space W] (hΦ : IsColumn I Φ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V × EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hG : ContDiff ℝ ∞ G)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hid : ∀ v z t, z ∉ K → G (v, z, t) = z) :
    ContMDiff (𝓘(ℝ, V).prod I) I ∞ fun q : V × W => planeLift Φ (fun p => G (q.1, p)) q.2 := by
  have hC : IsClosed (Φ '' (K ×ˢ univ)) :=
    ((hK.prod isCompact_univ).image hΦ.contMDiff.continuous).isClosed
  intro q
  by_cases hq : q.2 ∈ range Φ
  · have hmem : (univ : Set V) ×ˢ range Φ ∈ 𝓝 q :=
      (isOpen_univ.prod hΦ.isOpen_range).mem_nhds ⟨mem_univ _, hq⟩
    have h1 : ContMDiffAt (𝓘(ℝ, V).prod I) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞
        (fun r : V × W => invFun Φ r.2) q :=
      (hΦ.contMDiffAt_invFun _ hq).comp q contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun r : V × W => (r.1, (invFun Φ r.2).1, ((invFun Φ r.2).2 : ℝ))) q :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_fst.comp q h1).prodMk_space
        (contMDiff_subtypeVal_Icc.contMDiffAt.comp q (contMDiffAt_snd.comp q h1)))
    have h3 : ContMDiffAt (𝓘(ℝ, V).prod I) I ∞
        (fun r : V × W => Φ (G (r.1, (invFun Φ r.2).1, ((invFun Φ r.2).2 : ℝ)),
          (invFun Φ r.2).2)) q :=
      hΦ.contMDiff.contMDiffAt.comp q
        ((hG.contMDiff.contMDiffAt.comp q h2).prodMk (contMDiffAt_snd.comp q h1))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    exact Manifold.implant_of_mem _ hr.2
  · have hq' : q.2 ∉ Φ '' (K ×ˢ univ) := fun h => hq (image_subset_range _ _ h)
    have hmem : (univ : Set V) ×ˢ (Φ '' (K ×ˢ univ))ᶜ ∈ 𝓝 q :=
      (isOpen_univ.prod hC.isOpen_compl).mem_nhds ⟨mem_univ _, hq'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r hr
    refine Manifold.implant_of_notMem_image (leftInverse_invFun hΦ.injective)
      (C := K ×ˢ univ) (fun p hp => ?_) hr.2
    exact Prod.ext (hid _ _ _ fun h => hp ⟨h, mem_univ _⟩) rfl

end IsColumn

end Smooth

end FurtherNotions.Column
