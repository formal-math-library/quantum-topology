/-
Flat pieces of a surface with edge.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.SeifertNormal
import Mathlib.Analysis.Convex.Topology

/-!
# Flat pieces of a surface with edge

Near each point a compact surface with edge in Euclidean 3-space is the image of a convex piece of
the plane under a smooth map with a smooth inverse on a neighbourhood in space.  The points of the
piece that go to the edge are exactly those outside its interior.

## Main definitions

* `Knot.GordonLitherland.SurfacePiece`: the data of such a piece.

## Main results

* `Knot.GordonLitherland.exists_surfacePiece`: pieces exist at every point.
* `Knot.GordonLitherland.SurfacePiece.exists_compact_convex`: smaller compact convex pieces.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- A piece of the surface `F` with edge `C`: the part of `F` in the open set `V` is carried by the
smooth map `coord` onto the convex set `K` of the plane, with the smooth inverse `param`. -/
structure SurfacePiece (F C : Set (EuclideanSpace ℝ (Fin 3))) where
  /-- The neighbourhood. -/
  V : Set (EuclideanSpace ℝ (Fin 3))
  /-- The piece of the plane. -/
  K : Set (ℝ × ℝ)
  /-- The coordinates on the neighbourhood. -/
  coord : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ
  /-- The parametrisation. -/
  param : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  isOpen : IsOpen V
  convex : Convex ℝ K
  subset_closure : K ⊆ closure (interior K)
  coord_mem : ∀ q ∈ V ∩ F, coord q ∈ K
  param_coord : ∀ q ∈ V ∩ F, param (coord q) = q
  param_mem : ∀ y ∈ K, param y ∈ V ∩ F
  coord_param : ∀ y ∈ K, coord (param y) = y
  contDiffAt_param : ∀ y ∈ K, ContDiffAt ℝ ∞ param y
  contDiffAt_coord : ∀ q ∈ V, ContDiffAt ℝ ∞ coord q
  mem_interior_iff : ∀ y ∈ K, (y ∈ interior K ↔ param y ∉ C)
  exists_isCompact : ∀ y ∈ K, ∃ r > 0, IsCompact (Metric.closedBall y r ∩ K)

/-- The inclusion of the coordinate plane. -/
def planeEmb : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 2 (1 : ℝ))

/-- The projection to the coordinate plane. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))

/-- Projecting an embedded point of the plane gives it back. -/
theorem planeProj_planeEmb (y : ℝ × ℝ) : planeProj (planeEmb y) = y := by
  ext <;> simp [planeProj, planeEmb]

/-- The embedded plane has first coordinate zero. -/
theorem planeEmb_zero (y : ℝ × ℝ) : planeEmb y 0 = 0 := by simp [planeEmb]

/-- Embedding the projection of a point of the plane gives it back. -/
theorem planeEmb_planeProj {z : EuclideanSpace ℝ (Fin 3)} (h : z 0 = 0) :
    planeEmb (planeProj z) = z := by
  ext i
  fin_cases i <;> simp [planeProj, planeEmb, h]

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- A chart that flattens the surface onto a convex part `H` of the plane gives a piece. -/
theorem exists_surfacePiece_of_chart
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hUo : IsOpen U) (hUs : U ⊆ φ.source)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ U) {H : Set (ℝ × ℝ)} (hHc : Convex ℝ H)
    (hHcl : IsClosed H) (hH : H ⊆ closure (interior H))
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {z | z 0 = 0 ∧ planeProj z ∈ H})
    (hC : ∀ q ∈ U ∩ F, planeProj (φ q) ∈ interior H ↔ q ∉ C) :
    ∃ P : SurfacePiece F C, p ∈ P.V := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1
    (φ.image_mem_nhds (hUs hp) (hUo.mem_nhds hp))
  set D := Metric.ball (φ p) ρ
  set K₀ : Set (ℝ × ℝ) := planeEmb ⁻¹' D
  have hK₀o : IsOpen K₀ := Metric.isOpen_ball.preimage planeEmb.continuous
  have hD : ∀ z ∈ D, z ∈ φ.target ∧ φ.symm z ∈ U := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := hρU hz
    exact ⟨φ.map_source (hUs hq), (φ.left_inv (hUs hq)).symm ▸ hq⟩
  have hcoord : ∀ q ∈ φ.source ∩ F, φ q 0 = 0 ∧ planeProj (φ q) ∈ H := fun q hq =>
    (hF.subset (mem_image_of_mem φ hq)).2
  have hmem : ∀ y ∈ K₀ ∩ H, φ.symm (planeEmb y) ∈ φ.source ∩ F := fun y hy => by
    obtain ⟨q, hq, e⟩ := hF.superset ⟨(hD _ hy.1).1, planeEmb_zero y,
      by rw [planeProj_planeEmb]; exact hy.2⟩
    rw [← e, φ.left_inv hq.1]
    exact hq
  have hint : interior (K₀ ∩ H) = K₀ ∩ interior H := by
    rw [interior_inter, hK₀o.interior_eq]
  have hKc : Convex ℝ (K₀ ∩ H) :=
    ((convex_ball (φ p) ρ).linear_preimage planeEmb.toLinearMap).inter hHc
  have hKcl : K₀ ∩ H ⊆ closure (interior (K₀ ∩ H)) := fun y hy => by
    rw [hint]
    exact hK₀o.inter_closure ⟨hy.1, hH hy.2⟩
  have hmem' : ∀ q ∈ φ.source ∩ φ ⁻¹' D ∩ U ∩ F, planeProj (φ q) ∈ K₀ ∩ H := by
    rintro q ⟨⟨⟨hqs, hqD⟩, -⟩, hqF⟩
    exact ⟨by rw [mem_preimage, planeEmb_planeProj (hcoord q ⟨hqs, hqF⟩).1]; exact hqD,
      (hcoord q ⟨hqs, hqF⟩).2⟩
  have hleft : ∀ q ∈ φ.source ∩ φ ⁻¹' D ∩ U ∩ F, φ.symm (planeEmb (planeProj (φ q))) = q := by
    rintro q ⟨⟨⟨hqs, -⟩, -⟩, hqF⟩
    rw [planeEmb_planeProj (hcoord q ⟨hqs, hqF⟩).1, φ.left_inv hqs]
  have hpmem : ∀ y ∈ K₀ ∩ H, φ.symm (planeEmb y) ∈ φ.source ∩ φ ⁻¹' D ∩ U ∩ F := fun y hy =>
    ⟨⟨⟨(hmem y hy).1, by rw [mem_preimage, φ.right_inv (hD _ hy.1).1]; exact hy.1⟩,
      (hD _ hy.1).2⟩, (hmem y hy).2⟩
  have hright : ∀ y ∈ K₀ ∩ H, planeProj (φ (φ.symm (planeEmb y))) = y := fun y hy => by
    rw [φ.right_inv (hD _ hy.1).1, planeProj_planeEmb]
  have hsymm : ∀ y ∈ K₀ ∩ H, ContDiffAt ℝ ∞ (fun y => φ.symm (planeEmb y)) y := fun y hy =>
    ContDiffAt.comp y (contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_symm_of_mem_maximalAtlas hφ (hD _ hy.1).1)) planeEmb.contDiff.contDiffAt
  have hsm : ∀ q ∈ φ.source ∩ φ ⁻¹' D ∩ U, ContDiffAt ℝ ∞ (fun q => planeProj (φ q)) q :=
    fun q hq => ContDiffAt.comp q planeProj.contDiff.contDiffAt
      (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_of_mem_maximalAtlas hφ hq.1.1))
  have hedgeIff : ∀ y ∈ K₀ ∩ H, y ∈ interior (K₀ ∩ H) ↔ φ.symm (planeEmb y) ∉ C := fun y hy => by
    rw [hint, ← hC _ ⟨(hD _ hy.1).2, (hmem y hy).2⟩, φ.right_inv (hD _ hy.1).1,
      planeProj_planeEmb]
    exact and_iff_right hy.1
  have hcpt : ∀ y ∈ K₀ ∩ H, ∃ r > 0, IsCompact (Metric.closedBall y r ∩ (K₀ ∩ H)) := fun y hy => by
    obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hK₀o.mem_nhds hy.1)
    refine ⟨r, hr, ?_⟩
    rw [← inter_assoc, inter_eq_left.2 hrK]
    exact (isCompact_closedBall y r).inter_right hHcl
  have hpD : φ p ∈ D := Metric.mem_ball_self hρ
  have hpV : p ∈ φ.source ∩ φ ⁻¹' D ∩ U :=
    mem_inter (mem_inter (hUs hp) (mem_preimage.2 hpD)) hp
  exact ⟨SurfacePiece.mk _ _ _ _ ((φ.isOpen_inter_preimage Metric.isOpen_ball).inter hUo) hKc hKcl
    hmem' hleft hpmem hright hsymm hsm hedgeIff hcpt, hpV⟩

/-- Every point of a surface with edge lies in a piece. -/
theorem exists_surfacePiece (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    ∃ P : SurfacePiece F C, p ∈ P.V := by
  by_cases hpC : p ∈ C
  · obtain ⟨φ, hφ, hps, hF, hCφ⟩ := hedge p hpC
    have hH : interior {y : ℝ × ℝ | 0 ≤ y.1} = {y | 0 < y.1} := by
      rw [show {y : ℝ × ℝ | 0 ≤ y.1} = Ici (0 : ℝ) ×ˢ (univ : Set ℝ) by ext y; simp,
        interior_prod_eq, interior_Ici, interior_univ]
      ext y; simp
    refine exists_surfacePiece_of_chart (C := C) hφ φ.open_source subset_rfl hps
      (H := {y : ℝ × ℝ | 0 ≤ y.1}) (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
      (isClosed_le continuous_const continuous_fst) ?_ ?_ ?_
    · rw [hH]
      intro y hy
      refine mem_closure_of_tendsto (f := fun t : ℝ => (y.1 + t, y.2)) (b := 𝓝[>] 0) ?_
        (eventually_nhdsWithin_of_forall fun t ht => by simp at hy ht ⊢; linarith)
      exact ((continuous_const.add continuous_id).prodMk continuous_const).tendsto' 0 y
        (by simp) |>.mono_left nhdsWithin_le_nhds
    · rw [hF]
      rfl
    · intro q hq
      rw [hH]
      have h := (hF.subset (mem_image_of_mem φ hq)).2
      refine ⟨fun hpos hqC => (ne_of_gt hpos) (hCφ.subset (mem_image_of_mem φ ⟨hq.1, hqC⟩)).2.2,
        fun hqC => lt_of_le_of_ne h.2 fun e => hqC ?_⟩
      obtain ⟨w, hw, hwq⟩ := hCφ.superset ⟨φ.map_source hq.1, h.1, e.symm⟩
      exact φ.injOn hw.1 hq.1 hwq ▸ hw.2
  · obtain ⟨φ, hφ, hps, hF⟩ := hint p ⟨hp, hpC⟩
    refine exists_surfacePiece_of_chart (C := C) hφ (φ.open_source.inter hC.isOpen_compl)
      inter_subset_left (p := p) ⟨hps, hpC⟩ (H := univ) convex_univ isClosed_univ (by simp) ?_
      fun q hq => by simpa using hq.1.2
    rw [hF]
    ext z
    simp

variable (P : SurfacePiece F C)

/-- The parametrisation of a piece is continuous. -/
theorem SurfacePiece.continuousOn_param : ContinuousOn P.param P.K := fun y hy =>
  (P.contDiffAt_param y hy).continuousAt.continuousWithinAt

/-- The coordinates of a piece are continuous. -/
theorem SurfacePiece.continuousOn_coord : ContinuousOn P.coord P.V := fun q hq =>
  (P.contDiffAt_coord q hq).continuousAt.continuousWithinAt

/-- Each point of a piece has arbitrarily small compact convex pieces around it. -/
theorem SurfacePiece.exists_compact_convex {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P.V ∩ F)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 p) :
    ∃ K' ⊆ P.K, IsCompact K' ∧ Convex ℝ K' ∧ P.coord p ∈ K' ∧ MapsTo P.param K' U ∧
      P.param '' K' ∈ 𝓝[F] p := by
  obtain ⟨r, hr, hc⟩ := P.exists_isCompact _ (P.coord_mem p hp)
  have hU' : P.param ⁻¹' U ∈ 𝓝 (P.coord p) :=
    (P.contDiffAt_param _ (P.coord_mem p hp)).continuousAt.preimage_mem_nhds
      (by rwa [P.param_coord p hp])
  obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU'
  have hmin := lt_min hr hs
  refine ⟨Metric.closedBall (P.coord p) (min r s) ∩ P.K, inter_subset_right, ?_,
    (convex_closedBall _ _).inter P.convex, ⟨Metric.mem_closedBall_self hmin.le,
      P.coord_mem p hp⟩,
    fun y hy => hsU (Metric.closedBall_subset_closedBall (min_le_right r s) hy.1), ?_⟩
  · rw [← inter_eq_left.2 (Metric.closedBall_subset_closedBall (min_le_left r s) :
      Metric.closedBall (P.coord p) (min r s) ⊆ Metric.closedBall (P.coord p) r), inter_assoc]
    exact hc.inter_left Metric.isClosed_closedBall
  · have h1 : P.V ∩ P.coord ⁻¹' Metric.closedBall (P.coord p) (min r s) ∈ 𝓝 p :=
      inter_mem (P.isOpen.mem_nhds hp.1) ((P.contDiffAt_coord p hp.1).continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ hmin))
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin) ?_
    rintro q ⟨⟨hqV, hqb⟩, hqF⟩
    exact ⟨P.coord q, ⟨hqb, P.coord_mem q ⟨hqV, hqF⟩⟩, P.param_coord q ⟨hqV, hqF⟩⟩

end Knot.GordonLitherland
