/-
The nearest-point retraction onto a compact surface with edge in Euclidean 3-space.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GordonLitherland.TangentCone
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The nearest-point retraction onto a surface with edge

Two points `p`, `q` of a compact surface with edge differ by a vector of the positive tangent cone
at `p` up to a multiple of `‖q - p‖²`.  Hence a point `x` near the surface has exactly one foot:
one point `q` of the surface with `⟪x - q, w⟫ ≤ 0` for all these vectors `w`.  It is the nearest
point, it depends continuously on `x`, and it is constant on the segment from `x` to it.

## Main definitions

* `Knot.GordonLitherland.IsNearestRetraction F δ p`: `p` is the nearest-point retraction onto `F`
  of its `δ`-neighbourhood.

## Main results

* `Knot.GordonLitherland.exists_pos_forall_exists_posTangentCone_near`: the second order estimate.
* `Knot.GordonLitherland.exists_isNearestRetraction`: the retraction.
* `Knot.GordonLitherland.IsNearestRetraction.inner_eq_zero`: off the edge the displacement is
  normal to the surface.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3}

/-- Near a point with a chart in which `F` is convex, two points of `F` differ by a vector of the
positive tangent cone at the first up to second order. -/
theorem exists_nhd_posTangentCone_near {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {H : Set E3} (hH : Convex ℝ H)
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ H) {p₀ : E3} (hp₀ : p₀ ∈ φ.source) :
    ∃ V : Set E3, IsOpen V ∧ p₀ ∈ V ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ F ∩ V, ∀ q ∈ F ∩ V,
      ∃ w ∈ posTangentConeAt F p, ‖w - (q - p)‖ ≤ c * ‖q - p‖ ^ 2 := by
  have h1 := contMDiffOn_of_mem_maximalAtlas hφ
  have h2 := contMDiffOn_symm_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h1 h2
  have ha₀ := φ.map_source hp₀
  have hφ1 : ContDiffAt ℝ 1 φ p₀ :=
    (h1.contDiffAt (φ.open_source.mem_nhds hp₀)).of_le (by simp)
  have hψ1 : ContDiffAt ℝ 1 (fderiv ℝ φ.symm) (φ p₀) :=
    (h2.contDiffAt (φ.open_target.mem_nhds ha₀)).fderiv_right (by norm_cast)
  obtain ⟨K, t, ht, hK⟩ := hψ1.exists_lipschitzOnWith
  obtain ⟨Λ, s, hs, hΛ⟩ := hφ1.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds ha₀) ht)
  obtain ⟨s', hs's, hs'o, hps'⟩ := _root_.mem_nhds_iff.1 hs
  have hO : IsOpen (φ.source ∩ φ ⁻¹' ball (φ p₀) r) := φ.isOpen_inter_preimage isOpen_ball
  have hmem : p₀ ∈ φ.source ∩ φ ⁻¹' ball (φ p₀) r :=
    mem_inter hp₀ (mem_preimage.2 (mem_ball_self hr))
  have hc : (0 : ℝ) ≤ (K : ℝ) * (Λ : ℝ) ^ 2 := mul_nonneg K.2 (sq_nonneg _)
  refine ⟨s' ∩ (φ.source ∩ φ ⁻¹' ball (φ p₀) r), hs'o.inter hO, mem_inter hps' hmem,
    (K : ℝ) * (Λ : ℝ) ^ 2, hc, ?_⟩
  rintro p ⟨hpF, hps, hp, hpb⟩ q ⟨hqF, hqs, hq, hqb⟩
  set a := φ p
  set b := φ q
  have haH : a ∈ H := chart_mem_of_mem hF hp hpF
  have hbH : b ∈ H := chart_mem_of_mem hF hq hqF
  refine ⟨fderiv ℝ φ.symm a (b - a), fderiv_chart_symm_mem_posTangentConeAt hφ hF hp ?_, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
    exact hH.add_smul_sub_mem haH hbH ⟨hu.1.le, hu.2⟩
  have hab : b ∈ closedBall a ‖b - a‖ := by rw [mem_closedBall, dist_eq_norm]
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := φ.symm)
    (φ := fderiv ℝ φ.symm a) (C := (K : ℝ) * ‖b - a‖)
    (s := closedBall a ‖b - a‖ ∩ ball (φ p₀) r)
    (fun y hy => differentiableAt_chart_symm hφ (hball hy.2).1)
    (fun y hy => (hK.norm_sub_le (hball hy.2).2 (hball hpb).2).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy.1) K.2))
    ((convex_closedBall _ _).inter (convex_ball _ _))
    ⟨mem_closedBall_self (norm_nonneg _), hpb⟩ ⟨hab, hqb⟩
  rw [φ.left_inv hp, φ.left_inv hq, norm_sub_rev] at key
  refine key.trans ?_
  have hl : ‖b - a‖ ≤ (Λ : ℝ) * ‖q - p‖ := hΛ.norm_sub_le (hs's hqs) (hs's hps)
  calc (K : ℝ) * ‖b - a‖ * ‖b - a‖ ≤ (K : ℝ) * ((Λ : ℝ) * ‖q - p‖) * ((Λ : ℝ) * ‖q - p‖) := by
        gcongr
    _ = (K : ℝ) * (Λ : ℝ) ^ 2 * ‖q - p‖ ^ 2 := by ring

/-- **The second order estimate**: nearby points of a compact surface with edge differ by a
vector of the positive tangent cone at the first up to a multiple of the square of their
distance. -/
theorem exists_pos_forall_exists_posTangentCone_near (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ δ > 0, ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ F, ∀ q ∈ F, dist p q < δ →
      ∃ w ∈ posTangentConeAt F p, ‖w - (q - p)‖ ≤ c * ‖q - p‖ ^ 2 := by
  have hconv : ∀ p : F, ∃ V : Set E3, IsOpen V ∧ (p : E3) ∈ V ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ x ∈ F ∩ V, ∀ y ∈ F ∩ V, ∃ w ∈ posTangentConeAt F x,
        ‖w - (y - x)‖ ≤ c * ‖y - x‖ ^ 2 := by
    rintro ⟨p, hp⟩
    have hline : ∀ k : Fin 3, IsLinearMap ℝ fun y : E3 => y k :=
      fun k => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    by_cases hC : p ∈ C
    · obtain ⟨φ, hφ, hps, hφF, -⟩ := hedge p hC
      exact exists_nhd_posTangentCone_near hφ
        ((convex_hyperplane (hline 0) 0).inter (convex_halfSpace_ge (hline 1) 0)) hφF hps
    · obtain ⟨φ, hφ, hps, hφF⟩ := hint p ⟨hp, hC⟩
      exact exists_nhd_posTangentCone_near hφ (convex_hyperplane (hline 0) 0) hφF hps
  choose V hV hpV c hc hw using hconv
  obtain ⟨T, hT⟩ := hF.elim_finite_subcover V hV fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hpV _⟩
  obtain ⟨δ, hδ, hδT⟩ := lebesgue_number_lemma_of_metric hF
    (c := fun i : T => V i) (fun i => hV i) fun x hx => by
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 (hT hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx'⟩
  refine ⟨δ, hδ, ∑ i ∈ T, c i, Finset.sum_nonneg fun i _ => hc i, fun p hp q hq hpq => ?_⟩
  obtain ⟨⟨i, hiT⟩, hsub⟩ := hδT p hp
  obtain ⟨w, hwc, hb⟩ := hw i p ⟨hp, hsub (mem_ball_self hδ)⟩ q
    ⟨hq, hsub (by rwa [mem_ball, dist_comm])⟩
  exact ⟨w, hwc, hb.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hc j) hiT) (sq_nonneg _))⟩

/-- The map `p` is the **nearest-point retraction** of the `δ`-neighbourhood of `F` onto `F`: it
is continuous, its value is a nearest point, and it is the only foot of a perpendicular shorter
than `δ`. -/
structure IsNearestRetraction (F : Set E3) (δ : ℝ) (p : E3 → E3) : Prop where
  /-- The neighbourhood is not empty. -/
  pos : 0 < δ
  /-- The retraction is continuous on the neighbourhood. -/
  continuousOn : ContinuousOn p (thickening δ F)
  /-- The values are in `F`. -/
  mem : ∀ x ∈ thickening δ F, p x ∈ F
  /-- The value is a nearest point. -/
  dist_eq : ∀ x ∈ thickening δ F, dist x (p x) = infDist x F
  /-- The displacement has no component into `F`. -/
  inner_nonpos : ∀ x ∈ thickening δ F, ∀ w ∈ posTangentConeAt F (p x), ⟪x - p x, w⟫_ℝ ≤ 0
  /-- A foot of a short perpendicular is the value. -/
  eq_of_inner_nonpos : ∀ x, ∀ q ∈ F, dist x q < δ →
    (∀ w ∈ posTangentConeAt F q, ⟪x - q, w⟫_ℝ ≤ 0) → p x = q

/-- At a nearest point the displacement has no component into the set. -/
theorem inner_nonpos_of_dist_eq_infDist {x q w : E3} (hd : dist x q = infDist x F)
    (hw : w ∈ posTangentConeAt F q) : ⟪x - q, w⟫_ℝ ≤ 0 := by
  have hmin : IsMinOn (fun y => ‖x - y‖ ^ 2) F q := fun y hy => by
    have h := infDist_le_dist_of_mem (x := x) hy
    rw [← hd, dist_eq_norm, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hder := ((hasFDerivAt_id q).const_sub x).norm_sq.hasFDerivWithinAt (s := F)
  have h := hmin.localize.hasFDerivWithinAt_nonneg hder hw
  simp at h
  rw [inner_sub_left]
  linarith

/-- **The nearest-point retraction** onto a compact surface with edge. -/
theorem exists_isNearestRetraction (hF : IsCompact F) (hne : F.Nonempty)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ δ p, IsNearestRetraction F δ p := by
  obtain ⟨δ₀, hδ₀, c, hc, hest⟩ := exists_pos_forall_exists_posTangentCone_near hF hint hedge
  choose p hpF hpd using fun x : E3 => hF.exists_infDist_eq_dist hne x
  set δ := min (δ₀ / 2) (1 / (4 * (c + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  have huniq : ∀ x, ∀ q ∈ F, ∀ q' ∈ F, dist x q < δ → dist x q' < δ →
      (∀ w ∈ posTangentConeAt F q, ⟪x - q, w⟫_ℝ ≤ 0) →
      (∀ w ∈ posTangentConeAt F q', ⟪x - q', w⟫_ℝ ≤ 0) → q = q' := by
    intro x q hq q' hq' hd hd' hn hn'
    have hqq : dist q q' < δ₀ := by
      have := dist_triangle_left q q' x
      linarith [min_le_left (δ₀ / 2) (1 / (4 * (c + 1)))]
    have hbound : ∀ u v : E3, dist x u < δ → (∀ w ∈ posTangentConeAt F u, ⟪x - u, w⟫_ℝ ≤ 0) →
        (∃ w ∈ posTangentConeAt F u, ‖w - (v - u)‖ ≤ c * ‖v - u‖ ^ 2) →
        ⟪x - u, v - u⟫_ℝ ≤ δ * (c * ‖v - u‖ ^ 2) := by
      rintro u v hu hun ⟨w, hw, hwb⟩
      have h1 : ⟪x - u, v - u⟫_ℝ = ⟪x - u, w⟫_ℝ - ⟪x - u, w - (v - u)⟫_ℝ := by
        rw [← inner_sub_right, sub_sub_cancel]
      have h2 := abs_real_inner_le_norm (x - u) (w - (v - u))
      have h3 : ‖x - u‖ * ‖w - (v - u)‖ ≤ δ * (c * ‖v - u‖ ^ 2) :=
        mul_le_mul (by rw [← dist_eq_norm]; exact hu.le) hwb (norm_nonneg _) hδ.le
      linarith [hun w hw, (abs_le.1 h2).1]
    have e1 := hbound q q' hd hn (hest q hq q' hq' hqq)
    have e2 := hbound q' q hd' hn' (hest q' hq' q hq (by rwa [dist_comm]))
    have e3 : ⟪x - q, q' - q⟫_ℝ + ⟪x - q', q - q'⟫_ℝ = ‖q' - q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← neg_sub q' q, inner_neg_right, ← sub_eq_add_neg,
        ← inner_sub_left, sub_sub_sub_cancel_left]
    rw [norm_sub_rev q q'] at e2
    have h4 : δ * c ≤ 1 / 4 := by
      have := min_le_right (δ₀ / 2) (1 / (4 * (c + 1)))
      calc δ * c ≤ 1 / (4 * (c + 1)) * (c + 1) :=
            mul_le_mul this (by linarith) hc (by positivity)
        _ = 1 / 4 := by field_simp
    have h5 : ‖q' - q‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖q' - q‖]
    have h6 : ‖q' - q‖ = 0 := by nlinarith [norm_nonneg (q' - q)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h6)).symm
  have hlt : ∀ x ∈ thickening δ F, dist x (p x) < δ := fun x hx => by
    rw [← hpd]
    exact (mem_thickening_iff_infDist_lt hne).1 hx
  have hfoot : ∀ x, ∀ w ∈ posTangentConeAt F (p x), ⟪x - p x, w⟫_ℝ ≤ 0 :=
    fun x _ hw => inner_nonpos_of_dist_eq_infDist (hpd x).symm hw
  refine ⟨δ, p, hδ, fun x hx => ?_, fun x _ => hpF x, fun x _ => (hpd x).symm,
    fun x _ => hfoot x, fun x q hq hd hn => huniq x _ (hpF x) q hq
      (lt_of_le_of_lt ((hpd x).symm.le.trans (infDist_le_dist_of_mem hq)) hd) hd (hfoot x) hn⟩
  -- continuity: every cluster value of the nearest points is the nearest point
  refine hF.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hpF) fun q hqF hq => ?_
  obtain ⟨ι, hι⟩ := mapClusterPt_iff_ultrafilter.1 hq
  have hl : Tendsto (fun y => dist y (p y)) (ι : Filter E3) (𝓝 (dist x q)) :=
    (tendsto_id'.2 (hι.1.trans inf_le_left)).dist hι.2
  have hr : Tendsto (fun y => infDist y F) (ι : Filter E3) (𝓝 (infDist x F)) :=
    ((continuous_infDist_pt F).tendsto x).mono_left (hι.1.trans inf_le_left)
  have hd : dist x q = infDist x F := tendsto_nhds_unique hl (by simpa only [hpd] using hr)
  exact huniq x q hqF (p x) (hpF x) (hd.trans_lt ((mem_thickening_iff_infDist_lt hne).1 hx))
    (hlt x hx) (fun _ hw => inner_nonpos_of_dist_eq_infDist hd hw) (hfoot x)

namespace IsNearestRetraction

variable {δ : ℝ} {p : E3 → E3}

/-- The retraction fixes the surface. -/
theorem apply_self (h : IsNearestRetraction F δ p) {q : E3} (hq : q ∈ F) : p q = q :=
  h.eq_of_inner_nonpos q q hq (by simpa using h.pos) fun w _ => by simp

/-- The distance to the value is less than `δ`. -/
theorem dist_lt (h : IsNearestRetraction F δ p) {x : E3} (hx : x ∈ thickening δ F) :
    dist x (p x) < δ := by
  rw [h.dist_eq x hx]
  exact (mem_thickening_iff_infDist_lt ⟨_, h.mem x hx⟩).1 hx

/-- The retraction is constant on the segment to its value, and the segment stays near `F`. -/
theorem apply_lineMap (h : IsNearestRetraction F δ p) {x : E3} (hx : x ∈ thickening δ F) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap x (p x) t ∈ thickening δ F ∧ p (AffineMap.lineMap x (p x) t) = p x := by
  have e : AffineMap.lineMap x (p x) t - p x = (1 - t) • (x - p x) := by
    rw [AffineMap.lineMap_apply_module]
    module
  have hd : dist (AffineMap.lineMap x (p x) t) (p x) < δ := by
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])) (h.dist_lt hx)
  refine ⟨mem_thickening_iff.2 ⟨p x, h.mem x hx, hd⟩,
    h.eq_of_inner_nonpos _ _ (h.mem x hx) hd fun w hw => ?_⟩
  rw [e, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (h.inner_nonpos x hx w hw)

/-- Before its end the segment from a point off `F` to its value stays off `F`. -/
theorem lineMap_notMem (h : IsNearestRetraction F δ p) {x : E3} (hx : x ∈ thickening δ F)
    (hxF : x ∉ F) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : AffineMap.lineMap x (p x) t ∉ F := by
  intro hF
  have h1 := (h.apply_lineMap hx ⟨ht.1, ht.2.le⟩).2
  rw [h.apply_self hF] at h1
  rcases AffineMap.lineMap_eq_right_iff.1 h1 with h2 | h2
  · exact hxF (h2 ▸ h.mem x hx)
  · exact ht.2.ne h2

/-- Off the edge the positive tangent cone of a surface is symmetric. -/
theorem neg_mem_posTangentConeAt {q w : E3} (hq : IsSurfaceAt F q) (hqF : q ∈ F)
    (hw : w ∈ posTangentConeAt F q) : -w ∈ posTangentConeAt F q := by
  obtain ⟨φ, hφ, hqs, hφF⟩ := hq
  have h0 := (mem_tangentConeAt_iff_of_surfaceChart hφ hφF hqs hqF).1 (tangentConeAt_mono_field hw)
  have := fderiv_chart_symm_mem_posTangentConeAt hφ hφF hqs (v := fderiv ℝ φ q (-w))
    (Eventually.of_forall fun s => by simp [show φ q 0 = 0 from chart_mem_of_mem hφF hqs hqF, h0])
  rwa [fderiv_chart_symm_comp hφ hqs] at this

/-- Off the edge the displacement is orthogonal to the surface. -/
theorem inner_eq_zero (h : IsNearestRetraction F δ p) {x : E3} (hx : x ∈ thickening δ F)
    (hsurf : IsSurfaceAt F (p x)) {w : E3} (hw : w ∈ posTangentConeAt F (p x)) :
    ⟪x - p x, w⟫_ℝ = 0 := by
  refine le_antisymm (h.inner_nonpos x hx w hw) ?_
  have := h.inner_nonpos x hx (-w) (neg_mem_posTangentConeAt hsurf (h.mem x hx) hw)
  rwa [inner_neg_right, neg_nonpos] at this

/-- A short perpendicular at a point off the edge retracts to its foot. -/
theorem eq_of_normal (h : IsNearestRetraction F δ p) {x q : E3} (hqF : q ∈ F)
    (hd : dist x q < δ) (hn : ∀ w ∈ tangentConeAt ℝ F q, ⟪x - q, w⟫_ℝ = 0) : p x = q :=
  h.eq_of_inner_nonpos x q hqF hd fun w hw => (hn w (tangentConeAt_mono_field hw)).le

end IsNearestRetraction

end Knot.GordonLitherland
