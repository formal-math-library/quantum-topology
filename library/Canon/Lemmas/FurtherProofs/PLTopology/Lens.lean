import Canon.Lemmas.FurtherProofs.PLTopology.BoundaryCharts
import Canon.Lemmas.StatementNotions.PLPolytope.Ball

/-!
# Lenses at the boundary

The part of a half box around a boundary point that lies under a cone over its bottom is the inner
half of a bicollar of a small box in the boundary.

## Main definitions

* `PLTopology.BoundaryChart.lens`: the half bicollar.
-/

open Set Filter Topology PLBlob
open DefectTQFT (IsPiecewiseAffine)
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ} {c : ℝ}

/-! ### The lens in the half space -/

/-- The coordinates parallel to the boundary. -/
def side (u : Fin (k + 1) → ℝ) (j : Fin k) : ℝ := u j.succ

theorem isPiecewiseAffine_side : IsPiecewiseAffine (side (k := k)) :=
  .pi fun j ↦ IsPiecewiseAffine.id.apply j.succ

/-- The points of the half space under the cone of height `c` over the box of radius `c`. -/
def lensSet (k : ℕ) (c : ℝ) : Set (Fin (k + 1) → ℝ) := {u | 0 ≤ u 0 ∧ ‖side u‖ + u 0 ≤ c}

theorem norm_side_le (u : Fin (k + 1) → ℝ) : ‖side u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j ↦ norm_le_pi_norm u j.succ

theorem norm_le_of_mem_lensSet {u : Fin (k + 1) → ℝ} (hu : u ∈ lensSet k c) : ‖u‖ ≤ c := by
  obtain ⟨h0, h1⟩ := hu
  have h2 := norm_nonneg (side u)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Real.norm_of_nonneg h0]
    linarith
  · exact (norm_le_pi_norm (side u) j).trans (by linarith)

theorem isPolyhedron_lensSet (k : ℕ) (c : ℝ) : IsPolyhedron (lensSet k c) := by
  classical
  let x (i : Fin (k + 1)) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj i
  let a : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := .const ℝ _ c - x 0
  refine ⟨{x 0, a} ∪ (Finset.univ.image (fun j : Fin k ↦ a - x j.succ) ∪
    Finset.univ.image fun j : Fin k ↦ a + x j.succ), ?_⟩
  ext u
  simp only [lensSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, or_imp, forall_and, forall_eq, mem_ofPred_eq,
    forall_exists_index, forall_apply_eq_imp_iff, and_assoc]
  refine and_congr_right fun h0 ↦ ?_
  change _ ↔ 0 ≤ c - u 0 ∧ (∀ j : Fin k, 0 ≤ c - u 0 - u j.succ) ∧ ∀ j : Fin k, 0 ≤ c - u 0 + u j.succ
  constructor
  · intro h
    have h2 (j : Fin k) : |u j.succ| ≤ c - u 0 := (norm_le_pi_norm (side u) j).trans (by linarith)
    exact ⟨by linarith [norm_nonneg (side u)], fun j ↦ by linarith [(abs_le.1 (h2 j)).2],
      fun j ↦ by linarith [(abs_le.1 (h2 j)).1]⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 (j : Fin k) : |u j.succ| ≤ c - u 0 := abs_le.2 ⟨by linarith [h3 j], by linarith [h2 j]⟩
    linarith [(pi_norm_le_iff_of_nonneg (x := side u) h1).2 h4]

theorem isPolytope_lensSet (k : ℕ) (c : ℝ) : IsPolytope (lensSet k c) :=
  (isPolyhedron_lensSet k c).isPolytope <| Metric.isCompact_of_isClosed_isBounded
    (isPolyhedron_lensSet k c).isClosed <| isBounded_iff_forall_norm_le.2
      ⟨c, fun _ ↦ norm_le_of_mem_lensSet⟩

theorem finrank_vectorSpan_lensSet (hc : 0 < c) :
    Module.finrank ℝ (vectorSpan ℝ (lensSet k c)) = k + 1 := by
  have h : (interior (lensSet k c)).Nonempty := by
    have hopen : IsOpen {u : Fin (k + 1) → ℝ | 0 < u 0 ∧ ‖side u‖ + u 0 < c} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (isPiecewiseAffine_side.continuous.norm.add (continuous_apply 0)) continuous_const)
    refine ⟨Fin.cons (c / 2) 0, interior_maximal (fun u hu ↦ And.imp le_of_lt le_of_lt hu)
      hopen (show _ ∧ _ from ⟨?_, ?_⟩)⟩
    · simpa using hc
    · have : side (Fin.cons (c / 2) 0 : Fin (k + 1) → ℝ) = 0 := funext fun j ↦ by simp [side]
      simpa [this] using hc
  rw [← direction_affineSpan,
    (isPolyhedron_lensSet k c).convex.interior_nonempty_iff_affineSpan_eq_top.1 h,
    AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-- The lens as a manifold. -/
abbrev lensManifold (k : ℕ) (hc : 0 < c) : Manifold (k + 1) where
  ambientDim := k + 1
  carrier := lensSet k c
  isCompact := (isPolytope_lensSet k c).isCompact
  isLocallyCube _ := (isPolytope_lensSet k c).isLocallyCube (finrank_vectorSpan_lensSet hc)

/-! ### The half bicollar -/

namespace BoundaryChart

variable {V : Manifold (k + 1)} (C : BoundaryChart V) (hc : 0 < c) (hc1 : c < 1)

theorem mem_halfBox_of_mem_lensSet (hc1 : c < 1) {u : Fin (k + 1) → ℝ} (hu : u ∈ lensSet k c) :
    u ∈ (halfBox k).carrier :=
  mem_halfBox_iff.2 ⟨hu.1, (norm_le_of_mem_lensSet hu).trans hc1.le⟩

theorem norm_le_of_mem_box {m : ℕ} {y : Fin m → ℝ} (hc : 0 ≤ c)
    (hy : y ∈ Icc (fun _ ↦ -c) fun _ ↦ c) : ‖y‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 fun j ↦ abs_le.2 ⟨hy.1 j, hy.2 j⟩

theorem side_mem_box {u : Fin (k + 1) → ℝ} (hu : u ∈ lensSet k c) :
    side u ∈ Icc (fun _ ↦ -c) fun _ ↦ c :=
  have h (j : Fin k) := abs_le.1 ((norm_le_pi_norm u j.succ).trans (norm_le_of_mem_lensSet hu))
  ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

/-- The points at the upper ends of the intervals of a lens, together with the points outside of it,
form a closed set. -/
theorem isClosed_lens_top : IsClosed {v | ∀ u : lensSet k c,
    C.toFun ⟨u, mem_halfBox_of_mem_lensSet hc1 u.2⟩ = v → u.1 0 = c - ‖side u.1‖} := by
  have h : IsClosed {u : halfBox k | c ≤ ‖side u.1‖ + u.1 0} := isClosed_le continuous_const
    ((isPiecewiseAffine_side.continuous.norm.add (continuous_apply 0)).comp continuous_subtype_val)
  convert (isClosed_le continuous_const C.continuous_radius : IsClosed {v | 1 ≤ C.radius v}).union
    (h.isCompact.image C.isPL_toFun.continuous).isClosed using 1
  ext v
  constructor
  · intro hv
    refine or_iff_not_imp_left.2 fun h1 ↦ ?_
    obtain ⟨u, rfl⟩ := C.mem_range_of_radius_ne (ne_of_lt (not_le.1 h1))
    have h2 : c ≤ ‖side u.1‖ + u.1 0 := by
      by_contra! hu
      have : u.1 0 = c - ‖side u.1‖ := hv ⟨u, (mem_halfBox_iff.1 u.2).1, hu.le⟩ rfl
      linarith
    exact ⟨u, h2, rfl⟩
  · rintro (hv | ⟨w, hw, rfl⟩) u hu
    · rw [← hu, mem_ofPred_eq, C.radius_apply] at hv
      exact absurd (hv.trans (norm_le_of_mem_lensSet u.2)) (not_le.2 hc1)
    · obtain rfl := C.injective hu
      exact eq_sub_of_add_eq' (u.2.2.antisymm hw)

/-- The **lens** of radius `c` in a half box at the boundary. -/
def lens : HalfBicollar V where
  seam := box (fun _ ↦ -c) (fun _ ↦ c) fun _ ↦ by linarith
  height y := c - ‖(y : Fin k → ℝ)‖
  isPL_height := isPL_of_isPiecewiseAffine (Q := univ)
    ((IsPiecewiseAffine.const c).sub isPiecewiseAffine_norm) (mapsTo_univ _ _)
  height_eq_zero y hy := by
    obtain ⟨j, hj⟩ := mem_rim_box_iff.1 hy
    have h : |y.1 j| ≤ ‖y.1‖ := norm_le_pi_norm y.1 j
    rw [(abs_eq hc.le).2 hj.symm] at h
    exact sub_eq_zero.2 (h.antisymm (norm_le_of_mem_box hc.le y.2))
  height_pos y hy := sub_pos.2 <| (pi_norm_lt_iff hc).2 fun j ↦
    ((norm_le_pi_norm y.1 j).trans (norm_le_of_mem_box hc.le y.2)).lt_of_ne fun h ↦
      hy (mem_rim_box_iff.2 ⟨j, ((abs_eq hc.le).1 h).symm⟩)
  body := lensManifold k hc
  incl u := C.toFun ⟨u, mem_halfBox_of_mem_lensSet hc1 u.2⟩
  isPL_incl := C.isPL_toFun.comp (isPL_inclusion fun _ ↦ mem_halfBox_of_mem_lensSet hc1)
  incl_injective := C.injective.comp (inclusion_injective fun _ ↦ mem_halfBox_of_mem_lensSet hc1)
  proj u := ⟨side u.1, side_mem_box u.2⟩
  chart := .ofPiecewiseAffine (f := fun u ↦ (side u, u 0)) (g := fun p ↦ Fin.cons p.2 p.1)
    (isPiecewiseAffine_side.prodMk (IsPiecewiseAffine.id.apply 0))
    (isPiecewiseAffine_cons .snd .fst)
    (fun u hu ↦ ⟨side_mem_box hu, hu.1, le_sub_iff_add_le'.2 hu.2⟩)
    (fun p ⟨_, h⟩ ↦ ⟨h.1, le_sub_iff_add_le'.1 h.2⟩)
    (fun u _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) fun _ _ ↦ rfl
  chart_fst _ := rfl
  mem_rim u hu := Manifold.mem_range_incl_iff.2 <| mem_boundary_of_injective
    (C.isPL_toFun.continuous.comp (continuous_inclusion fun _ ↦ mem_halfBox_of_mem_lensSet hc1))
    (C.injective.comp (inclusion_injective fun _ ↦ mem_halfBox_of_mem_lensSet hc1))
    (Manifold.mem_range_incl_iff.1 ((C.toFun_mem_rim_iff
      ((norm_le_of_mem_lensSet u.2).trans_lt hc1)).2 hu))
  incl_mem_rim u hu := (C.toFun_mem_rim_iff ((norm_le_of_mem_lensSet u.2).trans_lt hc1)).2 hu
  eq_of_incl_mem_rim u hu h0 :=
    absurd ((C.toFun_mem_rim_iff ((norm_le_of_mem_lensSet u.2).trans_lt hc1)).1 hu) h0
  isClosed_top := C.isClosed_lens_top hc1

end BoundaryChart

end PLTopology

end
