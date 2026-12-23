/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.Body
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.Complement
import Canon.Lemmas.FurtherProofs.Exterior.BodyFrontier

/-!
# The exterior of a ribbon graph is a manifold with boundary

The complement of the interior of the body of a ribbon graph is a topological manifold with
boundary.  The boundary consists of the points on the body and of the boundary of the surrounding
manifold outside the body.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.exterior`: the complement of the interior of the body.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.isTopologicalManifold_exterior`: it is a 3-manifold with
  boundary.
* `FurtherTheory.GraphHQFT.RibbonGraph.mem_boundary_exterior`: the boundary.
-/

open Set Filter Topology TopManifold RibbonGraphB
open HQFTExterior (portRay mem_port_iff portPlace_inj portPlace_mem_Ioo portPlace_strictMono)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheorems.GraphHQFT (nonempty_thickChart exists_halfSpaceChart_compl_interior within_empty
  box_subset_within isTopologicalManifold_compl_interior mem_boundary_compl_interior wall
  convex_wall mem_interior_wall mem_within_iff isTopologicalManifold_cobordism)
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A ray of the box through a point of the box starts there. -/
theorem eq_level_of_mem_portRay {n : ℕ} {i : Fin n} {top : Bool} {y : ℝ × ℝ × ℝ}
    (h : y ∈ portRay n i top) (hy : y ∈ box) : y.2.1 = level top := by
  have h := h.2.1
  cases top
  · exact le_antisymm (by simpa [level] using h) hy.2.1.1
  · exact le_antisymm hy.2.1.2 (by simpa [level] using h)

/-- Near a point of the box the rays through the point are a slab across the base. -/
theorem exists_convex_eq_portRay {n : Bool → ℕ} {N : Set (ℝ × ℝ × ℝ)} {y₀ : ℝ × ℝ × ℝ}
    (hy₀ : y₀ ∈ box) (hN : ∀ y ∈ N, ∀ (top : Bool) (i : Fin (n top)), y ∈ portRay (n top) i top →
      y₀ ∈ portRay (n top) i top) :
    ∃ T : Set (ℝ × ℝ × ℝ), Convex ℝ T ∧ ∃ x, x ∈ interior box ∧ x ∈ interior T ∧
      ∀ y ∈ N, ((y ∈ box ∨ ∃ (top : Bool) (i : Fin (n top)), y ∈ portRay (n top) i top) ↔
        y ∈ box ∨ y ∈ T) := by
  by_cases hray : ∃ (top : Bool) (i : Fin (n top)), y₀ ∈ portRay (n top) i top
  · obtain ⟨top, i, hi⟩ := hray
    have hport := fun s (hs : s ∈ Icc (0 : ℝ) 1) => portPlace_mem_Ioo i hs
    refine ⟨Icc (portPlace (n top) i 0) (portPlace (n top) i 1) ×ˢ
      cond top (Ioi 0) (Iio 1) ×ˢ Icc (-1) 1, (convex_Icc _ _).prod (.prod ?_ (convex_Icc _ _)),
      (portPlace (n top) i (1 / 2), 1 / 2, 0), ?_, ?_, fun y hy => or_congr_right' fun hyb => ?_⟩
    · cases top
      exacts [convex_Iio 1, convex_Ioi 0]
    · rw [box, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc]
      exact ⟨hport _ (by norm_num), by norm_num, by norm_num⟩
    · rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc]
      refine ⟨⟨portPlace_strictMono i (by norm_num), portPlace_strictMono i (by norm_num)⟩, ?_,
        by norm_num⟩
      cases top <;> norm_num [interior_Iio, interior_Ioi]
    · constructor
      · rintro ⟨top', i', h'⟩
        have h := hN y hy top' i' h'
        obtain rfl : top' = top := by
          have := (eq_level_of_mem_portRay h hy₀).symm.trans (eq_level_of_mem_portRay hi hy₀)
          cases top <;> cases top' <;> simp [level] at this ⊢
        obtain ⟨s, hs, hs1⟩ := (mem_port_iff i).1 hi.1
        obtain ⟨s', hs', hs1'⟩ := (mem_port_iff i').1 h.1
        obtain rfl := (portPlace_inj hs' hs (hs1'.trans hs1.symm)).1
        refine ⟨h'.1, ?_, h'.2.2⟩
        have := h'.2.1
        cases top'
        · exact lt_of_le_of_lt (by simpa using this) one_pos
        · exact lt_of_lt_of_le one_pos (by simpa using this)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨top, i, h1, ?_, h3⟩
        by_contra h
        refine hyb ⟨⟨(hport 0 (by simp)).1.le.trans h1.1, h1.2.trans (hport 1 (by simp)).2.le⟩,
          ?_, h3⟩
        cases top
        · exact ⟨(not_le.1 (by simpa using h)).le, le_of_lt h2⟩
        · exact ⟨le_of_lt h2, (not_le.1 (by simpa using h)).le⟩
  · have hx : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ interior box := by
      rw [box, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc]
      norm_num
    refine ⟨box, (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)), _, hx, hx,
      fun y hy => or_congr_right' fun hyb => ⟨?_, fun h => absurd h hyb⟩⟩
    rintro ⟨top, i, h⟩
    exact absurd ⟨top, i, hN y hy top i h⟩ hray

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- **The exterior** of a ribbon graph: the complement of the interior of the body. -/
def exterior : Set W.W :=
  (interior Γ.body)ᶜ

/-- The exterior is closed. -/
theorem isClosed_exterior : IsClosed Γ.exterior :=
  isOpen_interior.isClosed_compl

/-- The exterior has half-space charts at the points of coupons. -/
theorem exists_halfSpaceChart_coupon (c : Fin Γ.coupons) {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box)
    (hi : Γ.coupon c y₀ ∈ Γ.exterior) :
    ∃ Φ : OpenPartialHomeomorph Γ.exterior (EuclideanHalfSpace 3),
      (⟨Γ.coupon c y₀, hi⟩ : Γ.exterior) ∈ Φ.source ∧ (Φ ⟨Γ.coupon c y₀, hi⟩).1 0 = 0 := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  obtain ⟨N, hN, hNC, hyN, hbody⟩ := Γ.exists_body_eq_coupon c C hy₀
  obtain ⟨T, hT, x, hx, hxT, hTN⟩ := exists_convex_eq_portRay hy₀ fun y hy => (hbody y hy).2
  have hsub : N ∩ within ∅ ⊆ C.dom ∩ within ∅ := inter_subset_inter_left _ hNC
  exact exists_halfSpaceChart_compl_interior (by simp) hN (C.continuousOn.mono hsub)
    (C.isOpen_image_of_subset hN hNC) (C.continuousOn_inv.mono (image_mono hsub))
    (fun y hy => C.inv_apply y (hsub hy)) (P := fun b : Bool => cond b box T) (κ := Empty)
    (Q := Empty.elim) (c := x)
    (Bool.forall_bool.2 ⟨hT, (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))⟩)
    (fun j => j.elim) (Bool.forall_bool.2 ⟨hxT, hx⟩) (fun j => j.elim)
    (fun y _ => by simp [within_empty])
    (fun y hy => by simp [(hbody y hy.1).1.trans (hTN y hy.1), or_comm])
    ⟨hyN, by simp [within_empty]⟩ (Γ.mem_body_iff.2 (Or.inl ⟨c, mem_image_of_mem _ hy₀⟩)) hi

/-- The exterior has half-space charts at the points of arcs outside the coupons. -/
theorem exists_halfSpaceChart_arc (r : Fin Γ.arcs) {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box)
    (hc : ∀ c, Γ.arc r y₀ ∉ Γ.coupon c '' box) (hi : Γ.arc r y₀ ∈ Γ.exterior) :
    ∃ Φ : OpenPartialHomeomorph Γ.exterior (EuclideanHalfSpace 3),
      (⟨Γ.arc r y₀, hi⟩ : Γ.exterior) ∈ Φ.source ∧ (Φ ⟨Γ.arc r y₀, hi⟩).1 0 = 0 := by
  classical
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc r)
  set F : Set Bool := {e | ∀ c top, (r, e) ∉ Γ.legs c top}
  obtain ⟨N, hN, hND, hy₀N, hbody⟩ := Γ.exists_body_eq_arc r rfl D hy₀ hc
  -- only the nearer end of the arc matters
  obtain ⟨k, hk⟩ : ∃ k : Bool, cond k (0 < y₀.2.1) (y₀.2.1 < 1) := by
    rcases lt_or_ge y₀.2.1 1 with h | h
    exacts [⟨false, h⟩, ⟨true, one_pos.trans_le h⟩]
  set N' := N ∩ {y | cond k (0 < y.2.1) (y.2.1 < 1)}
  have hN' : IsOpen N' := hN.inter <| by
    cases k
    exacts [isOpen_lt (by fun_prop) (by fun_prop), isOpen_lt (by fun_prop) (by fun_prop)]
  have hND' : N' ⊆ D.dom := inter_subset_left.trans hND
  have hsub : N' ∩ within F ⊆ D.dom ∩ within F := inter_subset_inter_left _ hND'
  refine exists_halfSpaceChart_compl_interior (by simp) hN' (D.continuousOn.mono hsub)
    (D.isOpen_image_of_subset hN' hND') (D.continuousOn_inv.mono (image_mono hsub))
    (fun y hy => D.inv_apply y (hsub hy)) (ι := Unit) (P := fun _ => Icc 0 1 ×ˢ univ ×ˢ Icc (-1) 1)
    (κ := {i | i ∈ F ∧ i = k}) (Q := fun i => wall i) (c := (1 / 2, cond k 2 (-1), 0))
    (fun _ => (convex_Icc _ _).prod (convex_univ.prod (convex_Icc _ _))) (fun i => convex_wall i)
    (fun _ => ?_) (fun i => ?_) (fun y hy => ?_)
    (fun y hy => by simpa using hbody y ⟨hy.1.1, hy.2⟩) ⟨⟨hy₀N, hk⟩, box_subset_within F hy₀⟩
    (Γ.mem_body_iff.2 (Or.inr ⟨r, mem_image_of_mem _ hy₀⟩)) hi
  · rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_univ]
    norm_num
  · obtain ⟨i, -, rfl⟩ := i
    rw [mem_interior_wall]
    cases i <;> norm_num
  · rw [mem_within_iff]
    refine ⟨fun h i => h i i.2.1, fun h i hi => ?_⟩
    by_cases hik : i = k
    · exact h ⟨i, hi, hik⟩
    · have := hy.2
      rw [mem_interior_wall]
      cases i <;> cases k <;> simp at hik this ⊢ <;> exact this.le

/-- The points of the exterior on the body are boundary points. -/
theorem mem_boundary_of_mem_body (x : Γ.exterior) (hx : (x : W.W) ∈ Γ.body) :
    x ∈ boundary 3 Γ.exterior := by
  obtain ⟨x, hxi⟩ := x
  by_cases hc : ∃ c, x ∈ Γ.coupon c '' box
  · obtain ⟨c, y, hy, rfl⟩ := hc
    exact Γ.exists_halfSpaceChart_coupon c hy hxi
  · obtain ⟨r, y, hy, rfl⟩ := (Γ.mem_body_iff.1 hx).resolve_left hc
    exact Γ.exists_halfSpaceChart_arc r hy (not_exists.1 hc) hxi

/-- **The exterior of a ribbon graph is a 3-manifold with boundary.** -/
theorem isTopologicalManifold_exterior : IsTopologicalManifold 3 Γ.exterior :=
  isTopologicalManifold_compl_interior (isTopologicalManifold_cobordism W) Γ.isCompact_body.isClosed
    Γ.mem_boundary_of_mem_body

/-- **The boundary of the exterior**: the frontier of the body, and the boundary of the manifold
outside the body. -/
theorem mem_boundary_exterior {x : Γ.exterior} :
    x ∈ boundary 3 Γ.exterior ↔ (x : W.W) ∈ Γ.body ∨ (x : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  rw [← boundary_eq_modelBoundary]
  exact mem_boundary_compl_interior Γ.isCompact_body.isClosed Γ.mem_boundary_of_mem_body

end RibbonGraph

end FurtherTheory.GraphHQFT

end
