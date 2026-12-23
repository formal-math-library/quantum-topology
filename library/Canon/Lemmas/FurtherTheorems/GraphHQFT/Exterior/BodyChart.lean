/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.Complement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart

/-!
# The exterior of a cut graph is a manifold with boundary

The body of a cut graph is the union of its thick coupons and arcs, a compact set.  The complement
of its interior is a topological manifold with boundary.  The boundary consists of the frontier of
the body and of the boundary of the surrounding manifold outside the body.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.exterior`: the complement of the interior of the body.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.isTopologicalManifold_exterior`: it is a 3-manifold with
  boundary.
* `FurtherTheorems.GraphHQFT.CutGraph.mem_boundary_exterior`: the boundary.
-/

open Set Filter Topology TopManifold RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheory.GraphHQFT (IsThick within)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- **The body near an arc** outside the coupons: the slab of the sections of the arc. -/
theorem exists_body_eq_arc (a : Γ.Arc) (e : Bool) {F : Set Bool}
    (hF : F = {i | a ∈ Γ.cut ∧ i = e}) (D : ThickChart F (Γ.arc a e)) {y₀ : ℝ × ℝ × ℝ}
    (hy₀ : y₀ ∈ box) (hc : ∀ c, Γ.arc a e y₀ ∉ Γ.coupon c '' box) :
    ∃ N, IsOpen N ∧ N ⊆ D.dom ∧ y₀ ∈ N ∧ ∀ y ∈ N ∩ within F,
      (Γ.arc a e y ∈ Γ.body ↔ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  -- the other pieces
  set R := (⋃ c, Γ.coupon c '' box) ∪
    ⋃ a', ⋃ e', ⋃ _ : Γ.arc a' e' ≠ Γ.arc a e, Γ.arc a' e' '' box
  have hR : IsClosed R := (isClosed_iUnion_of_finite fun c =>
      isClosed_image_of_isThick (Γ.isThick_coupon c) isCompact_box.isClosed subset_rfl).union
    (isClosed_iUnion_of_finite fun a' => isClosed_iUnion_of_finite fun e' =>
      isClosed_iUnion_of_finite fun _ =>
        isClosed_image_of_isThick (Γ.isThick_arc a' e') isCompact_box.isClosed subset_rfl)
  have hpR : Γ.arc a e y₀ ∉ R := by
    rintro (h | h) <;> simp only [mem_iUnion] at h
    · obtain ⟨c, h⟩ := h
      exact hc c h
    · obtain ⟨a', e', hne, h⟩ := h
      by_cases haa : a' = a
      · subst haa
        have hee : e' ≠ e := fun h => hne (h ▸ rfl)
        have hcut : a' ∈ Γ.cut := by
          by_contra hcut
          have := Γ.arc_eq a' hcut
          cases e <;> cases e' <;> simp_all
        have hd := Γ.cut_disjoint a' hcut
        cases e <;> cases e' <;> simp at hee
        · exact hd.ne_of_mem (mem_image_of_mem _ hy₀) h rfl
        · exact hd.ne_of_mem h (mem_image_of_mem _ hy₀) rfl
      · exact (Γ.arc_disjoint a' a e' e haa).ne_of_mem h (mem_image_of_mem _ hy₀) rfl
  have hlevel : ∀ i ∉ F, y₀.2.1 ≠ level i := by
    intro i hiF hyi
    have hae : Γ.arc a (!i) = Γ.arc a e := by
      by_cases ha : a ∈ Γ.cut
      · have : i ≠ e := fun h => hiF (hF ▸ ⟨ha, h⟩)
        cases e <;> cases i <;> simp_all
      · cases e <;> cases i <;> simp [Γ.arc_eq a ha]
    obtain ⟨δ, hδ, h⟩ := Γ.arc_foot a (!i)
    have h0 := h y₀.1 hy₀.1 y₀.2.2 hy₀.2.2 0 (by simpa using hδ)
    rw [Bool.not_not, add_zero, ← hyi, hae] at h0
    refine hc _ ⟨_, ?_, h0.symm⟩
    exact ⟨Ioo_subset_Icc_self (HQFTExterior.portPlace_mem_Ioo _ hy₀.1),
      by cases i <;> simp [level], hy₀.2.2⟩
  obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 D.continuousOn Rᶜ hR.isOpen_compl
  have hbF := box_subset_within F
  refine ⟨D.dom ∩ u ∩ {y | (false ∉ F → 0 < y.2.1) ∧ (true ∉ F → y.2.1 < 1)},
    (D.isOpen_dom.inter hu).inter ?_, fun y hy => hy.1.1,
    ⟨⟨D.box_subset hy₀, (hue.subset ⟨hpR, D.box_subset hy₀, hbF hy₀⟩).1⟩,
      fun h => hy₀.2.1.1.lt_of_ne' (hlevel false h), fun h => hy₀.2.1.2.lt_of_ne (hlevel true h)⟩,
    fun y hy => ?_⟩
  · by_cases h0 : false ∈ F <;> by_cases h1 : true ∈ F <;> simp only [h0, h1, not_true,
      not_false_iff, false_imp_iff, true_imp_iff, true_and, and_true, ofPred_true, isOpen_univ,
      ofPred_and]
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hyD : y ∈ D.dom ∩ within F := ⟨hy.1.1.1, hy.2⟩
  have hyR : Γ.arc a e y ∉ R := (hue.symm.subset ⟨hy.1.1.2, hyD⟩).1
  constructor
  · intro h
    obtain ⟨p, hp, hpy⟩ : Γ.arc a e y ∈ Γ.arc a e '' box := by
      rcases h with h | h
      · exact absurd (Or.inl h) hyR
      · obtain ⟨a', e', h⟩ := mem_iUnion₂.1 h
        by_cases hae : Γ.arc a' e' = Γ.arc a e
        · exact hae ▸ h
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨a', e', mem_iUnion.2 ⟨hae, h⟩⟩)) hyR
    obtain rfl := D.injOn ⟨D.box_subset hp, hbF hp⟩ hyD hpy
    exact ⟨hp.1, trivial, hp.2.2⟩
  · rintro ⟨h1, -, h3⟩
    refine Or.inr (mem_iUnion₂.2 ⟨a, e, mem_image_of_mem _ ⟨h1, ⟨?_, ?_⟩, h3⟩⟩)
    · by_cases h : false ∈ F
      exacts [hy.2.1 h, (hy.1.2.1 h).le]
    · by_cases h : true ∈ F
      exacts [hy.2.2 h, (hy.1.2.2 h).le]

/-- The complement of the interior of the body has half-space charts at the points of arcs outside
the coupons. -/
theorem exists_halfSpaceChart_arc (a : Γ.Arc) (e : Bool) {y₀ : ℝ × ℝ × ℝ} (hy₀ : y₀ ∈ box)
    (hc : ∀ c, Γ.arc a e y₀ ∉ Γ.coupon c '' box) (hi : Γ.arc a e y₀ ∈ (interior Γ.body)ᶜ) :
    ∃ Φ : OpenPartialHomeomorph ↥(interior Γ.body)ᶜ (EuclideanHalfSpace 3),
      (⟨Γ.arc a e y₀, hi⟩ : ↥(interior Γ.body)ᶜ) ∈ Φ.source ∧
        (Φ ⟨Γ.arc a e y₀, hi⟩).1 0 = 0 := by
  classical
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  set F : Set Bool := {i | a ∈ Γ.cut ∧ i = e}
  obtain ⟨N, hN, hND, hy₀N, hbody⟩ := Γ.exists_body_eq_arc a e rfl D hy₀ hc
  have hsub : N ∩ within F ⊆ D.dom ∩ within F := inter_subset_inter_left _ hND
  refine exists_halfSpaceChart_compl_interior (by simp) hN (D.continuousOn.mono hsub)
    (D.isOpen_image_of_subset hN hND) (D.continuousOn_inv.mono (image_mono hsub))
    (fun y hy => D.inv_apply y (hsub hy)) (ι := Unit) (P := fun _ => Icc 0 1 ×ˢ univ ×ˢ Icc (-1) 1)
    (κ := F) (Q := fun i => wall i) (c := (1 / 2, cond e 2 (-1), 0))
    (fun _ => (convex_Icc _ _).prod (convex_univ.prod (convex_Icc _ _))) (fun i => convex_wall i)
    (fun _ => ?_) (fun i => ?_) (fun y _ => by simp [mem_within_iff])
    (fun y hy => by simpa using hbody y hy) ⟨hy₀N, box_subset_within F hy₀⟩
    (Or.inr (mem_iUnion₂.2 ⟨a, e, mem_image_of_mem _ hy₀⟩)) hi
  · rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_univ]
    norm_num
  · obtain ⟨i, -, rfl⟩ := i
    rw [mem_interior_wall]
    cases i <;> norm_num

/-- The body is compact. -/
theorem isCompact_body : IsCompact Γ.body :=
  IsClosed.isCompact <| (isClosed_iUnion_of_finite fun c =>
    isClosed_image_of_isThick (Γ.isThick_coupon c) isCompact_box.isClosed subset_rfl).union
      (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun e =>
        isClosed_image_of_isThick (Γ.isThick_arc a e) isCompact_box.isClosed subset_rfl)

/-- **The exterior** of a cut graph: the complement of the interior of the body. -/
def exterior : Set W.W :=
  (interior Γ.body)ᶜ

theorem isClosed_exterior : IsClosed Γ.exterior :=
  isOpen_interior.isClosed_compl

/-- The points of the exterior on the body are boundary points. -/
theorem mem_boundary_of_mem_body (x : Γ.exterior) (hx : (x : W.W) ∈ Γ.body) :
    x ∈ boundary 3 Γ.exterior := by
  obtain ⟨x, hxi⟩ := x
  by_cases hc : ∃ c, x ∈ Γ.coupon c '' box
  · obtain ⟨c, y, hy, rfl⟩ := hc
    exact Γ.exists_halfSpaceChart_coupon c hy hxi
  · push Not at hc
    obtain ⟨a, e, y, hy, rfl⟩ : ∃ a e, x ∈ Γ.arc a e '' box := by
      rcases hx with hx | hx
      · obtain ⟨c, h⟩ := mem_iUnion.1 hx
        exact absurd h (hc c)
      · obtain ⟨a, e, h⟩ := mem_iUnion₂.1 hx
        exact ⟨a, e, h⟩
    exact Γ.exists_halfSpaceChart_arc a e hy hc hxi

/-- **The exterior of a cut graph is a 3-manifold with boundary.** -/
theorem isTopologicalManifold_exterior : IsTopologicalManifold 3 Γ.exterior :=
  isTopologicalManifold_compl_interior (isTopologicalManifold_cobordism W) Γ.isCompact_body.isClosed
    Γ.mem_boundary_of_mem_body

/-- **The boundary of the exterior**: the frontier of the body, and the boundary of the manifold
outside the body. -/
theorem mem_boundary_exterior {x : Γ.exterior} :
    x ∈ boundary 3 Γ.exterior ↔ (x : W.W) ∈ Γ.body ∨ (x : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  rw [← boundary_eq_modelBoundary]
  exact mem_boundary_compl_interior Γ.isCompact_body.isClosed Γ.mem_boundary_of_mem_body

end CutGraph

end FurtherTheorems.GraphHQFT

end
