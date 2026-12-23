import Canon.Lemmas.OpenClosedTFT.Boundary.MarkedArcs
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary

/-!
# The free boundary of an open-closed cobordism

The official free boundary of an open-closed cobordism `W` is `OpenClosedBordism.freeBoundary`: the
boundary without the interiors of the two ends.  The proofs read it in two other ways, which only
see the intervals of the ends.

* The corners of `W` are rounded, so that the intervals of the ends become the segments `[-1, 1]`
  of the edges of half plane charts.  `OpenClosedTFT.freeBoundary` is the boundary without the open
  segments.
* The boundary of `W` is a closed oriented one-manifold, and the intervals of the ends are disjoint
  arcs in it.  `OpenClosedTFT.ArcFamily.free` is the part outside the open arcs.

Both are the official free boundary together with the circles of the two ends, so they are the
official one when the ends consist of intervals.

## Main results

* `toOpened_mem_freeBoundary_iff`: the free boundary of the rounded surface.
* `exists_arcFamily`: the free part of the family of arcs.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FreeBoundary

open OpenClosedTFT

/-- The values of `-cos (π s)` on the open unit interval. -/
theorem neg_cos_mem_iff (s : Icc (0 : ℝ) 1) :
    -Real.cos (Real.pi * s) ∈ Ioo (-1 : ℝ) 1 ↔ (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hm : Real.pi * (s : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩
  have h0 := Real.strictAntiOn_cos.lt_iff_gt hm (left_mem_Icc.2 Real.pi_pos.le)
  have h1 := Real.strictAntiOn_cos.lt_iff_gt (right_mem_Icc.2 Real.pi_pos.le) hm
  rw [Real.cos_zero] at h0
  rw [Real.cos_pi] at h1
  refine and_congr (neg_lt_neg_iff.trans (h0.trans ?_)) (neg_lt.trans (h1.trans ?_))
  · exact mul_pos_iff_of_pos_left Real.pi_pos
  · exact mul_lt_iff_lt_one_right Real.pi_pos

/-- Every number in `[-1, 1]` is `-cos (π s)` for some `s` in the unit interval. -/
theorem exists_neg_cos_eq {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ s : Icc (0 : ℝ) 1, -Real.cos (Real.pi * s) = u := by
  refine ⟨⟨Real.arccos (-u) / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, ?_⟩
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by linarith [hu.2])
    (by linarith [hu.1]), neg_neg]

section Marked

variable {γ α : Type} [Finite α] (M : MarkedSurface γ α)

/-- The free boundary of the rounded surface is that of the surface with corners and the marked
circles. -/
theorem toOpened_mem_freeBoundary_opened_iff (x : M.carrier) :
    M.openings.toOpened x ∈ freeBoundary M.openings.opened ↔
      x ∈ M.free ∨ ∃ c z, M.circleEnd c z = x := by
  have h : M.openings.toOpened x ∈ freeBoundary M.openings.opened ↔ x ∈ M.edge ∧
      ∀ a (s : Icc (0 : ℝ) 1), (s : ℝ) ∈ Ioo (0 : ℝ) 1 → M.intervalEnd a s ≠ x := by
    refine and_congr (M.toOpened_mem_boundary_iff x) ⟨fun h a s hs e => ?_, fun h a u hu e => ?_⟩
    · exact h a _ ((neg_cos_mem_iff s).2 hs) ((M.opened_edgePoint a s).trans e)
    · obtain ⟨s, rfl⟩ := exists_neg_cos_eq (Ioo_subset_Icc_self hu)
      exact h a s ((neg_cos_mem_iff s).1 hu) ((M.opened_edgePoint a s).symm.trans e)
  rw [h, M.mem_free_iff]
  constructor
  · rintro ⟨hx, ha⟩
    by_cases hc : ∃ c z, M.circleEnd c z = x
    · exact Or.inr hc
    · exact Or.inl ⟨hx, fun c z e => hc ⟨c, z, e⟩, ha⟩
  · rintro (⟨hx, -, ha⟩ | ⟨c, z, rfl⟩)
    · exact ⟨hx, ha⟩
    · exact ⟨M.circleEnd_mem_edge c z, fun a s _ e =>
        Set.disjoint_left.1 (M.disjoint_circle_interval c a) ⟨_, rfl⟩ ⟨_, e⟩⟩

/-- The boundary of a marked surface is a closed oriented one-manifold in which the marked intervals
are disjoint arcs. The free part of this family of arcs is the free boundary with the marked
circles. -/
theorem exists_arcFamily_marked : ∃ (N : BordismB.ClosedOrientedManifold 1)
    (κ : N.carrier ≃ₜ M.edge) (F : ArcFamily N α),
    (∀ a (s : Icc (0 : ℝ) 1), (κ (F.arc a (Real.cos (Real.pi * s))) : M.carrier) =
      M.intervalEnd a s) ∧
    ∀ x, x ∈ F.free ↔ (κ x : M.carrier) ∈ M.free ∨ ∃ c z, M.circleEnd c z = κ x := by
  set C := M.openings
  obtain ⟨o, -, ho⟩ := M.exists_orientation_opened
  obtain ⟨N, c, hc, hci, hco, hb⟩ := BordismB.exists_collar_of_compact (F := C.Opened) o
  choose a ha using fun i u => exists_bottom_edge hb (C.isLocalDiffeomorph_opened i) u
  set z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  have hbot : Injective fun x => c (z, x) := fun x y h => (Prod.ext_iff.1 (hci h)).2
  have hmem (q : N.carrier) : C.ofOpened (c (z, q)) ∈ M.edge :=
    (M.toOpened_mem_boundary_iff _).1 (hb ▸ ⟨(z, q), rfl, rfl⟩)
  let κ : N.carrier ≃ₜ M.edge := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun q => ⟨C.ofOpened (c (z, q)), hmem q⟩)
      ⟨fun q q' e => hbot (congrArg Subtype.val e), fun ⟨x, hx⟩ => by
        have h : C.toOpened x ∈ (𝓡∂ 2).boundary C.Opened := (M.toOpened_mem_boundary_iff x).2 hx
        rw [hb] at h
        obtain ⟨⟨p, q⟩, hp, e⟩ := h
        obtain rfl : p = z := by
          ext k
          fin_cases k
          exact hp
        exact ⟨q, Subtype.ext e⟩⟩)
    (Continuous.subtype_mk (hc.contMDiff.continuous.comp (Continuous.prodMk_right z)) _)
  let F : ArcFamily N α :=
    { arc := fun i t => a i (-t)
      positive := fun i => isPositiveArc_edge hc hci hco (C.isLocalDiffeomorph_opened i)
        (C.injective_opened i) (ho i) (ha i)
      disjoint := fun i j s _ t _ h => by
        by_contra hne
        exact Set.disjoint_left.1 (C.disjoint_range_opened hne) ⟨edgePoint (-s), (ha i (-s)).symm⟩
          ⟨edgePoint (-t), (ha j (-t)).symm.trans (congrArg (fun x => c (z, x)) h).symm⟩ }
  refine ⟨N, κ, F, fun i s => (ha i _).trans (M.opened_edgePoint i s), fun x => ?_⟩
  refine Iff.trans ?_ (toOpened_mem_freeBoundary_opened_iff M (κ x))
  refine ⟨fun h => ⟨hb ▸ ⟨(z, x), rfl, rfl⟩, fun i u hu e => ?_⟩, fun h i t ht e => ?_⟩
  · refine h i (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (hbot ?_)
    change c (z, a i (- -u)) = c (z, x)
    rw [neg_neg, ha]
    exact e
  · exact h.2 i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ((ha i (-t)).symm.trans (congrArg (fun x => c (z, x)) e))

end Marked

section Bordism

variable {X Y : CompactOrientedCurve} {γ α γ' α' : Type} [Finite α] [Finite α']
  (W : OpenClosedBordism X Y) (P : CurvePieces X.orientation γ α)
  (Q : CurvePieces (-Y.orientation) γ' α')

omit [Finite α] [Finite α'] in
/-- The points on the marked circles of a cobordism are those on the circles of its two ends. -/
theorem exists_circleEnd_ofBordism_iff (w : W.carrier) :
    (∃ c z, (MarkedSurface.ofBordism W P Q).circleEnd c z = w) ↔
      (∃ c z, W.inEnd (P.circle c z) = w) ∨ ∃ c z, W.outEnd (Q.circle c z) = w := by
  rw [Sum.exists]
  simp only [MarkedSurface.circleEnd_ofBordism_inl, MarkedSurface.circleEnd_ofBordism_inr]
  exact Iff.rfl

/-- **The free boundary of the rounded surface.** Let the two ends of an open-closed cobordism `W`
be cut into circles and intervals. The free boundary of the proofs, for the surface with rounded
corners and its half plane charts at the intervals, is the official free boundary of `W` together
with the circles of the ends. -/
theorem toOpened_mem_freeBoundary_iff (w : W.carrier) :
    (MarkedSurface.ofBordism W P Q).openings.toOpened w ∈
        freeBoundary (MarkedSurface.ofBordism W P Q).openings.opened ↔
      w ∈ W.freeBoundary ∨
        (∃ c z, W.inEnd (P.circle c z) = w) ∨ ∃ c z, W.outEnd (Q.circle c z) = w := by
  rw [← exists_circleEnd_ofBordism_iff W P Q, ← MarkedSurface.free_ofBordism W P Q]
  exact toOpened_mem_freeBoundary_opened_iff (MarkedSurface.ofBordism W P Q) w

/-- If the ends consist of intervals, the free boundary of the proofs is the official one. -/
theorem toOpened_mem_freeBoundary_iff_of_isEmpty [IsEmpty γ] [IsEmpty γ'] (w : W.carrier) :
    (MarkedSurface.ofBordism W P Q).openings.toOpened w ∈
        freeBoundary (MarkedSurface.ofBordism W P Q).openings.opened ↔ w ∈ W.freeBoundary := by
  simp [toOpened_mem_freeBoundary_iff]

/-- **The free part of a family of arcs.** Let the two ends of an open-closed cobordism `W` be cut
into circles and intervals. The boundary of `W` is a closed oriented one-manifold in which the
intervals of the ends are disjoint arcs, and the free part of this family of arcs is the official
free boundary of `W` together with the circles of the ends. -/
theorem exists_arcFamily : ∃ (N : BordismB.ClosedOrientedManifold 1)
    (κ : N.carrier ≃ₜ Manifold.quarterPlane.boundary W.carrier) (F : ArcFamily N (α ⊕ α')),
    (∀ a (s : Icc (0 : ℝ) 1), (κ (F.arc (Sum.inl a) (Real.cos (Real.pi * s))) : W.carrier) =
      W.inEnd (P.interval a s)) ∧
    (∀ a (s : Icc (0 : ℝ) 1), (κ (F.arc (Sum.inr a) (Real.cos (Real.pi * s))) : W.carrier) =
      W.outEnd (Q.interval a s)) ∧
    ∀ x, x ∈ F.free ↔ (κ x : W.carrier) ∈ W.freeBoundary ∨
      (∃ c z, W.inEnd (P.circle c z) = κ x) ∨ ∃ c z, W.outEnd (Q.circle c z) = κ x := by
  obtain ⟨N, κ, F, h, hF⟩ := exists_arcFamily_marked (MarkedSurface.ofBordism W P Q)
  refine ⟨N, κ, F, fun a s => (h _ s).trans (MarkedSurface.intervalEnd_ofBordism_inl W P Q a s),
    fun a s => (h _ s).trans (MarkedSurface.intervalEnd_ofBordism_inr W P Q a s), fun x => ?_⟩
  rw [← exists_circleEnd_ofBordism_iff W P Q, ← MarkedSurface.free_ofBordism W P Q]
  exact hF x

end Bordism

end Published3.Links.FreeBoundary
