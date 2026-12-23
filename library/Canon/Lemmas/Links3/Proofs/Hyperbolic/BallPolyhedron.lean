/-
Polyhedra in the unit ball of Euclidean 3-space and the points of their faces.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Polyhedral
import Canon.Lemmas.Links3.Hyperbolic.KleinFace
import Canon.Published3.Convex.FacePoint
import Canon.Published3.Hyperbolic.KleinPolyhedron

/-!
# Polyhedra in the ball

A set `A` of vectors of Euclidean 3-space stands for the half-spaces `⟪a, p⟫ ≤ 1`.  It is a
polyhedron in the sense of the proof exactly when they cut a polyhedron with compact faces out of
the Klein model of hyperbolic space and no bounding plane touches it at infinity only.  Its facet
points and its edge points are then the points inside the faces of dimension two and one.

## Main results

* `Published3.Links.body_eq_polyhedron`, `Published3.Links.isPolyhedron_iff_hasCompactFaces`
* `Published3.Links.isFacetPoint_iff_mem_facePoints`
* `Published3.Links.isEdgePoint_iff_mem_facePoints`
-/

noncomputable section

open Set Metric Topology Module LowDimensionalTopology.Polyhedron
open scoped RealInnerProductSpace

namespace Published3.Links

variable {A : Set E3} {p : E3}

/-- **The body** is the intersection of the half-spaces `⟪a, p⟫ ≤ 1` in the Klein model. -/
theorem body_eq_polyhedron (A : Set E3) :
    body A = KleinModel.polyhedron ((fun a => (a, (1 : ℝ))) '' A) := by
  simp [body, KleinModel.polyhedron]

/-- **The polyhedra of the proof** are those with compact faces in the Klein model for which every
bounding plane with a point at infinity of the polyhedron meets the polyhedron. -/
theorem isPolyhedron_iff_hasCompactFaces (A : Set E3) :
    LowDimensionalTopology.Polyhedron.IsPolyhedron A ↔
      KleinModel.HasCompactFaces ((fun a => (a, (1 : ℝ))) '' A) ∧
        ∀ u, ‖u‖ = 1 → (∀ b ∈ A, ⟪b, u⟫ ≤ 1) → ∀ a ∈ A, ⟪a, u⟫ = 1 → ∃ p ∈ body A, ⟪a, p⟫ = 1 := by
  have hmeet : ∀ (a : E3) (r : ℝ), 0 < r → (r⁻¹ ≤ ‖a‖ ↔ ∃ x, ‖x‖ ≤ r ∧ ⟪a, x⟫ = 1) := by
    intro a r hr
    constructor
    · intro h
      have ha : 0 < ‖a‖ := (inv_pos.2 hr).trans_le h
      refine ⟨(‖a‖ ^ 2)⁻¹ • a, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_pow, norm_norm, pow_two, mul_inv, mul_assoc,
          inv_mul_cancel₀ ha.ne', mul_one]
        exact inv_le_of_inv_le₀ hr h
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by positivity)]
    · rintro ⟨x, hx, h⟩
      rw [inv_le_iff_one_le_mul₀ hr, ← h]
      exact (real_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg a))
  constructor
  · intro h
    refine ⟨⟨⟨⟨0, by simp [KleinModel.polyhedron]⟩, ?_, ?_, fun r hr => ?_⟩, ?_⟩,
      fun u hu hle a ha hau => absurd hau (h.inner_lt_one u hu hle a ha).ne⟩
    · rintro _ ⟨a, ha, rfl⟩ (rfl : a = 0)
      exact not_lt.2 zero_le_one (norm_zero (E := E3) ▸ h.one_lt_norm 0 ha)
    · rintro _ ⟨a, ha, rfl⟩
      have h1 := h.one_lt_norm a ha
      obtain ⟨x, hx, hax⟩ := (hmeet a ‖a‖⁻¹ (inv_pos.2 (one_pos.trans h1))).1 (inv_inv ‖a‖).le
      exact ⟨x, hx.trans_lt (inv_lt_one_of_one_lt₀ h1), hax⟩
    · rcases le_or_gt r 0 with hr0 | hr0
      · convert finite_empty
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨a, -, rfl⟩, x, hx, hax⟩
        obtain rfl := norm_le_zero_iff.1 (hx.trans hr0)
        exact zero_ne_one ((inner_zero_right a).symm.trans hax)
      · refine ((h.finite_norm r⁻¹ (one_lt_inv₀ hr0 |>.2 hr)).image fun a => (a, (1 : ℝ))).subset ?_
        rintro _ ⟨⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ⟨ha, (hmeet a r hr0).2 hx⟩, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ -
      exact isCompact_face fun x hx hle =>
        (h.inner_lt_one x hx (fun b hb => hle _ ⟨b, hb, rfl⟩) a ha).ne
  · rintro ⟨h, hA⟩
    refine ⟨fun a ha => ?_, fun r hr => ?_, fun u hu hle a ha =>
      lt_of_le_of_ne (hle a ha) fun hau => ?_⟩
    · obtain ⟨x, hx, hax⟩ := h.meets_ball _ ⟨a, ha, rfl⟩
      have ha0 : 0 < ‖a‖ := norm_pos_iff.2 (h.ne_zero _ ⟨a, ha, rfl⟩)
      calc 1 = ⟪a, x⟫ := hax.symm
        _ ≤ ‖a‖ * ‖x‖ := real_inner_le_norm a x
        _ < ‖a‖ * 1 := mul_lt_mul_of_pos_left hx ha0
        _ = ‖a‖ := mul_one _
    · have hr0 : 0 < r := one_pos.trans hr
      refine ((h.finite_meets r⁻¹ (inv_lt_one_of_one_lt₀ hr)).preimage
        (f := fun a => (a, (1 : ℝ))) fun a _ b _ hab => (Prod.mk.inj hab).1).subset ?_
      rintro a ⟨ha, har⟩
      exact ⟨⟨a, ha, rfl⟩, (hmeet a r⁻¹ (inv_pos.2 hr0)).1 (by rwa [inv_inv])⟩
    · obtain ⟨p, hp, hap⟩ := hA u hu hle a ha hau
      refine inner_ne_of_isCompact (h.isCompact_face _ ⟨a, ha, rfl⟩
        ⟨0, ⟨by simp, ?_⟩, by simp⟩) (body_eq_polyhedron A ▸ hp) hap hu ?_ hau
      · rintro _ ⟨b, -, rfl⟩
        simp
      · rintro _ ⟨b, hb, rfl⟩
        exact hle b hb

namespace BallPolyhedron

/-- The vectors orthogonal to the tight ones at a point. -/
abbrev free (A : Set E3) (p : E3) : Submodule ℝ E3 := (Submodule.span ℝ (active A p))ᗮ

theorem mem_free {y : E3} : y ∈ free A p ↔ ∀ a ∈ active A p, ⟪a, y⟫ = 0 := by
  refine ⟨fun h a ha => h a (Submodule.subset_span ha), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact inner_zero_left _
  | add u w _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul r u _ h1 => rw [real_inner_smul_left, h1, mul_zero]

/-- The differences of a face are the vectors orthogonal to the tight ones. -/
theorem vectorSpan_eq (h : LowDimensionalTopology.Polyhedron.IsPolyhedron A) {F : Set E3} (hp : p ∈ F)
    (hF : F ⊆ face A p)
    (hmove : ∀ q ∈ face A p, ∀ r ∈ body A, (∃ ε > (0 : ℝ), r = p - ε • (q - p)) → q ∈ F) :
    vectorSpan ℝ F = free A p := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp]
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact mem_free.2 fun a ha =>
      (inner_sub_right a q p).trans (by rw [((hF hq).2 ha).2, ha.2, sub_self])
  · have hpb : p ∈ body A := (hF hp).1
    obtain ⟨δ, hδ, h1⟩ := h.exists_move hpb (y := y) fun a ha => (mem_free.1 hy a ha).le
    obtain ⟨δ', hδ', h2⟩ := h.exists_move hpb (y := -y)
      fun a ha => (mem_free.1 (neg_mem hy) a ha).le
    obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hδ hδ')
    obtain ⟨h3, h4⟩ := h1 ε ⟨hε0, hε.trans_le (min_le_left _ _)⟩
    have hq : p + ε • y ∈ F := hmove _ ⟨h3, fun a ha => h4.symm ▸ ⟨ha, mem_free.1 hy a ha⟩⟩ _
      (h2 ε ⟨hε0, hε.trans_le (min_le_right _ _)⟩).1
      ⟨1, one_pos, by rw [one_smul, add_sub_cancel_left, smul_neg, sub_eq_add_neg]⟩
    have := Submodule.smul_mem _ ε⁻¹ (Submodule.subset_span (R := ℝ) (mem_image_of_mem (· -ᵥ p) hq))
    rwa [vsub_eq_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul] at this

/-- The points inside the faces of one dimension, by the tight vectors. -/
theorem mem_facePoints_iff (h : LowDimensionalTopology.Polyhedron.IsPolyhedron A) {k : ℕ} :
    p ∈ facePoints (body A) k ↔ p ∈ body A ∧ finrank ℝ (free A p) = k := by
  constructor
  · rintro ⟨F, ⟨-, hF, hk⟩, hpF⟩
    have hp : p ∈ F := intrinsicInterior_subset hpF
    have hpb : p ∈ body A := hF.subset hp
    -- a point of the face can be moved a little beyond `p`
    have htight : F ⊆ face A p := fun q hq => ⟨hF.subset hq, fun a ha => ⟨ha.1, ?_⟩⟩
    · obtain ⟨l, hl⟩ := hF ⟨p, hp⟩
      refine ⟨hpb, ?_⟩
      rw [← vectorSpan_eq h hp htight, ← Nat.cast_inj (R := Cardinal), finrank_eq_rank, hk]
      rintro q hq r hr ⟨ε, hε, rfl⟩
      have h1 := (hl.subset hp).2 _ hr
      rw [map_sub, map_smul, map_sub, smul_eq_mul] at h1
      rw [hl]
      exact ⟨hq.1, fun y hy => ((hl.subset hp).2 y hy).trans (by
        by_contra hlt
        nlinarith)⟩
    · obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.1 hpF
      have hq' : q ∈ affineSpan ℝ F := subset_affineSpan ℝ F hq
      let γ : ℝ → affineSpan ℝ F := fun t =>
        ⟨AffineMap.lineMap (z : E3) q (-t), AffineMap.lineMap_mem _ z.2 hq'⟩
      have hγ : Continuous γ := by
        refine Continuous.subtype_mk ?_ _
        exact AffineMap.lineMap_continuous.comp continuous_neg
      have hγ0 : γ 0 = z := Subtype.ext (by simp [γ])
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t : E3) ∈ F :=
        hγ.continuousAt.eventually (hγ0.symm ▸ mem_interior_iff_mem_nhds.1 hz)
      obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have h2 := (hF.subset ht).2 a ha.1
      have h3 := (hF.subset hq).2 a ha.1
      simp only [γ, AffineMap.lineMap_apply_module', inner_add_right, real_inner_smul_right,
        inner_sub_right, ha.2] at h2
      refine le_antisymm h3 ?_
      by_contra hlt
      nlinarith
  · rintro ⟨hp, hk⟩
    have hpF : p ∈ face A p := ⟨hp, subset_rfl⟩
    have hspan : vectorSpan ℝ (face A p) = free A p :=
      vectorSpan_eq h hpF subset_rfl fun q hq _ _ _ => hq
    refine ⟨face A p, ⟨⟨p, hpF⟩, fun _ => ?_, ?_⟩, ?_⟩
    · set s := (h.finite_active hp.1).toFinset with hs
      have hmem : ∀ a, a ∈ s ↔ a ∈ active A p := fun a => Finite.mem_toFinset _
      refine ⟨innerSL ℝ (∑ a ∈ s, a), Set.ext fun q => ?_⟩
      have hl : ∀ q, innerSL ℝ (∑ a ∈ s, a) q = ∑ a ∈ s, ⟪a, q⟫ := fun q => by
        rw [innerSL_apply_apply, sum_inner]
      simp only [hl]
      have h1 : ∑ a ∈ s, ⟪a, p⟫ = ∑ a ∈ s, (1 : ℝ) :=
        Finset.sum_congr rfl fun a ha => ((hmem a).1 ha).2
      constructor
      · rintro ⟨hq, hle⟩
        exact ⟨hq, fun y hy => Finset.sum_le_sum fun a ha =>
          (hy.2 a ((hmem a).1 ha).1).trans_eq (hle ((hmem a).1 ha)).2.symm⟩
      · rintro ⟨hq, hle⟩
        have h2 : ∑ a ∈ s, ⟪a, q⟫ = ∑ a ∈ s, (1 : ℝ) :=
          le_antisymm (Finset.sum_le_sum fun a ha => hq.2 a ((hmem a).1 ha).1) (h1 ▸ hle p hp)
        exact ⟨hq, fun a ha => ⟨ha.1, (Finset.sum_eq_sum_iff_of_le fun a ha =>
          hq.2 a ((hmem a).1 ha).1).1 h2 a ((hmem a).2 ha)⟩⟩
    · rw [hspan, ← finrank_eq_rank, hk]
    · refine mem_intrinsicInterior.2 ⟨⟨p, subset_affineSpan ℝ _ hpF⟩, ?_, rfl⟩
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually (h.eventually_mem_body hp)]
        with q hq
      have hqp : ∀ a ∈ active A p, ⟪a, (q : E3)⟫ = 1 := fun a ha => by
        have h1 := AffineSubspace.vsub_mem_direction q.2 (subset_affineSpan ℝ _ hpF)
        rw [direction_affineSpan, hspan] at h1
        have h2 := mem_free.1 h1 a ha
        rw [vsub_eq_sub, inner_sub_right, ha.2, sub_eq_zero] at h2
        exact h2
      exact ⟨hq.1 fun a ha => (hqp a ha).le, fun a ha => ⟨ha.1, hqp a ha⟩⟩

/-- The vectors orthogonal to the tight ones form a plane when a single vector is tight. -/
theorem finrank_free_eq_two_iff : finrank ℝ (free A p) = 2 ↔ ∃ a, active A p = {a} := by
  have hne : ∀ a ∈ active A p, a ≠ 0 := fun a ha h0 => by
    have := ha.2
    rw [h0, inner_zero_left] at this
    exact zero_ne_one this
  have hfact : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  constructor
  · intro h2
    have h1 : finrank ℝ (Submodule.span ℝ (active A p)) = 1 := by
      have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (active A p))
      rw [h2, hfact.out] at this
      omega
    obtain ⟨a, ha⟩ : (active A p).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      rw [h0, Submodule.span_empty, finrank_bot] at h1
      exact zero_ne_one h1
    refine ⟨a, eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1
      (x := ⟨a, Submodule.subset_span ha⟩) (by simpa [Subtype.ext_iff] using hne a ha)
      ⟨b, Submodule.subset_span hb⟩
    have hcb : c • a = b := congrArg Subtype.val hc
    have h3 : ⟪c • a, p⟫ = 1 := hcb ▸ hb.2
    rw [real_inner_smul_left, ha.2, mul_one] at h3
    rw [← hcb, h3, one_smul]
  · rintro ⟨a, ha⟩
    rw [free, ha]
    exact Submodule.finrank_orthogonal_span_singleton (hne a (ha ▸ rfl))

end BallPolyhedron

open BallPolyhedron

/-- **The facet points** of a polyhedron are the points inside its faces of dimension two. -/
theorem isFacetPoint_iff_mem_facePoints (h : LowDimensionalTopology.Polyhedron.IsPolyhedron A) (p : E3) :
    IsFacetPoint A p ↔ p ∈ facePoints (body A) 2 := by
  rw [mem_facePoints_iff h, IsFacetPoint]
  exact and_congr_right fun _ => finrank_free_eq_two_iff.symm

/-- **The edge points** of a polyhedron are the points inside its faces of dimension one. -/
theorem isEdgePoint_iff_mem_facePoints (h : LowDimensionalTopology.Polyhedron.IsPolyhedron A) (p : E3) :
    IsEdgePoint A p ↔ p ∈ facePoints (body A) 1 := by
  rw [mem_facePoints_iff h, IsEdgePoint]
  constructor
  · intro hp
    obtain ⟨n, hn0, hn, hline⟩ :=
      LowDimensionalTopology.Polyhedron.IsPolyhedron.exists_edge_direction hp
    refine ⟨hp.1.1, finrank_eq_one_iff'.2 ⟨⟨n, mem_free.2 hn⟩, ?_, fun y => ?_⟩⟩
    · exact fun h0 => hn0 (congrArg Subtype.val h0)
    · obtain ⟨r, hr⟩ := hline y (mem_free.1 y.2)
      exact ⟨r, Subtype.ext hr.symm⟩
  · rintro ⟨hp, h1⟩
    refine ⟨⟨hp, ?_⟩, fun hv => ?_, fun hf => ?_⟩
    · rw [nonempty_iff_ne_empty]
      intro h0
      rw [free, h0, Submodule.span_empty, Submodule.bot_orthogonal_eq_top, finrank_top,
        finrank_euclideanSpace_fin] at h1
      norm_num at h1
    · have : free A p = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy => hv.2 y (mem_free.1 hy)
      rw [this, finrank_bot] at h1
      exact zero_ne_one h1
    · rw [finrank_free_eq_two_iff.2 hf.2] at h1
      norm_num at h1

end Published3.Links
