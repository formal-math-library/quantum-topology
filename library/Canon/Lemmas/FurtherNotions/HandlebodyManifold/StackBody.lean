/-
The 4-manifold of the 1-handles of a composite of relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Parts
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition

/-!
# The 1-handles of a composite

The 4-manifold of the 1-handles of a composite consists of those of its two parts, as disjoint open
subsets, and of the wall between them, the part at the height where the second slab is put on the
first one.  The wall is a copy of the 3-dimensional handlebody along which the parts are glued.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.wall`.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isBodyEmbedding_id`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.isBodyEmbedding_raise`: the two parts.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.compl_range_union_range`: the rest is the wall.
-/

open Set

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace OneHandlebody

variable {s t u : ℕ} (V : OneHandlebody s t) (V' : OneHandlebody t u)

/-- The first 4-manifold is the lower part of that of the composite. -/
theorem isBodyEmbedding_id : V.region.IsBodyEmbedding (V.stack V').region id where
  contDiff := contDiff_id
  injective := Function.injective_id
  det_pos p := by
    rw [fderiv_id]
    exact one_pos.trans_eq LinearMap.det_id.symm
  mem_carrier p hp := by
    rw [mem_region_carrier] at hp ⊢
    exact ⟨hp.1, hp.2.trans (lt_add_of_pos_right _ V'.height_pos)⟩
  exists_foot φ hφ := ⟨φ, (V.stack_region_feet V').ge (Or.inl hφ), fun _ _ _ => rfl⟩
  exists_foot_of_eq ψ hψ b v hv p hp e := by
    rw [stack_region_feet] at hψ
    obtain hψ | ⟨ψ, hψ, rfl⟩ := hψ
    · exact ⟨ψ, hψ, fun _ _ _ => rfl⟩
    by_cases h : ψ ∈ standardFeet t 0
    · exact ⟨_, Or.inr ((standardFeet_eq_raiseFeet t V.height).ge (mem_image_of_mem _ h)),
        fun _ _ _ => rfl⟩
    · have h1 := apply_two_pos hψ h b hv
      have h2 := ((mem_region_carrier V).1 hp).2
      rw [← id_eq p, ← e, raise_apply_two] at h2
      linarith

/-- The second 4-manifold is the upper part of that of the composite. -/
theorem isBodyEmbedding_raise : V'.region.IsBodyEmbedding (V.stack V').region (raise V.height) where
  contDiff := contDiff_raise _
  injective := fun p q e => by
    simpa [raise_raise, raise_zero] using congrArg (raise (-V.height)) e
  det_pos p := by
    rw [fderiv_raise]
    exact one_pos.trans_eq LinearMap.det_id.symm
  mem_carrier p hp := by
    rw [mem_region_carrier] at hp ⊢
    rw [raise_apply_two, add_comm]
    exact ⟨add_pos V.height_pos hp.1, (add_lt_add_iff_left _).2 hp.2⟩
  exists_foot φ hφ := ⟨_, (V.stack_region_feet V').ge (Or.inr (mem_image_of_mem _ hφ)),
    fun _ _ _ => rfl⟩
  exists_foot_of_eq ψ hψ b v hv p hp e := by
    rw [stack_region_feet] at hψ
    obtain hψ | ⟨ψ, hψ, rfl⟩ := hψ
    · by_cases h : ψ ∈ standardFeet t V.height
      · rw [standardFeet_eq_raiseFeet] at h
        obtain ⟨φ, hφ, rfl⟩ := h
        exact ⟨φ, Or.inl (Or.inl hφ), fun _ _ _ => rfl⟩
      · have h1 := apply_two_lt hψ h b hv
        have h2 := ((mem_region_carrier V').1 hp).1
        rw [e, raise_apply_two] at h1
        linarith
    · exact ⟨ψ, hψ, fun _ _ _ => rfl⟩

/-- The function that tells the two parts of the composite apart: the height over the wall. -/
def overWall (p : Space) : ℝ :=
  p 2 - V.height

/-- The identifications preserve the wall and its two sides. -/
theorem isCut_overWall : (V.stack V').region.IsCut V.overWall := fun x y h => by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · rfl
  have hv' := face_mem_closedBall hv.2.le
  have hw' := face_mem_closedBall (halfInvert_mem_halfShell hv).2.le
  rw [face_thicken, face_thicken, overWall, overWall]
  by_cases h1 : φ ∈ standardFeet t V.height
  · obtain ⟨i, -, rfl⟩ := h1
    have hc : 0 < (‖v.1‖ ^ 2)⁻¹ :=
      inv_pos.2 (pow_pos (norm_pos_iff.2 (val_ne_zero_of_mem_halfShell hv)) 2)
    rw [standardFoot_apply_two, standardFoot_apply_two, add_sub_cancel_left, add_sub_cancel_left,
      face_halfInvert, PiLp.smul_apply, smul_eq_mul, mul_div_assoc, sign_mul, sign_pos hc, one_mul]
  rw [stack_region_feet] at hφ
  obtain hφ | ⟨ψ, hψ, rfl⟩ := hφ
  · rw [sign_neg (sub_neg.2 (apply_two_lt hφ h1 b hv')),
      sign_neg (sub_neg.2 (apply_two_lt hφ h1 (!b) hw'))]
  · have h2 : ψ ∉ standardFeet t 0 := fun h2 =>
      h1 ((standardFeet_eq_raiseFeet t V.height).ge (mem_image_of_mem _ h2))
    rw [raise_apply_two, raise_apply_two, add_sub_cancel_right, add_sub_cancel_right,
      sign_pos (apply_two_pos hψ h2 b hv'), sign_pos (apply_two_pos hψ h2 (!b) hw')]

/-- The wall between the two parts of the composite. -/
def wall : Set (V.stack V').region.Body :=
  (V.stack V').region.part V.overWall 0

/-- The first part of the composite consists of the points below the wall. -/
theorem range_map_id :
    range (V.isBodyEmbedding_id V').map = (V.stack V').region.part V.overWall (-1) := by
  refine (V.isBodyEmbedding_id V').range_map (Set.ext fun p => ?_)
  simp only [image_id, SetLike.mem_coe, mem_region_carrier, mem_ofPred_eq, sign_eq_neg_one_iff,
    overWall, sub_neg]
  exact ⟨fun h => ⟨⟨h.1, h.2.trans (lt_add_of_pos_right _ V'.height_pos)⟩, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

/-- The second part of the composite consists of the points above the wall. -/
theorem range_map_raise :
    range (V.isBodyEmbedding_raise V').map = (V.stack V').region.part V.overWall 1 := by
  refine (V.isBodyEmbedding_raise V').range_map (Set.ext fun p => ⟨?_, fun h => ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(V.isBodyEmbedding_raise V').mem_carrier p hp, sign_pos ?_⟩
    rw [overWall, raise_apply_two, add_sub_cancel_right]
    exact hp.1
  · have h1 : V.height < p 2 := sub_pos.1 (sign_eq_one_iff.1 h.2)
    have h2 : p 2 < V.height + V'.height := h.1.2
    refine ⟨raise (-V.height) p, V'.mem_region_carrier.2 ?_, by simp [raise_raise, raise_zero]⟩
    rw [raise_apply_two]
    constructor <;> linarith

/-- The two parts of the composite are disjoint. -/
theorem disjoint_range_bodyMap : Disjoint (range (V.isBodyEmbedding_id V').map)
    (range (V.isBodyEmbedding_raise V').map) := by
  rw [range_map_id, range_map_raise]
  exact (V.isCut_overWall V').disjoint_part (by decide)

/-- Apart from its two parts the composite consists of the wall. -/
theorem compl_range_union_range : (range (V.isBodyEmbedding_id V').map ∪
    range (V.isBodyEmbedding_raise V').map)ᶜ = V.wall V' := by
  rw [range_map_id, range_map_raise]
  exact (V.isCut_overWall V').compl_part_union_part

/-- The height over the wall increases steadily upwards. -/
theorem overWall_add (p : Space) (r : ℝ) :
    V.overWall (p + r • EuclideanSpace.single 2 1) = V.overWall p + r := by
  simp [overWall]
  ring

/-- The wall lies in the frontier of the lower part. -/
theorem wall_subset_closure_id : V.wall V' ⊆ closure (range (V.isBodyEmbedding_id V').map) := by
  rw [range_map_id]
  exact Region.part_zero_subset_closure V.overWall_add (by decide)

/-- The wall lies in the frontier of the upper part. -/
theorem wall_subset_closure_raise :
    V.wall V' ⊆ closure (range (V.isBodyEmbedding_raise V').map) := by
  rw [range_map_raise]
  exact Region.part_zero_subset_closure V.overWall_add (by decide)

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
