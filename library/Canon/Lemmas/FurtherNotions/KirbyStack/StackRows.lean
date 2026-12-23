/-
Rows of feet in the picture of a stack of handlebodies.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.RowFrames

/-!
# Rows of feet in a stack

The ribbons in the picture of a stack of two handlebodies follow the legs of three rows of feet, and
between these rows they cross four horizontal planes in the standard way.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.stack_followsRow`
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.stack_isVerticalAt`
-/

open Set Metric EuclideanSpace Skein
open scoped Manifold

namespace FurtherNotions.RelativeHandlebody

section Rows

variable {P P' : Space → Space → Space → Prop} {s m : ℕ} {k : ℕ → ℕ} {z : ℝ} {p : Space}

/-- The legs of a row stay within distance `1` of its height. -/
theorem abs_sub_le_of_mem_rowLegs (hp : p ∈ rowLegs s m k z) : |p 2 - z| ≤ 1 := by
  rw [abs_sub_le_iff]
  obtain ⟨q, hq, rfl⟩ | hp := hp
  · have h0 := pos_of_mem_lowerLegs hq
    have h1 := hq.1
    rw [raise_apply_two]
    constructor <;> linarith
  · have h0 := lt_of_mem_upperLegs hp
    have h1 := hp.1
    constructor <;> linarith

/-- A row at the height `z + a` is the raised row of the height `z`. -/
theorem rowFeet_add (a : ℝ) : rowFeet s m (z + a) = raiseFeet a (rowFeet s m z) := by
  rw [rowFeet, rowFeet, raiseFeet_union, raiseFeet_standardFeet]
  congr 1
  ext φ
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, (raise_standardFoot _ _ _).trans (by rw [add_right_comm])⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (raise_standardFoot _ _ _).trans (by rw [add_right_comm])⟩

/-- The legs of a raised row are the raised legs. -/
theorem mem_rowLegs_add (a : ℝ) : raise a p ∈ rowLegs s m k (z + a) ↔ p ∈ rowLegs s m k z := by
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, injective_raise a ((raise_raise _ _ _).trans h)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (raise_raise _ _ _).symm⟩
  · change _ ∧ _ ↔ _ ∧ _
    rw [raise_apply_two, raise_apply_one, raise_apply_zero, add_sub_add_right_eq_sub,
      add_sub_right_comm, add_le_add_iff_right]

/-- A raised point is outside the balls of a raised row exactly when the point is outside those of
the row. -/
theorem forall_notMem_rowFeet_add (a : ℝ) :
    (∀ φ ∈ rowFeet s m (z + a), ∀ e, raise a p ∉ φ e '' ball 0 1) ↔
      ∀ φ ∈ rowFeet s m z, ∀ e, p ∉ φ e '' ball 0 1 := by
  rw [rowFeet_add]
  constructor
  · rintro h φ hφ e ⟨v, hv, rfl⟩
    exact h _ (mem_image_of_mem _ hφ) e ⟨v, hv, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩ e ⟨v, hv, hvp⟩
    exact h φ hφ e ⟨v, hv, injective_raise a hvp⟩

/-- A picture follows the legs of a row when it is there a raised picture that does so. -/
theorem FollowsRow.of_raise (h : FollowsRow P s m k z) (a : ℝ)
    (hP : ∀ p τ ν, |p 2 - z| ≤ 1 → (P' (raise a p) τ ν ↔ P p τ ν)) :
    FollowsRow P' s m k (z + a) where
  of_point p τ ν hp hpz := by
    obtain ⟨p, rfl⟩ : ∃ q, p = raise a q := ⟨raise (-a) p, by
      rw [raise_raise, neg_add_cancel, raise_zero, id]⟩
    rw [raise_apply_two, add_sub_add_right_eq_sub] at hpz
    rw [mem_rowLegs_add, forall_notMem_rowFeet_add]
    exact h.of_point p τ ν ((hP p τ ν hpz).1 hp) hpz
  exists_point p hp hp' := by
    obtain ⟨p, rfl⟩ : ∃ q, p = raise a q := ⟨raise (-a) p, by
      rw [raise_raise, neg_add_cancel, raise_zero, id]⟩
    rw [mem_rowLegs_add] at hp
    rw [forall_notMem_rowFeet_add] at hp'
    obtain ⟨τ, ν, h₁⟩ := h.exists_point p hp hp'
    exact ⟨τ, ν, (hP p τ ν (abs_sub_le_of_mem_rowLegs hp)).2 h₁⟩

/-- If the ribbons of a picture near the height `z + a` are raised ribbons of one that is vertical
at `z`, they are vertical. -/
theorem IsVerticalAt.of_raise (h : IsVerticalAt P z) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ p τ ν, |p 2 - z| < ε → P' (raise a p) τ ν → P p τ ν) : IsVerticalAt P' (z + a) := by
  obtain ⟨δ, hδ, G, hG, h⟩ := h
  refine ⟨min δ ε, lt_min hδ hε, G, hG, fun p τ ν hp hpz => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ q, p = raise a q := ⟨raise (-a) p, by
    rw [raise_raise, neg_add_cancel, raise_zero, id]⟩
  rw [raise_apply_two, add_sub_add_right_eq_sub, lt_min_iff] at hpz
  simpa using h p τ ν (hP p τ ν hpz.2 hp) hpz.1

end Rows

namespace OneHandlebody

variable {s t u n n' m m' : ℕ} {k k' : ℕ → ℕ} {w w' : ℝ} {V : OneHandlebody s t}
  {V' : OneHandlebody t u} {b : Fin n → ℝ × ℝ → V.region.Front}
  {b' : Fin n' → ℝ × ℝ → V'.region.Front}

/-- The ribbons in the picture of a stack follow the legs of three rows of feet: at the bottom, at
the seam and at the top. -/
theorem HasLegs.stack_followsRow (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b')
    (k₀ : ℕ → ℕ) :
    FollowsRow ((V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b')) s m k 0 ∧
    FollowsRow ((V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b')) t m' k'
      V.height ∧
    FollowsRow ((V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b')) u 0 k₀
      (V.height + V'.height) := by
  have hV := h.four_le_height
  have hV' := h'.four_le_height
  refine ⟨?_, ⟨fun p τ ν hp hpz => ?_, fun p hp hp' => ?_⟩, ?_⟩
  · have h₀ := h.followsRow_floor.of_raise (P' := (V.stack V').IsPicturePoint (cutRadius fun _ => 1)
      (stackBands b b')) 0 fun p τ ν hp => by
        rw [raise_zero, id, isPicturePoint_stack_iff_of_lt]
        linarith [(abs_le.1 hp).2]
    rwa [add_zero] at h₀
  · obtain ⟨hpV, hp⟩ | ⟨q, rfl, hq, hp⟩ := isPicturePoint_stack_iff.1 hp
    · obtain ⟨h₁, h₂, h₃⟩ := (h.followsRow_ceiling k').of_point p τ ν hp hpz
      refine ⟨Or.inr (h₁.resolve_left ?_), ?_, h₃⟩
      · rintro ⟨q, hq, rfl⟩
        have := pos_of_mem_lowerLegs hq
        rw [raise_apply_two] at hpV
        linarith
      · rintro φ (hφ | ⟨i, hi, rfl⟩) e
        · exact h₂ φ (Or.inl hφ) e
        · rintro ⟨v, hv, rfl⟩
          have := (abs_le.1 (abs_apply_two_le (ball_subset_closedBall.trans
            (closedBall_subset_closedBall one_le_two) hv))).1
          rw [standardFoot_apply_two] at hpV
          linarith
    · rw [raise_apply_two, add_sub_cancel_right] at hpz
      obtain ⟨h₁, h₂, h₃⟩ := h'.followsRow_floor.of_point q τ ν hp (by rwa [sub_zero])
      have h₄ := (mem_rowLegs_add V.height).2 h₁
      have h₅ := (forall_notMem_rowFeet_add V.height).2 h₂
      rw [zero_add] at h₄ h₅
      exact ⟨h₄, h₅, h₃⟩
  · obtain ⟨q, hq, rfl⟩ | hpH := hp
    · have h₁ : q ∈ rowLegs t m' k' 0 := Or.inl ⟨q, hq, by rw [raise_zero, id]⟩
      have h₂ : ∀ φ ∈ rowFeet t m' 0, ∀ e, q ∉ φ e '' ball 0 1 := by
        rwa [← forall_notMem_rowFeet_add V.height, zero_add]
      obtain ⟨τ, ν, h₃⟩ := h'.followsRow_floor.exists_point q h₁ h₂
      exact ⟨τ, ν, (isPicturePoint_stack_raise_iff (pos_of_mem_lowerLegs hq)).2 h₃⟩
    · obtain ⟨τ, ν, h₁⟩ := (h.followsRow_ceiling k').exists_point p (Or.inr hpH) fun φ hφ =>
        hp' φ (hφ.imp_right fun ⟨i, hi, _⟩ => absurd hi i.not_lt_zero)
      exact ⟨τ, ν, (isPicturePoint_stack_iff_of_lt (lt_of_mem_upperLegs hpH)).2 h₁⟩
  · have h₀ := (h'.followsRow_ceiling k₀).of_raise (P' := (V.stack V').IsPicturePoint
      (cutRadius fun _ => 1) (stackBands b b')) V.height fun p τ ν hp => by
        rw [isPicturePoint_stack_raise_iff]
        linarith [(abs_le.1 hp).1]
    rwa [add_comm V'.height] at h₀

/-- Between the rows of feet the ribbons in the picture of a stack are vertical at four heights. -/
theorem HasLegs.stack_isVerticalAt (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b') :
    ∀ z ∈ ({1, V.height - 1, V.height + 1, V.height + V'.height - 1} : Set ℝ),
      IsVerticalAt ((V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b')) z := by
  have hV := h.four_le_height
  have hV' := h'.four_le_height
  have h₀ {z : ℝ} (hz : z ≤ V.height - 1)
      (hv : IsVerticalAt (V.IsPicturePoint (cutRadius fun _ => 1) b) z) :
      IsVerticalAt ((V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b')) z := by
    rw [← add_zero z]
    refine hv.of_raise 0 one_pos fun p τ ν hp => ?_
    rw [raise_zero, id, isPicturePoint_stack_iff_of_lt]
    · exact id
    · linarith [(abs_lt.1 hp).2]
  have h₁ {z : ℝ} (hz : 1 ≤ z)
      (hv : IsVerticalAt (V'.IsPicturePoint (cutRadius fun _ => 1) b') z) :
      IsVerticalAt ((V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b'))
        (z + V.height) := by
    refine hv.of_raise V.height one_pos fun p τ ν hp => ?_
    rw [isPicturePoint_stack_raise_iff]
    · exact id
    · linarith [(abs_lt.1 hp).1]
  rintro z (rfl | rfl | rfl | rfl)
  · exact h₀ (by linarith) h.isVerticalAt.1
  · exact h₀ le_rfl h.isVerticalAt.2
  · rw [add_comm V.height]
    exact h₁ le_rfl h'.isVerticalAt.1
  · rw [add_comm V.height, add_sub_right_comm]
    exact h₁ (by linarith) h'.isVerticalAt.2

end OneHandlebody

end FurtherNotions.RelativeHandlebody
