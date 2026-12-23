/-
The frames of bands and their picture in a stack of handlebodies.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab

/-!
# Frames in a stack

The cores and framings of the bands of two handlebodies, drawn in their stack, are those of the
first and the raised ones of the second.  So the picture of the stack is the part of the first
picture below the seam, together with the part of the second one above it.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isFrame_append`
* `FurtherNotions.RelativeHandlebody.OneHandlebody.isPicturePoint_stack_iff`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherNotions.RelativeHandlebody

variable {R R' : Region} {n m : ℕ} {g : Fin n → ℝ × ℝ → R.Front} {z : ℝ} {p τ ν : Space}

/-- A frame of raised bands is a raised frame. -/
theorem Region.IsEmbedding.isFrame_map {f : Space → Space} (h : R.IsEmbedding R' f)
    (hf : f = raise z) :
    R'.IsFrame id (fun i q => h.map (g i q)) p τ ν ↔ ∃ q, p = raise z q ∧ R.IsFrame id g q τ ν := by
  subst hf
  have hz : ∀ (z : ℝ) (k : ℝ × ℝ → Space) (q : ℝ × ℝ),
      fderiv ℝ (fun q => raise z (k q)) q = fderiv ℝ k q := fun z k q => fderiv_add_const _
  have hr : ∀ q : Space, raise z (raise (-z) q) = q := fun q => by
    rw [raise_raise, neg_add_cancel, raise_zero, id]
  have hr' : ∀ q : Space, raise (-z) (raise z q) = q := fun q => by
    rw [raise_raise, add_neg_cancel, raise_zero, id]
  have ht : ∀ (x : R.Front) (q : Space), raise z q ∈ R'.trace {h.map x} ↔ q ∈ R.trace {x} :=
    fun x q => by rw [← image_singleton, h.trace_image, (injective_raise z).mem_set_image]
  constructor
  · rintro ⟨i, s, k, hk, hkg, rfl, rfl, rfl⟩
    refine ⟨raise (-z) (k (s, 0)), (hr _).symm, i, s, fun q => raise (-z) (k q),
      (contDiff_raise _).contDiffAt.comp _ hk, ?_, rfl, by rw [hz], by rw [hz]⟩
    filter_upwards [hkg] with q hq
    exact (ht _ _).1 ((congrArg (· ∈ R'.trace {h.map (g i q)}) (hr (k q))).mpr hq)
  · rintro ⟨_, rfl, i, s, k, hk, hkg, rfl, rfl, rfl⟩
    refine ⟨i, s, fun q => raise z (k q), (contDiff_raise _).contDiffAt.comp _ hk, ?_, rfl,
      by rw [hz], by rw [hz]⟩
    filter_upwards [hkg] with q hq
    exact (ht _ _).2 hq

/-- **The frames of a stack** are those of the first handlebody and the raised ones of the second.
-/
theorem OneHandlebody.isFrame_append {s t u : ℕ} {V : OneHandlebody s t} {V' : OneHandlebody t u}
    (g : Fin n → ℝ × ℝ → V.region.Front) (g' : Fin m → ℝ × ℝ → V'.region.Front) {p τ ν : Space} :
    (V.stack V').region.IsFrame id (Fin.append (fun i q => (V.isEmbedding_id V').map (g i q))
      fun i q => (V.isEmbedding_raise V').map (g' i q)) p τ ν ↔ V.region.IsFrame id g p τ ν ∨
        ∃ q, p = raise V.height q ∧ V'.region.IsFrame id g' q τ ν := by
  have h₀ := (V.isEmbedding_id V').isFrame_map (g := g) (p := p) (τ := τ) (ν := ν) raise_zero.symm
  rw [raise_zero] at h₀
  have h₁ : V.region.IsFrame id g p τ ν ↔ _ := (exists_eq_left' (a' := p)).symm.trans h₀.symm
  rw [← (V.isEmbedding_raise V').isFrame_map rfl, h₁]
  constructor
  · rintro ⟨i, s, k, hk⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, s, k, by simpa only [Fin.append_left] using hk⟩
    | right i => exact Or.inr ⟨i, s, k, by simpa only [Fin.append_right] using hk⟩
  · rintro (⟨i, s, k, hk⟩ | ⟨i, s, k, hk⟩)
    · exact ⟨i.castAdd m, s, k, by simpa only [Fin.append_left] using hk⟩
    · exact ⟨i.natAdd n, s, k, by simpa only [Fin.append_right] using hk⟩

/-- The frames of bands are drawn in the region. -/
theorem Region.IsFrame.mem_outside (h : R.IsFrame id g p τ ν) : p ∈ R.outside := by
  obtain ⟨i, s, k, -, hk, rfl, -, -⟩ := h
  exact hk.self_of_nhds.1

/-- The cut of radius one has this radius at every foot. -/
theorem cutRadius_one (φ : AttachingMap) (e : Bool) : cutRadius (fun _ => 1) φ e = 1 := by
  cases e <;> simp [cutRadius]

/-- A point on the axis of a standard foot. -/
theorem raise_standardFoot_apply_two (i : ℕ) (e : Bool) (z z' : ℝ) :
    raise z (standardFoot i z' e 0) 2 = z' + z := by
  rw [raise_apply_two, standardFoot_apply_two, PiLp.zero_apply, zero_div, add_zero]

namespace OneHandlebody

variable {s t u : ℕ} {V : OneHandlebody s t} {V' : OneHandlebody t u}
  {b : Fin n → ℝ × ℝ → V.region.Front} {b' : Fin m → ℝ × ℝ → V'.region.Front}

/-- **The picture of a stack** is the part of the first picture below the seam, together with the
part of the second picture above it. -/
theorem isPicturePoint_stack_iff :
    (V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b') p τ ν ↔
      (p 2 < V.height ∧ V.IsPicturePoint (cutRadius fun _ => 1) b p τ ν) ∨
        ∃ q, p = raise V.height q ∧ 0 < q 2 ∧
          V'.IsPicturePoint (cutRadius fun _ => 1) b' q τ ν := by
  have hF := V.stack_region_feet V'
  have hV := V.height_pos
  have hV' := V'.height_pos
  have hH (i : ℕ) (e : Bool) (z : ℝ) : raise z (standardFoot i (V.stack V').height e 0) =
      raise V.height (raise z (standardFoot i V'.height e 0)) := by
    rw [raise_raise, add_comm, ← raise_raise]
    refine congrArg (raise z) ((congrFun (congrFun (raise_standardFoot V.height i V'.height) e)
      0).trans ?_).symm
    rw [add_comm]
    rfl
  have hball (φ : AttachingMap) (e : Bool) :
      ball (0 : Space) (cutRadius (fun _ => 1) φ e) ⊆ closedBall 0 2 := by
    rw [cutRadius_one]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  constructor
  · rintro (⟨h, hp⟩ | @⟨i, hi, e, z, hz, hz'⟩ | @⟨i, hi, e, z, hz, hz'⟩)
    · obtain h₁ | ⟨q, rfl, h₁⟩ := (isFrame_append b b').1 h
      · exact Or.inl ⟨h₁.mem_outside.1.2, .outside h₁ fun φ hφ => hp φ (hF.ge (Or.inl hφ))⟩
      · exact Or.inr ⟨q, rfl, h₁.mem_outside.1.1, .outside h₁ fun φ hφ e ⟨v, hv, hvq⟩ =>
          hp _ (hF.ge (Or.inr (mem_image_of_mem _ hφ))) e ⟨v, hv, congrArg (raise V.height) hvq⟩⟩
    · refine Or.inl ⟨?_, .floor hi hz hz'⟩
      rw [cutRadius_one] at hz'
      rw [raise_standardFoot_apply_two]
      linarith
    · refine Or.inr ⟨_, hH i e z, ?_, .ceiling hi hz hz'⟩
      rw [cutRadius_one] at hz
      rw [raise_standardFoot_apply_two]
      linarith
  · rintro (⟨hp2, h⟩ | ⟨q, rfl, hq, h⟩)
    · obtain ⟨h, hp⟩ | ⟨hi, hz, hz'⟩ | @⟨i, hi, e, z, hz, hz'⟩ := h
      · refine .outside ((isFrame_append b b').2 (Or.inl h)) fun φ hφ e ⟨v, hv, hvp⟩ => ?_
        obtain hφ | ⟨ψ, hψ, rfl⟩ := hF.le hφ
        · exact hp φ hφ e ⟨v, hv, hvp⟩
        by_cases h₀ : ψ ∈ standardFeet t 0
        · exact hp _ (Or.inr ((standardFeet_eq_raiseFeet t V.height).ge (mem_image_of_mem _ h₀))) e
            ⟨v, hv, hvp⟩
        · have := apply_two_pos hψ h₀ e (hball _ _ hv)
          rw [← hvp, raise_apply_two] at hp2
          linarith
      · exact .floor hi hz hz'
      · rw [cutRadius_one] at hz
        rw [raise_standardFoot_apply_two] at hp2
        linarith
    · obtain ⟨h, hp⟩ | @⟨i, hi, e, z, hz, hz'⟩ | @⟨i, hi, e, z, hz, hz'⟩ := h
      · refine .outside ((isFrame_append b b').2 (Or.inr ⟨q, rfl, h⟩)) fun φ hφ e ⟨v, hv, hvp⟩ => ?_
        obtain hφ | ⟨ψ, hψ, rfl⟩ := hF.le hφ
        · by_cases h₀ : φ ∈ standardFeet t V.height
          · rw [standardFeet_eq_raiseFeet] at h₀
            obtain ⟨ψ, hψ, rfl⟩ := h₀
            exact hp ψ (Or.inl (Or.inl hψ)) e ⟨v, hv, injective_raise _ hvp⟩
          · have := apply_two_lt hφ h₀ e (hball _ _ hv)
            rw [hvp, raise_apply_two] at this
            linarith
        · exact hp ψ hψ e ⟨v, hv, injective_raise _ hvp⟩
      · rw [cutRadius_one] at hz'
        rw [raise_standardFoot_apply_two] at hq
        linarith
      · rw [← hH]
        exact .ceiling hi hz hz'

/-- Below the seam, the picture of a stack is the first picture. -/
theorem isPicturePoint_stack_iff_of_lt (hp : p 2 < V.height) :
    (V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b') p τ ν ↔
      V.IsPicturePoint (cutRadius fun _ => 1) b p τ ν := by
  rw [isPicturePoint_stack_iff, and_iff_right hp, or_iff_left]
  rintro ⟨q, rfl, hq, -⟩
  rw [raise_apply_two] at hp
  linarith

/-- Above the seam, the picture of a stack is the raised second picture. -/
theorem isPicturePoint_stack_raise_iff (hp : 0 < p 2) :
    (V.stack V').IsPicturePoint (cutRadius fun _ => 1) (stackBands b b') (raise V.height p) τ ν ↔
      V'.IsPicturePoint (cutRadius fun _ => 1) b' p τ ν := by
  rw [isPicturePoint_stack_iff, or_iff_right]
  · constructor
    · rintro ⟨q, hpq, -, hq⟩
      rwa [injective_raise _ hpq]
    · exact fun h => ⟨p, rfl, hp, h⟩
  · rintro ⟨h, -⟩
    rw [raise_apply_two] at h
    linarith

end OneHandlebody

end FurtherNotions.RelativeHandlebody
