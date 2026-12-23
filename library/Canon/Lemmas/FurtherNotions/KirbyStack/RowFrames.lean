/-
The ribbons of a picture follow the rows of feet on the floor and on the ceiling.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab
import Canon.Lemmas.FurtherNotions.KirbyStack.StackFrames
import Canon.Lemmas.FurtherNotions.KirbyValue.Lifts
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.LegTangle

/-!
# Frames on the legs of one handlebody

The cores of a framed link in a relative 2-handlebody follow the legs of the standard form.  So the
ribbons of its picture follow the row of feet on the floor and the row of feet on the ceiling, and
between these rows and the rest of the picture they run in vertical lines.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.followsRow_floor`
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.followsRow_ceiling`
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.isVerticalAt`
-/

open Set Metric Topology EuclideanSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Every point of a core of a band germ, drawn outside the feet, belongs to a frame. -/
theorem Region.exists_isFrame {R : Region} {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hb : IsBandGerm (𝓡 3) b) {i : Fin n} {u : ℝ} {p : Space} (hp : p ∈ R.trace {b i (u, 0)}) :
    ∃ τ ν, R.IsFrame id b p τ ν := by
  obtain ⟨k, hk, h⟩ := Region.exists_lift (hb.1 i) hp
  exact ⟨_, _, i, u, k, h.self_of_nhds.1, h.mono fun z hz => hz.2, hk, rfl, rfl⟩

/-- The middle line of a single leg stands over the centre of a foot. -/
theorem mem_legs_one_iff {i : ℕ} {p : Space} :
    p ∈ legs i 1 0 ↔ 0 < p 2 ∧ ∃ e, p = standardFoot i (p 2) e 0 := by
  have h0 : offset 1 0 = 0 := by norm_num [offset]
  constructor
  · rintro ⟨h1, h2, j, hj, h3⟩
    rw [zero_mul, abs_nonpos_iff] at h2
    rw [Nat.lt_one_iff.1 hj, h0, zero_mul, add_zero, add_zero] at h3
    refine ⟨h1, ?_⟩
    rcases h3 with h3 | h3
    · exact ⟨false, by ext l; fin_cases l <;> simp [standardFoot, h2, h3]⟩
    · exact ⟨true, by ext l; fin_cases l <;> simp [standardFoot, h2, h3]⟩
  · rintro ⟨h1, e, h2⟩
    have h3 := congrArg (fun q : Space => q 0) h2
    have h4 := congrArg (fun q : Space => q 1) h2
    refine ⟨h1, ?_, 0, one_pos, ?_⟩
    · cases e <;> simp [standardFoot] at h4 <;> simp [h4]
    · rw [h0]
      cases e <;> simp [standardFoot] at h3 <;> simp [h3]

/-- The legs on the feet lie above the floor. -/
theorem pos_of_mem_lowerLegs {s m : ℕ} {k : ℕ → ℕ} {ε : ℝ} {p : Space}
    (hp : p ∈ lowerLegs s m k ε) : 0 < p 2 := by
  obtain ⟨-, ⟨i, -, h1⟩ | ⟨i, -, h1⟩⟩ := hp
  · exact h1.1
  · have h2 := h1.1
    rw [raise_apply_two] at h2
    linarith

/-- The legs that hang from the feet on the ceiling lie below it. -/
theorem lt_of_mem_upperLegs {t : ℕ} {h ε : ℝ} {p : Space} (hp : p ∈ upperLegs t h ε) : p 2 < h := by
  obtain ⟨-, i, -, h1⟩ := hp
  exact sub_pos.1 h1.1

/-- The middle lines of the legs that hang from a row of feet. -/
theorem mem_upperLegs_iff {t : ℕ} {h : ℝ} {p : Space} : p ∈ upperLegs t h 0 ↔
    ∃ z ∈ Ico (h - 1) h, ∃ i < t, ∃ e, p = standardFoot i z e 0 := by
  constructor
  · rintro ⟨h1, i, hi, h2⟩
    obtain ⟨h3, e, h4⟩ := mem_legs_one_iff.1 h2
    refine ⟨p 2, ⟨h1, sub_pos.1 h3⟩, i, hi, e, ?_⟩
    have h5 := congrArg (fun q : Space => q 0) h4
    have h6 := congrArg (fun q : Space => q 1) h4
    ext l
    cases e <;> fin_cases l <;> simp [standardFoot] at h5 h6 ⊢ <;> assumption
  · rintro ⟨z, hz, i, hi, e, rfl⟩
    have h1 : standardFoot i z e 0 2 = z := by simp [standardFoot_apply_two]
    refine ⟨by rw [h1]; exact hz.1, i, hi, mem_legs_one_iff.2 ⟨by simpa [h1] using hz.2, e, ?_⟩⟩
    ext l
    cases e <;> fin_cases l <;> simp [standardFoot]

/-- The middle lines of the legs that stand on a row of feet. -/
theorem mem_raise_lowerLegs_iff {t : ℕ} {k : ℕ → ℕ} {h : ℝ} {p : Space} :
    p ∈ raise h '' lowerLegs t 0 k 0 ↔
      ∃ z ∈ Ioc h (h + 1), ∃ i < t, ∃ e, p = standardFoot i z e 0 := by
  constructor
  · rintro ⟨p, ⟨h1, ⟨i, hi, h2⟩ | ⟨i, hi, -⟩⟩, rfl⟩
    · obtain ⟨h3, e, h4⟩ := mem_legs_one_iff.1 h2
      refine ⟨h + p 2, ⟨by linarith, by linarith⟩, i, hi, e, ?_⟩
      exact (congrArg (raise h) h4).trans (by rw [add_comm, ← raise_standardFoot])
    · exact absurd hi (Nat.not_lt_zero i)
  · rintro ⟨z, hz, i, hi, e, rfl⟩
    have h1 : standardFoot i (z - h) e 0 2 = z - h := by simp [standardFoot_apply_two]
    refine ⟨standardFoot i (z - h) e 0, ⟨by rw [h1]; linarith [hz.2], Or.inl ⟨i, hi,
      mem_legs_one_iff.2 ⟨by rw [h1]; linarith [hz.1], e, by rw [h1]⟩⟩⟩, ?_⟩
    have h2 := congrFun (congrFun (raise_standardFoot h i (z - h)) e) 0
    rwa [sub_add_cancel] at h2

/-- The feet of the standard handles have the radius `1 / 8`. -/
theorem standardFoot_apply_two_mem (i : ℕ) (z : ℝ) (e : Bool) {v : Space}
    (hv : v ∈ ball (0 : Space) 1) : standardFoot i z e v 2 ∈ Ioo (z - 1 / 8) (z + 1 / 8) := by
  have h1 := abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt (mem_ball_zero_iff.1 hv))
  rw [standardFoot_apply_two]
  constructor <;> linarith [h1.1, h1.2]

/-- The feet of a row lie between the heights of its handles. -/
theorem apply_two_mem_of_mem_rowFeet {s m : ℕ} {z : ℝ} {φ : AttachingMap}
    (hφ : φ ∈ rowFeet s m z) (e : Bool) {v : Space} (hv : v ∈ ball (0 : Space) 1) :
    φ e v 2 ∈ Ioo (z - 1 / 8) (z + 5 / 8) := by
  obtain ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ := hφ
  · have h1 := standardFoot_apply_two_mem i z e hv
    exact ⟨h1.1, by linarith [h1.2]⟩
  · have h1 := standardFoot_apply_two_mem (s + i) (z + 1 / 2) e hv
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- A point over the centre of a foot, but outside the foot, has the distance `1 / 8` from it. -/
theorem le_abs_sub_of_notMem {i : ℕ} {z z₀ : ℝ} {e : Bool}
    (h : standardFoot i z e 0 ∉ standardFoot i z₀ e '' ball 0 1) : 1 / 8 ≤ |z - z₀| := by
  by_contra! h1
  refine h ⟨single 2 (8 * (z - z₀)), ?_, ?_⟩
  · rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  · ext l
    cases e <;> fin_cases l <;> simp [standardFoot]

namespace OneHandlebody

variable {s t m n : ℕ} {k : ℕ → ℕ} {w : ℝ} {V : OneHandlebody s t}
  {b : Fin n → ℝ × ℝ → V.region.Front}

/-- The ribbons of the picture that is cut along the boundary spheres of the feet: the cores outside
the feet, and the vertical legs below the floor and above the ceiling. -/
theorem isPicturePoint_one_iff {p τ ν : Space} :
    V.IsPicturePoint (cutRadius fun _ => 1) b p τ ν ↔
      (V.region.IsFrame id b p τ ν ∧ ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 1) ∨
      ((∃ z ∈ Icc (-1) (-(1 / 8) : ℝ), ∃ i < s, ∃ e, p = standardFoot i z e 0) ∨
        ∃ z ∈ Icc (V.height + 1 / 8) (V.height + 1), ∃ i < t, ∃ e, p = standardFoot i z e 0) ∧
        τ = single 2 1 ∧ ν = single 1 (-1) := by
  have hs : ∀ i z z₀ e, raise z (standardFoot i z₀ e 0) = standardFoot i (z₀ + z) e 0 :=
    fun i z z₀ e => congrFun (congrFun (raise_standardFoot z i z₀) e) 0
  constructor
  · rintro (⟨hf, ho⟩ | ⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩)
    · exact Or.inl ⟨hf, fun φ hφ e => by simpa only [cutRadius_one] using ho φ hφ e⟩
    · rw [cutRadius_one] at h2
      exact Or.inr ⟨Or.inl ⟨_, ⟨h1, h2⟩, _, hi, _, by rw [hs, zero_add]⟩, rfl, rfl⟩
    · rw [cutRadius_one] at h1
      exact Or.inr ⟨Or.inr ⟨_, ⟨by linarith, by linarith⟩, _, hi, _, hs _ _ _ _⟩, rfl, rfl⟩
  · rintro (⟨hf, ho⟩ | ⟨⟨z, ⟨h1, h2⟩, i, hi, e, rfl⟩ | ⟨z, ⟨h1, h2⟩, i, hi, e, rfl⟩, rfl, rfl⟩)
    · exact .outside hf fun φ hφ e => by simpa only [cutRadius_one] using ho φ hφ e
    · have h3 := IsPicturePoint.floor (V := V) (ρ := cutRadius fun _ => 1) (g := b) hi (e := e) h1
        (by rwa [cutRadius_one])
      rwa [hs, zero_add] at h3
    · have h3 := IsPicturePoint.ceiling (V := V) (ρ := cutRadius fun _ => 1) (g := b) hi (e := e)
        (z := z - V.height) (by rw [cutRadius_one]; linarith) (by linarith)
      rwa [hs, add_sub_cancel] at h3

/-- The feet form two rows. -/
theorem HasLegs.region_feet (h : V.HasLegs m k w b) :
    V.region.feet = rowFeet s m 0 ∪ standardFeet t V.height := by
  rw [V.region_feet, h.handles_eq, rowFeet, zero_add]

/-- Every point of the legs outside the feet belongs to a frame. -/
theorem HasLegs.exists_isFrame (h : V.HasLegs m k w b) {p : Space}
    (hp : p ∈ lowerLegs s m k 0 ∪ upperLegs t V.height 0) (hz : p 2 ∈ Ioo 0 V.height)
    (ho : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 1) :
    ∃ τ ν, V.region.IsFrame id b p τ ν := by
  obtain ⟨i, u, hu⟩ := h.followsLegs.exists_core p ⟨V.mem_region_carrier.2 hz, by
    simp only [mem_iUnion, not_exists]
    exact fun φ hφ e hv => ho φ hφ e (image_mono (closedBall_subset_ball (by norm_num)) hv)⟩ hp
  exact Region.exists_isFrame h.isBandGerm hu

/-- The ribbons of the picture follow the row of feet on the floor. -/
theorem HasLegs.followsRow_floor (h : V.HasLegs m k w b) :
    FollowsRow (V.IsPicturePoint (cutRadius fun _ => 1) b) s m k 0 := by
  have h4 := h.four_le_height
  have hr : rowLegs s m k 0 = lowerLegs s m k 0 ∪ upperLegs s 0 0 := by
    rw [rowLegs, raise_zero, image_id]
  refine ⟨fun p τ ν hp hp2 => ?_, fun p hp ho => ?_⟩
  · rw [sub_zero, abs_le] at hp2
    rw [hr]
    obtain ⟨hf, ho⟩ | ⟨⟨z, hz, i, hi, e, rfl⟩ | ⟨z, hz, i, -, e, rfl⟩, rfl, rfl⟩ :=
      isPicturePoint_one_iff.1 hp
    · refine and_left_comm.1 ⟨fun φ hφ => ho φ (h.region_feet ▸ Or.inl hφ), ?_⟩
      obtain ⟨-, h2, h3⟩ | ⟨h1, -⟩ | ⟨-, -, -, h1, -⟩ := h.followsLegs.of_isFrame _ _ _ hf
      · rw [min_eq_left hp2.2] at h2
        refine ⟨Or.inl ?_, h3⟩
        convert h2 using 1
        ext l
        fin_cases l <;> rfl
      · linarith
      · linarith
    · refine ⟨Or.inr (mem_upperLegs_iff.2 ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, i, hi, e,
        rfl⟩), ?_, 0, 1, one_pos, by simp [PiLp.single_neg]⟩
      rintro φ hφ e' ⟨v, hv, h5⟩
      have h6 := (apply_two_mem_of_mem_rowFeet hφ e' hv).1
      rw [h5, standardFoot_zero_two] at h6
      linarith [hz.2]
    · rw [standardFoot_zero_two] at hp2
      linarith [hz.1]
  · rw [hr] at hp
    obtain hp | hp := hp
    · have ho' : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 1 := by
        rw [h.region_feet]
        rintro φ (hφ | ⟨j, -, rfl⟩) e
        · exact ho φ hφ e
        · rintro ⟨v, hv, rfl⟩
          linarith [(standardFoot_apply_two_mem j V.height e hv).1, hp.1]
      obtain ⟨τ, ν, hf⟩ := h.exists_isFrame (Or.inl hp)
        ⟨pos_of_mem_lowerLegs hp, by linarith [hp.1]⟩ ho'
      exact ⟨τ, ν, isPicturePoint_one_iff.2 (Or.inl ⟨hf, ho'⟩)⟩
    · obtain ⟨z, h1, i, hi, e, rfl⟩ := mem_upperLegs_iff.1 hp
      have h2 := le_abs_sub_of_notMem (ho _ (Or.inl ⟨i, hi, rfl⟩) e)
      rw [sub_zero, abs_of_neg h1.2] at h2
      exact ⟨_, _, isPicturePoint_one_iff.2 (Or.inr ⟨Or.inl ⟨z, ⟨by linarith [h1.1],
        by linarith⟩, i, hi, e, rfl⟩, rfl, rfl⟩)⟩

/-- The ribbons of the picture follow the row of feet on the ceiling. -/
theorem HasLegs.followsRow_ceiling (h : V.HasLegs m k w b) (k₀ : ℕ → ℕ) :
    FollowsRow (V.IsPicturePoint (cutRadius fun _ => 1) b) t 0 k₀ V.height := by
  have h4 := h.four_le_height
  have hr : rowFeet t 0 V.height = standardFeet t V.height := by simp [rowFeet]
  refine ⟨fun p τ ν hp hp2 => ?_, fun p hp ho => ?_⟩
  · rw [abs_le] at hp2
    rw [hr]
    obtain ⟨hf, ho⟩ | ⟨⟨z, hz, i, -, e, rfl⟩ | ⟨z, hz, i, hi, e, rfl⟩, rfl, rfl⟩ :=
      isPicturePoint_one_iff.1 hp
    · refine and_left_comm.1 ⟨fun φ hφ => ho φ (h.region_feet ▸ Or.inr hφ), ?_⟩
      obtain ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨-, -, -, -, h1⟩ := h.followsLegs.of_isFrame _ _ _ hf
      · linarith
      · rw [max_eq_left (by linarith)] at h2
        refine ⟨Or.inr ?_, h3⟩
        convert h2 using 1
        ext l
        fin_cases l <;> rfl
      · linarith
    · rw [standardFoot_zero_two] at hp2
      linarith [hz.2]
    · refine ⟨Or.inl (mem_raise_lowerLegs_iff.2 ⟨z, ⟨by linarith [hz.1], hz.2⟩, i, hi, e,
        rfl⟩), ?_, 0, 1, one_pos, by simp [PiLp.single_neg]⟩
      rintro _ ⟨j, -, rfl⟩ e' ⟨v, hv, h5⟩
      have h6 := (standardFoot_apply_two_mem j V.height e' hv).2
      rw [h5, standardFoot_zero_two] at h6
      linarith [hz.1]
  · rw [hr] at ho
    obtain hp | hp := hp
    · obtain ⟨z, h1, i, hi, e, rfl⟩ := mem_raise_lowerLegs_iff.1 hp
      have h2 := le_abs_sub_of_notMem (ho _ ⟨i, hi, rfl⟩ e)
      rw [abs_of_pos (sub_pos.2 h1.1)] at h2
      exact ⟨_, _, isPicturePoint_one_iff.2 (Or.inr ⟨Or.inr ⟨z, ⟨by linarith, h1.2⟩, i, hi, e, rfl⟩,
        rfl, rfl⟩)⟩
    · have ho' : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 1 := by
        rw [h.region_feet]
        rintro φ (hφ | hφ) e
        · rintro ⟨v, hv, rfl⟩
          linarith [(apply_two_mem_of_mem_rowFeet hφ e hv).2, hp.1]
        · exact ho φ hφ e
      obtain ⟨τ, ν, hf⟩ := h.exists_isFrame (Or.inr hp)
        ⟨by linarith [hp.1], lt_of_mem_upperLegs hp⟩ ho'
      exact ⟨τ, ν, isPicturePoint_one_iff.2 (Or.inl ⟨hf, ho'⟩)⟩

/-- Above the feet on the floor and below those on the ceiling the ribbons of the picture run in
vertical lines. -/
theorem HasLegs.isVerticalAt (h : V.HasLegs m k w b) :
    IsVerticalAt (V.IsPicturePoint (cutRadius fun _ => 1) b) 1 ∧
    IsVerticalAt (V.IsPicturePoint (cutRadius fun _ => 1) b) (V.height - 1) := by
  have h4 := h.four_le_height
  have hG := finite_range fun e : Strand s m t k × Bool => e.1.place e.2
  have hq : ∀ {p : Space} {z : ℝ}, !₂[p 0, p 1, z] ∈ lowerLegs s m k 0 ∪ upperLegs t V.height 0 →
      7 / 8 ≤ z → z ≤ V.height - 7 / 8 →
        p 1 = 0 ∧ p 0 ∈ range fun e : Strand s m t k × Bool => e.1.place e.2 :=
    fun {p z} hp h1 h2 => ⟨(bounds_of_mem_legs hp).1,
      exists_place_eq (p := !₂[p 0, p 1, z]) hp h1 h2⟩
  have hf : ∀ {p τ ν : Space}, V.IsPicturePoint (cutRadius fun _ => 1) b p τ ν → 0 < p 2 →
      p 2 < V.height → V.region.IsFrame id b p τ ν := by
    intro p τ ν hp h1 h2
    obtain hf | ⟨⟨z, hz, i, -, e, rfl⟩ | ⟨z, hz, i, -, e, rfl⟩, -⟩ := isPicturePoint_one_iff.1 hp
    · exact hf.1
    · rw [standardFoot_zero_two] at h1
      linarith [hz.2]
    · rw [standardFoot_zero_two] at h2
      linarith [hz.1]
  refine ⟨⟨1 / 10, by norm_num, _, hG, fun p τ ν hp hz => ?_⟩,
    ⟨1 / 10, by norm_num, _, hG, fun p τ ν hp hz => ?_⟩⟩ <;> rw [abs_lt] at hz
  · obtain ⟨-, h2, h3⟩ | ⟨h1, -⟩ | ⟨-, -, -, h1, -⟩ :=
      h.followsLegs.of_isFrame _ _ _ (hf hp (by linarith) (by linarith))
    · have h5 := hq (Or.inl h2) (le_min (by linarith) (by norm_num))
        ((min_le_right _ _).trans (by linarith))
      exact ⟨h5.1, h5.2, h3⟩
    · linarith
    · linarith
  · obtain ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨-, -, -, -, h1⟩ :=
      h.followsLegs.of_isFrame _ _ _ (hf hp (by linarith) (by linarith))
    · linarith
    · have h5 := hq (Or.inr h2) (le_max_of_le_right (by linarith))
        (max_le (by linarith) (by linarith))
      exact ⟨h5.1, h5.2, h3⟩
    · linarith

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
