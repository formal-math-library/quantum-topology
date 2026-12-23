import Canon.Lemmas.SimplyConnectedFour.Position.FingerMove
import Canon.Lemmas.SimplyConnectedFour.Position.FingerShift
import Canon.Published3.FourManifold.FingerMove

/-!
# Charts of finger moves

The proofs use other coordinates for a finger move: the surface that is crossed is the plane `x = 0`
of `ℂ × ℂ`, and the one that is moved lies at the distance `1` from it and is pushed to the distance
`-1`. The two kinds of charts of a finger move are the same.

## Main results

* `Published3.Links.FingerMove.isFingerChart_iff`: charts whose profile crosses the height of the
  other surface twice.
* `Published3.Links.FingerMove.isFingerChart_fingerProfile_iff`: charts with the profile of the
  proofs.
-/

open Set Topology SimplyConnectedFour SimplyConnectedFour.Finger

namespace Published3.Links.FingerMove

/-- The change of coordinates from the official charts to those of the proofs. -/
def coordinates : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun p := (⟨1 - p.2.re, p.1.im⟩, ⟨p.2.im, p.1.re⟩)
  invFun q := (⟨q.2.im, q.1.im⟩, ⟨1 - q.1.re, q.2.re⟩)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_mk (by fun_prop) (by fun_prop)).prodMk
    (continuous_mk (by fun_prop) (by fun_prop))
  continuous_invFun := (continuous_mk (by fun_prop) (by fun_prop)).prodMk
    (continuous_mk (by fun_prop) (by fun_prop))

theorem fst_coordinates_eq_zero_iff (p : ℂ × ℂ) :
    (coordinates p).1 = 0 ↔ p.1.im = 0 ∧ p.2.re = 1 := by
  refine Complex.ext_iff.trans ?_
  change 1 - p.2.re = 0 ∧ p.1.im = 0 ↔ _
  rw [sub_eq_zero, eq_comm, and_comm]

theorem coordinates_mem_graph_iff (c : ℝ) (p : ℂ × ℂ) :
    (coordinates p).2.re = 0 ∧ (coordinates p).1.re = c ↔ p.2 = (1 - c : ℝ) := by
  refine .trans ?_ Complex.ext_iff.symm
  change p.2.im = 0 ∧ 1 - p.2.re = c ↔ p.2.re = 1 - c ∧ p.2.im = 0
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

variable {M : Type*} [TopologicalSpace M] {A B C : Set M} {k : ℝ → ℝ → ℝ} {e : ℂ × ℂ → M}

/-- A profile that crosses zero twice gives an official profile. -/
theorem isFingerProfile (hk : IsProfile k)
    (h0 : ∃ a b : ℝ, a < b ∧ {x | k 0 x < 0} = Ioo a b ∧ {x | k 0 x ≤ 0} = Icc a b) :
    FourManifold.IsFingerProfile fun z => 1 - k z.im z.re where
  continuous := continuous_const.sub
    (hk.continuous.comp (Complex.continuous_im.prodMk Complex.continuous_re))
  hasCompactSupport := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 8) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [hk.eq_one _ _ (by by_contra! h'; linarith), sub_self]
  exists_interval := by
    obtain ⟨a, b, hab, h1, h2⟩ := h0
    refine ⟨a, b, hab, h1 ▸ ext fun x => ?_, h2 ▸ ext fun x => ?_⟩
    · change 1 < 1 - k 0 x ↔ k 0 x < 0
      constructor <;> intro h <;> linarith
    · change 1 ≤ 1 - k 0 x ↔ k 0 x ≤ 0
      constructor <;> intro h <;> linarith

/-- **Finger charts.** A chart of the proofs whose profile crosses zero twice is an official chart
after the change of coordinates, and conversely. -/
theorem isFingerChart_iff (hk : IsProfile k) (h1 : ∀ y, |y| ≤ 1 / 2 → k y 0 = -1)
    (h0 : ∃ a b : ℝ, a < b ∧ {x | k 0 x < 0} = Ioo a b ∧ {x | k 0 x ≤ 0} = Icc a b) :
    Finger.IsFingerChart A B C k e ↔
      FourManifold.IsFingerChart A B C (fun z => 1 - k z.im z.re) (e ∘ coordinates) := by
  constructor
  · intro h
    refine ⟨h.isOpenEmbedding.comp coordinates.isOpenEmbedding, isFingerProfile hk h0,
      fun z w => (h.mem_fst _).trans (fst_coordinates_eq_zero_iff (z, w)), fun z w => ?_,
      fun z w => (h.mem_pushed _).trans (coordinates_mem_graph_iff _ (z, w)),
      fun p hp => h.mem_iff_of_notMem p ?_⟩
    · simpa using (h.mem_snd _).trans (coordinates_mem_graph_iff 1 (z, w))
    · rintro ⟨q, -, rfl⟩
      exact hp ⟨coordinates.symm q, by simp⟩
  · intro h
    have hB : ∀ z, e z ∈ B ↔ z.2.re = 0 ∧ z.1.re = 1 := fun q => by
      obtain ⟨⟨z, w⟩, rfl⟩ := coordinates.surjective q
      refine (h.mem_before z w).trans (.trans ?_ (coordinates_mem_graph_iff 1 (z, w)).symm)
      simp
    have hC : ∀ z, e z ∈ C ↔ z.2.re = 0 ∧ z.1.re = k z.1.im z.2.im := fun q => by
      obtain ⟨⟨z, w⟩, rfl⟩ := coordinates.surjective q
      exact (h.mem_after z w).trans (coordinates_mem_graph_iff _ (z, w)).symm
    refine ⟨?_, hk, h1, fun q => ?_, hB, hC, fun x hx => ?_⟩
    · simpa [Function.comp_assoc] using h.isOpenEmbedding.comp coordinates.symm.isOpenEmbedding
    · obtain ⟨⟨z, w⟩, rfl⟩ := coordinates.surjective q
      exact (h.mem_crossed z w).trans (fst_coordinates_eq_zero_iff (z, w)).symm
    · by_cases hr : x ∈ range e
      · obtain ⟨q, rfl⟩ := hr
        have hq : q ∉ box := fun hq => hx (mem_image_of_mem e hq)
        rw [hB, hC]
        refine and_congr_right fun h2 => ?_
        by_cases h4 : 4 < |q.1.im| ∨ 4 < |q.2.im|
        · rw [hk.eq_one _ _ h4]
        · have h50 : 50 < |q.1.re| := by
            by_contra! h50
            exact hq ⟨h50, by by_contra! h; exact h4 (Or.inl h), by simp [h2],
              by by_contra! h; exact h4 (Or.inr h)⟩
          have hk1 := hk.abs_le q.1.im q.2.im
          constructor <;> intro h' <;> rw [h'] at h50
          · linarith
          · norm_num at h50
      · exact h.mem_iff_of_notMem_range x (by rwa [coordinates.surjective.range_comp])

/-- The profile of the proofs crosses zero twice, at `-2` and `2`. -/
theorem fingerProfile_interval : {x | fingerProfile 0 x < 0} = Ioo (-2) 2 ∧
    {x | fingerProfile 0 x ≤ 0} = Icc (-2) 2 := by
  have hc : Continuous (fingerProfile 0) := isProfile_fingerProfile.continuous.uncurry_left 0
  have habs : ∀ x, fingerProfile 0 |x| = fingerProfile 0 x := fun x => by
    rcases abs_choice x with h | h <;> rw [h]
    unfold fingerProfile
    rw [neg_neg, mul_comm (slope (-x))]
  have hneg : ∀ x, 0 ≤ x → x < 2 → fingerProfile 0 x < 0 := fun x hx hx' => by
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx hc.continuousOn
      ⟨(fingerProfile_zero (by simp)).trans_le (by norm_num), h⟩
    rcases fingerProfile_eq_zero hy0 with rfl | rfl
    · exact absurd hy.2 (not_le.2 hx')
    · exact absurd hy.1 (by norm_num)
  have hpos : ∀ x, 2 < x → 0 < fingerProfile 0 x := fun x hx => by
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (le_max_left x 3) hc.continuousOn
      ⟨h, zero_le_one.trans_eq (fingerProfile_eq_one (Or.inr ((le_max_right x 3).trans
        (le_abs_self _)))).symm⟩
    rcases fingerProfile_eq_zero hy0 with rfl | rfl
    · exact absurd hy.1 (not_le.2 hx)
    · linarith [hy.1]
  have hzero : fingerProfile 0 2 = 0 := by
    rw [fingerProfile_near (s := 1) (by simp) (Or.inl rfl) (by norm_num)]
    norm_num
  constructor <;> ext x
  · change fingerProfile 0 x < 0 ↔ -2 < x ∧ x < 2
    rw [← abs_lt, ← habs]
    refine ⟨fun h => ?_, hneg _ (abs_nonneg x)⟩
    by_contra! h2
    rcases h2.eq_or_lt with h2 | h2
    · exact h.ne (h2 ▸ hzero)
    · exact lt_asymm h (hpos _ h2)
  · change fingerProfile 0 x ≤ 0 ↔ -2 ≤ x ∧ x ≤ 2
    rw [← abs_le, ← habs]
    refine ⟨fun h => not_lt.1 fun h2 => not_lt.2 h (hpos _ h2), fun h => ?_⟩
    rcases h.eq_or_lt with h2 | h2
    · exact (h2 ▸ hzero).le
    · exact (hneg _ (abs_nonneg x) h2).le

/-- **The finger charts of the proofs** are the official ones with their profile. -/
theorem isFingerChart_fingerProfile_iff : Finger.IsFingerChart A B C fingerProfile e ↔
    FourManifold.IsFingerChart A B C (fun z => 1 - fingerProfile z.im z.re) (e ∘ coordinates) :=
  isFingerChart_iff isProfile_fingerProfile
    (fun _ hy => fingerProfile_zero (hy.trans (by norm_num)))
    ⟨-2, 2, by norm_num, fingerProfile_interval⟩

end Published3.Links.FingerMove
