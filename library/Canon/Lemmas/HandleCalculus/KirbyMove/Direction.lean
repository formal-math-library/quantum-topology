/-
The direction in which a band sum runs along one of its knots.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Kirby.BandSumArcs

/-!
# A band sum runs along each knot in one direction

* `HandleCalculus.BandDirection.exists_flip`: a closed curve that contains another one except an
  open arc, and avoids that arc, runs along it either in its direction or against it.
-/

open Set

noncomputable section

namespace HandleCalculus.BandDirection

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- A continuous function on `[0, 1]` with values in the multiples of `2π` is constant. -/
theorem eq_of_int_valued {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f t = k * (2 * Real.pi)) : f 0 = f 1 := by
  by_contra hne
  obtain ⟨k, hk⟩ := h 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨l, hl⟩ := h 1 (right_mem_Icc.2 zero_le_one)
  have hπ := Real.pi_pos
  have hkl : k ≠ l := fun e => hne (by rw [hk, hl, e])
  -- a value half a step away from `f 0`, between the values at the ends
  have hmid : ∃ y ∈ uIcc (f 0) (f 1), y = f 0 + Real.pi ∨ y = f 0 - Real.pi := by
    rcases lt_or_gt_of_ne hkl with h' | h'
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h'
      exact ⟨f 0 + Real.pi, mem_uIcc_of_le (by linarith) (by rw [hk, hl]; nlinarith), Or.inl rfl⟩
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h'
      exact ⟨f 0 - Real.pi, mem_uIcc_of_ge (by rw [hk, hl]; nlinarith) (by linarith), Or.inr rfl⟩
  obtain ⟨y, hy, hy'⟩ := hmid
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) hy
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨m, hm⟩ := h t ht
  rcases hy' with h1 | h1 <;> rw [hm, hk] at h1
  · have h2 : (2 * (m - k) : ℝ) = 1 := mul_right_cancel₀ hπ.ne' (by linear_combination h1)
    have : (2 * (m - k) : ℤ) = 1 := by exact_mod_cast h2
    omega
  · have h2 : (2 * (k - m) : ℝ) = 1 := mul_right_cancel₀ hπ.ne' (by linear_combination -h1)
    have : (2 * (k - m) : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- **One direction along an arc.**  Let `K` and `K₁` be simple closed curves of period `2π` and
`e` an arc on `K₁` such that `K` contains `K₁` outside the open arc and avoids the open arc.
Then, after reversing `K₁` or not, `K` runs along `K₁` in its direction. -/
theorem exists_flip {K K₁ e : ℝ → E} (hK : Continuous K)
    (hKp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hK₁ : Continuous K₁)
    (hK₁p : Function.Periodic K₁ (2 * Real.pi))
    (hK₁i : ∀ s t, K₁ s = K₁ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (he : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ range K₁)
    (hsub : range K₁ \ e '' Ioo 0 1 ⊆ range K) (havoid : Disjoint (range K) (e '' Ioo 0 1)) :
    ∃ δ : Bool, ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (Knot.Link.flip δ (ν t))) → μ 0 ≤ μ 1 := by
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨s₁, s₂, h12, h21, hgap, harc⟩ :=
    Kirby.exists_arc_of_injOn hK₁ hK₁p hK₁i he hei hmem
  -- a lift of the arc to the parameters of `K`
  have hc : Continuous fun s : ℝ => K₁ (projIcc s₁ s₂ h12.le s) :=
    hK₁.comp continuous_projIcc.subtype_val
  obtain ⟨Φ, hΦ, hΦe⟩ := Knot.Link.exists_continuous_lift_of_range_subset hK hKp hKi hc (by
    rintro _ ⟨s, rfl⟩
    exact hsub ⟨mem_range_self _, harc _ (projIcc s₁ s₂ h12.le s).2⟩)
  have hΦe' : ∀ s ∈ Icc s₁ s₂, K (Φ s) = K₁ s := fun s hs => by
    have := hΦe s
    rw [projIcc_of_mem h12.le hs] at this
    exact this.symm
  have hΦi : InjOn Φ (Icc s₁ s₂) := by
    intro s hs s' hs' h
    obtain ⟨k, hk⟩ := hK₁i s s' (by rw [← hΦe' s hs, ← hΦe' s' hs', h])
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact Kirby.ne_int_mul_two_pi_of_neg (by linarith [hs.1, hs'.2]) (by linarith) k hk
    · exact Kirby.ne_int_mul_two_pi_of_pos (by linarith) (by linarith [hs.2, hs'.1]) k hk
  -- curves along `K₁` that stay in `K` stay on translates of the arc
  have key : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν t)) →
      ∃ x y : ℝ, x ∈ Icc s₁ s₂ ∧ y ∈ Icc s₁ s₂ ∧ x < y ∧ μ 1 - μ 0 = Φ y - Φ x := by
    intro μ ν hμ hν hνm h
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ (ν 0) s₁
    simp only [zsmul_eq_mul] at hk
    set ν' : ℝ → ℝ := fun t => ν t - k * (2 * Real.pi) with hν'
    have hν'c : ContinuousOn ν' (Icc 0 1) := hν.sub continuousOn_const
    have hν'm : StrictMonoOn ν' (Icc 0 1) := fun a ha b hb hab =>
      sub_lt_sub_right (hνm ha hb hab) _
    have hK' : ∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν' t) := fun t ht =>
      (h t ht).trans (hK₁p.sub_int_mul_eq k).symm
    have hno : ∀ x ∈ Icc (ν' 0) (ν' 1), K₁ x ∉ e '' Ioo 0 1 := fun x hx hxe => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hν'c hx
      exact Set.disjoint_left.1 havoid ⟨μ t, hK' t ht⟩ hxe
    -- the curve does not enter the gap
    have hle : ν' 1 ≤ s₂ := by
      by_contra hlt
      push Not at hlt
      set a := max s₂ (ν' 0) with ha
      set b := min (s₁ + 2 * Real.pi) (ν' 1) with hb
      have hν01 : ν' 0 < ν' 1 := hν'm h0 h1 one_pos
      have hab : a < b := max_lt (lt_min h21 hlt) (lt_min hk.2 hν01)
      have hval : ∀ x ∈ Icc a b, K₁ x = e 0 ∨ K₁ x = e 1 := by
        intro x hx
        obtain ⟨t, ht, hte⟩ := hgap x ⟨(le_max_left _ _).trans hx.1,
          hx.2.trans (min_le_left _ _)⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact Or.inl hte.symm
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact Or.inr hte.symm
        exact absurd ⟨t, ⟨ht0, ht1⟩, hte⟩
          (hno x ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩)
      have hba : b - a < 2 * Real.pi := by
        have := le_max_left s₂ (ν' 0)
        have := min_le_left (s₁ + 2 * Real.pi) (ν' 1)
        linarith
      have hinj : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → K₁ x ≠ K₁ y := by
        intro x hx y hy hxy he'
        obtain ⟨m, hm⟩ := hK₁i x y he'
        exact Kirby.ne_int_mul_two_pi_of_neg (by linarith [hx.1, hy.2]) (by linarith) m hm
      have hA : a ∈ Icc a b := left_mem_Icc.2 hab.le
      have hB : b ∈ Icc a b := right_mem_Icc.2 hab.le
      have hC : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
      have e1 := hinj a hA b hB hab
      have e2 := hinj a hA _ hC (by linarith)
      have e3 := hinj _ hC b hB (by linarith)
      rcases hval a hA with u | u <;> rcases hval b hB with v | v <;>
        rcases hval _ hC with w | w <;>
          first | exact e1 (u.trans v.symm) | exact e2 (u.trans w.symm) | exact e3 (w.trans v.symm)
    have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, ν' t ∈ Icc s₁ s₂ := fun t ht =>
      ⟨hk.1.trans (hν'm.monotoneOn h0 ht ht.1), (hν'm.monotoneOn ht h1 ht.2).trans hle⟩
    have hconst := eq_of_int_valued (f := fun t => μ t - Φ (ν' t))
      (hμ.sub (hΦ.comp_continuousOn hν'c))
      (fun t ht => hKi _ _ ((hK' t ht).trans (hΦe' _ (hmem' t ht)).symm))
    exact ⟨ν' 0, ν' 1, hmem' 0 h0, hmem' 1 h1, hν'm h0 h1 one_pos, by linarith⟩
  rcases hΦ.continuousOn.strictMonoOn_of_injOn_Icc' h12.le hΦi with hm | ha
  · refine ⟨false, fun μ ν hμ hν hνm h => ?_⟩
    obtain ⟨x, y, hx, hy, hxy, hd⟩ := key μ ν hμ hν hνm h
    linarith [hm hx hy hxy]
  · refine ⟨true, fun μ ν hμ hν hνm h => ?_⟩
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨x, y, hx, hy, hxy, hd⟩ := key (fun t => μ (1 - t)) (fun t => -ν (1 - t))
      (hμ.comp (by fun_prop) hr) (hν.comp (by fun_prop) hr).neg
      (fun a ha b hb hab => neg_lt_neg (hνm (hr hb) (hr ha) (by linarith)))
      (fun t ht => h _ (hr ht))
    simp only [sub_self, sub_zero] at hd
    linarith [ha hx hy hxy]

end HandleCalculus.BandDirection
