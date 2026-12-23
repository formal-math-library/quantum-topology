/-
The germ of a transition of charts at a general point of a common line.
-/
import Canon.Lemmas.HandleCalculus.LineField.Transition

/-!
# Transitions along a line

If two PL charts of a space share a segment of the second axis, then near all but finitely many
points of the segment their transition moves points along the axis affinely and is, across it, a
homogeneous injective map.

## Main results

* `HandleCalculus.LineField.exists_line_germ`: the germ at a general point.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

/-- An affine form on a line is constant, or vanishes at one point at most. -/
theorem affineForm_line {n : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (e : Fin n → ℝ) (t : ℝ) :
    l (t • e) = l 0 + t * l.linear e := by
  have := congrFun l.decomp (t • e)
  simp only [Pi.add_apply, map_smul, smul_eq_mul] at this
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : (Fin 4 → ℝ) → E}

/-- At a general point of the shared segment the transition from the chart `h` to the chart `g` is
a translation along the line times a homogeneous injective map. -/
theorem exists_line_germ (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (hh : IsPLEmbeddingOn (Icc (-1) 1) h) {e : Fin 4 → ℝ} (he : e ≠ 0) {a b : ℝ} (hab : a < b)
    (hin : ∀ t ∈ Ioo a b, ∀ᶠ p in 𝓝 (t • e), p ∈ Icc (-1) 1 ∧ h p ∈ g '' Icc (-1) 1)
    (hline : ∀ t ∈ Ioo a b, ∃ τ : ℝ, τ • e ∈ Icc (-1) 1 ∧ g (τ • e) = h (t • e)) :
    ∃ t₀ ∈ Ioo a b, ∃ ρ > (0 : ℝ), ∃ (τ₀ c : ℝ) (Y : (Fin 4 → ℝ) → Fin 4 → ℝ),
      c ≠ 0 ∧ ContinuousOn Y (Metric.closedBall 0 ρ) ∧ InjOn Y (Metric.closedBall 0 ρ) ∧
        (∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ, ∀ k ∈ Icc (0 : ℝ) 1, Y (k • y) = k • Y y) ∧
        (∀ y v, (∀ k ∈ Icc (0 : ℝ) 1, y + k • v ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ) →
          ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ u, ∀ k ∈ Icc 0 δ, Y (y + k • v) = Y y + k • u) ∧
        ∀ t, |t| ≤ ρ → ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ,
          (t₀ + t) • e + y ∈ Icc (-1) 1 ∧ (τ₀ + c * t) • e + Y y ∈ Icc (-1) 1 ∧
            h ((t₀ + t) • e + y) = g ((τ₀ + c * t) • e + Y y) := by
  classical
  obtain ⟨m, C, A, hCA⟩ := exists_pieces hh hg
  -- a point of the segment at which no form changes its sign
  obtain ⟨t₀, ht₀, hgen⟩ : ∃ t₀ ∈ Ioo a b, ∀ i, ∀ l ∈ C i, l (t₀ • e) = 0 → l.linear e = 0 := by
    let bad : Finset ℝ := Finset.univ.biUnion fun i ↦ (C i).image fun l ↦ -(l 0) / l.linear e
    obtain ⟨t₀, ht₀, hbad⟩ := ((Ioo_infinite hab).sdiff bad.finite_toSet).nonempty
    refine ⟨t₀, ht₀, fun i l hl h0 ↦ ?_⟩
    by_contra hne
    refine hbad (Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨l, hl, ?_⟩⟩))
    rw [affineForm_line] at h0
    field_simp
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hin t₀ ht₀)
  set U := Metric.ball (t₀ • e) r
  have hUc : U ⊆ Icc (-1) 1 := fun p hp ↦ (hball hp).1
  obtain ⟨hcov, hval⟩ := hCA U Metric.isOpen_ball hUc fun p hp ↦ (hball hp).2
  -- the forms that do not vanish at the point keep their signs nearby
  have hsign : ∀ᶠ d in 𝓝 (0 : Fin 4 → ℝ), ∀ i, ∀ l ∈ C i,
      (0 < l (t₀ • e) → 0 < l (t₀ • e + d)) ∧ (l (t₀ • e) < 0 → l (t₀ • e + d) < 0) := by
    refine eventually_all.2 fun i ↦ (eventually_all_finset (C i)).2 fun l _ ↦ ?_
    have hc : ContinuousAt (fun d ↦ l (t₀ • e + d)) 0 :=
      (l.continuous_of_finiteDimensional.comp (continuous_const_add _)).continuousAt
    refine Eventually.and ?_ ?_
    · by_cases h0 : 0 < l (t₀ • e)
      · exact (hc.eventually (Ioi_mem_nhds (by simpa using h0))).mono fun d hd _ ↦ hd
      · exact Eventually.of_forall fun d h ↦ absurd h h0
    · by_cases h0 : l (t₀ • e) < 0
      · exact (hc.eventually (Iio_mem_nhds (by simpa using h0))).mono fun d hd _ ↦ hd
      · exact Eventually.of_forall fun d h ↦ absurd h h0
  obtain ⟨r₁, hr₁, hsign⟩ := Metric.eventually_nhds_iff.1 hsign
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 he
  set ρ := min r r₁ / (2 * (1 + ‖e‖)) with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef]; positivity
  have hsmall : ∀ t, |t| ≤ ρ → ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ,
      ‖t • e + y‖ < r ∧ ‖t • e + y‖ < r₁ := by
    intro t ht y hy
    have h1 : ‖t • e + y‖ ≤ ρ * ‖e‖ + ρ := (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]; gcongr) (mem_closedBall_zero_iff.1 hy))
    have h2 : ρ * (2 * (1 + ‖e‖)) = min r r₁ := div_mul_cancel₀ _ (by positivity)
    have h3 := min_le_left r r₁
    have h4 := min_le_right r r₁
    constructor <;> nlinarith
  have hU : ∀ t, |t| ≤ ρ → ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ,
      (t₀ + t) • e + y ∈ U := fun t ht y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm, show (t₀ + t) • e + y - t₀ • e = t • e + y by
      rw [add_smul]; abel]
    exact (hsmall t ht y hy).1
  -- whether a point lies in a piece depends only on its part across the line
  let cone : Fin m → (Fin 4 → ℝ) → Prop := fun i y ↦ (∀ l ∈ C i, 0 ≤ l (t₀ • e)) ∧
    ∀ l ∈ C i, l (t₀ • e) = 0 → 0 ≤ l.linear y
  have hpiece : ∀ i, ∀ t, |t| ≤ ρ → ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ,
      (∀ l ∈ C i, 0 ≤ l ((t₀ + t) • e + y)) ↔ cone i y := by
    intro i t ht y hy
    have hd : ∀ l ∈ C i, (0 < l (t₀ • e) → 0 < l ((t₀ + t) • e + y)) ∧
        (l (t₀ • e) < 0 → l ((t₀ + t) • e + y) < 0) := fun l hl ↦ by
      rw [add_smul, add_assoc]
      exact hsign (by simpa [dist_eq_norm] using (hsmall t ht y hy).2) i l hl
    have hz : ∀ l ∈ C i, l (t₀ • e) = 0 → l ((t₀ + t) • e + y) = l.linear y := by
      intro l hl h0
      rw [show (t₀ + t) • e + y = (t • e + y) +ᵥ t₀ • e by rw [vadd_eq_add, add_smul]; abel,
        AffineMap.map_vadd, vadd_eq_add, h0, add_zero, map_add, map_smul, hgen i l hl h0,
        smul_zero, zero_add]
    constructor
    · intro hp
      refine ⟨fun l hl ↦ not_lt.1 fun h0 ↦ ((hd l hl).2 h0).not_ge (hp l hl),
        fun l hl h0 ↦ hz l hl h0 ▸ hp l hl⟩
    · rintro ⟨hp, hp'⟩ l hl
      rcases (hp l hl).eq_or_lt with h0 | h0
      · rw [hz l hl h0.symm]; exact hp' l hl h0.symm
      · exact ((hd l hl).1 h0).le
  have h00 : (0 : Fin 4 → ℝ) ∈ Metric.closedBall 0 ρ := Metric.mem_closedBall_self hρ.le
  have hexists : ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ, ∃ i, cone i y := fun y hy ↦ by
    obtain ⟨i, hi⟩ := hcov _ (hU 0 (by simp [hρ.le]) y hy)
    exact ⟨i, (hpiece i 0 (by simp [hρ.le]) y hy).1 hi⟩
  let T : (Fin 4 → ℝ) → Fin 4 → ℝ := fun p ↦ invFunOn g (Icc (-1) 1) (h p)
  have hTA : ∀ i y, cone i y → ∀ t, |t| ≤ ρ → y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ →
      T ((t₀ + t) • e + y) = A i (t₀ • e) + (t • (A i).linear e + (A i).linear y) := by
    intro i y hi t ht hy
    rw [show T ((t₀ + t) • e + y) = A i ((t₀ + t) • e + y) from
      hval i _ (hU t ht y hy) ((hpiece i t ht y hy).2 hi),
      show (t₀ + t) • e + y = (t • e + y) +ᵥ t₀ • e by rw [vadd_eq_add, add_smul]; abel,
      AffineMap.map_vadd, vadd_eq_add, map_add, map_smul]
    abel
  have hcone0 : ∀ i y, cone i y → cone i 0 := fun i y hi ↦ ⟨hi.1, fun l _ _ ↦ by simp⟩
  obtain ⟨τ₀, hτ₀, hτh⟩ := hline t₀ ht₀
  have hT0 : T (t₀ • e) = τ₀ • e := by
    show invFunOn g (Icc (-1) 1) (h (t₀ • e)) = _
    rw [← hτh, hg.1.leftInvOn_invFunOn hτ₀]
  obtain ⟨t₁, ht₁, ht₁ρ, ht₁b⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ ρ ∧ t₀ + t₁ < b := by
    refine ⟨min ρ ((b - t₀) / 2), lt_min hρ (by linarith [ht₀.2]), min_le_left _ _, ?_⟩
    linarith [min_le_right ρ ((b - t₀) / 2), ht₀.2]
  obtain ⟨τ₁, hτ₁, hτh₁⟩ := hline (t₀ + t₁) ⟨by linarith [ht₀.1], ht₁b⟩
  have hT1 : T ((t₀ + t₁) • e) = τ₁ • e := by
    show invFunOn g (Icc (-1) 1) (h ((t₀ + t₁) • e)) = _
    rw [← hτh₁, hg.1.leftInvOn_invFunOn hτ₁]
  set c := (τ₁ - τ₀) / t₁
  have hA : ∀ i y, cone i y → A i (t₀ • e) = τ₀ • e ∧ (A i).linear e = c • e := by
    intro i y hi
    have e0 := hTA i 0 (hcone0 i y hi) 0 (by simp [hρ.le]) h00
    simp only [add_zero, zero_smul, map_zero, hT0] at e0
    refine ⟨e0.symm, ?_⟩
    have e1 := hTA i 0 (hcone0 i y hi) t₁ (by rw [abs_of_pos ht₁]; exact ht₁ρ) h00
    simp only [add_zero, map_zero, hT1, ← e0] at e1
    rw [show c • e = t₁⁻¹ • ((τ₁ - τ₀) • e) by
      rw [smul_smul]; congr 1; simp [c, div_eq_inv_mul],
      sub_smul, e1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₁.ne', one_smul]
  let Y : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ T (t₀ • e + y) - τ₀ • e
  have hY : ∀ i y, cone i y → y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ →
      Y y = (A i).linear y := by
    intro i y hi hy
    have := hTA i y hi 0 (by simp [hρ.le]) hy
    simp only [add_zero, zero_smul, zero_add] at this
    show T (t₀ • e + y) - τ₀ • e = _
    rw [this, (hA i y hi).1, add_sub_cancel_left]
  have hformula : ∀ t, |t| ≤ ρ → ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ,
      T ((t₀ + t) • e + y) = (τ₀ + c * t) • e + Y y := by
    intro t ht y hy
    obtain ⟨i, hi⟩ := hexists y hy
    rw [hTA i y hi t ht hy, (hA i y hi).1, (hA i y hi).2, hY i y hi hy, add_smul, smul_smul,
      mul_comm t c, add_assoc]
  have hcube : ∀ t, |t| ≤ ρ → ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ,
      T ((t₀ + t) • e + y) ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
        g (T ((t₀ + t) • e + y)) = h ((t₀ + t) • e + y) := fun t ht y hy ↦ by
    have hmem := (hball (hU t ht y hy)).2
    exact ⟨invFunOn_mem hmem, invFunOn_eq hmem⟩
  have h0 : |(0 : ℝ)| ≤ ρ := by simp [hρ.le]
  refine ⟨t₀, ht₀, ρ, hρ, τ₀, c, Y, ?_, ?_, ?_, ?_, ?_, fun t ht y hy ↦
    ⟨hUc (hU t ht y hy), hformula t ht y hy ▸ (hcube t ht y hy).1,
      hformula t ht y hy ▸ (hcube t ht y hy).2.symm⟩⟩
  · intro hc0
    have h1 := hformula ρ (by simp [abs_of_pos hρ]) 0 h00
    have h2 := hformula 0 h0 0 h00
    simp only [hc0, zero_mul] at h1 h2
    have e1 := (hcube ρ (by simp [abs_of_pos hρ]) 0 h00).2
    rw [h1, ← h2, (hcube 0 h0 0 h00).2] at e1
    have := hh.1 (hUc (hU 0 h0 0 h00)) (hUc (hU ρ (by simp [abs_of_pos hρ]) 0 h00)) e1
    simp only [add_zero, add_smul] at this
    rcases smul_eq_zero.1 (add_eq_left.1 this.symm) with h | h
    · exact hρ.ne' h
    · exact he h
  · refine ((ContinuousOn.comp (g := fun p ↦ invFunOn g (Icc (-1) 1) p) (t := g '' Icc (-1) 1) ?_ ?_ fun y hy ↦ ?_).sub
      continuousOn_const).congr fun y _ ↦ rfl
    · exact hg.continuousOn_invFunOn isCompact_Icc
    · exact (hh.continuousOn.comp (continuous_const_add (t₀ • e)).continuousOn fun y hy ↦ by
        simpa using hUc (hU 0 h0 y hy))
    · have := (hball (hU 0 h0 y hy)).2
      simpa using this
  · intro y hy y' hy' he'
    replace he' : T (t₀ • e + y) = T (t₀ • e + y') := sub_left_injective he'
    have h1 := (hcube 0 h0 y hy).2
    have h2 := (hcube 0 h0 y' hy').2
    simp only [add_zero] at h1 h2
    rw [he', h2] at h1
    have := hh.1 (by simpa using hUc (hU 0 h0 y' hy')) (by simpa using hUc (hU 0 h0 y hy)) h1
    exact (add_left_cancel this).symm
  · intro y hy k hk
    obtain ⟨i, hi⟩ := hexists y hy
    have hki : cone i (k • y) := ⟨hi.1, fun l hl h0 ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_nonneg hk.1 (hi.2 l hl h0)⟩
    have hky : k • y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hk.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hk.2).trans (mem_closedBall_zero_iff.1 hy)
    rw [hY i _ hki hky, hY i y hi hy, map_smul]
  · intro y v hyv
    -- one piece contains an initial piece of the segment
    have : ∃ i, ∃ᶠ k in 𝓝[>] (0 : ℝ), k ≤ 1 ∧ cone i (y + k • v) := by
      by_contra hno
      simp only [not_exists, not_frequently] at hno
      obtain ⟨k, hk, hk'⟩ := ((eventually_all.2 hno).and
        (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Subset.rfl)).exists
      obtain ⟨i, hi⟩ := hexists _ (hyv k ⟨hk'.1.le, hk'.2⟩)
      exact hk i ⟨hk'.2, hi⟩
    obtain ⟨i, hi⟩ := this
    have hy0 : cone i y := by
      refine ⟨(hi.exists).choose_spec.2.1, fun l hl h0 ↦ ?_⟩
      by_contra hneg
      obtain ⟨k, ⟨-, hk⟩, hlt⟩ := (hi.and_eventually
        ((((continuous_const (y := y)).add (continuous_id.smul continuous_const)).continuousAt
          (x := (0 : ℝ)) |> (l.linear.continuous_of_finiteDimensional.continuousAt.comp ·)).eventually
          (Iio_mem_nhds (show l.linear (y + (0 : ℝ) • v) < 0 by simpa using not_le.1 hneg))
            |>.filter_mono nhdsWithin_le_nhds)).exists
      exact (hk.2 l hl h0).not_gt hlt
    obtain ⟨δ, ⟨hδ1, hδ⟩, hδ0⟩ := (hi.and_eventually self_mem_nhdsWithin).exists
    refine ⟨δ, ⟨hδ0, hδ1⟩, (A i).linear v, fun k hk ↦ ?_⟩
    have hki : cone i (y + k • v) := ⟨hy0.1, fun l hl h0 ↦ by
      have hq : k / δ ≤ 1 := (div_le_one hδ0).2 hk.2
      have e1 := hy0.2 l hl h0
      have e2 := hδ.2 l hl h0
      simp only [map_add, map_smul, smul_eq_mul] at e2 ⊢
      have : l.linear y + k * l.linear v =
          (1 - k / δ) * l.linear y + k / δ * (l.linear y + δ * l.linear v) := by
        field_simp; ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith) e1) (mul_nonneg (div_nonneg hk.1 hδ0.le) e2)⟩
    have hmem := hyv k ⟨hk.1, hk.2.trans hδ1⟩
    rw [hY i _ hki hmem, hY i y hy0 (by simpa using hyv 0 (left_mem_Icc.2 zero_le_one)),
      map_add, map_smul]

end HandleCalculus.LineField

end
