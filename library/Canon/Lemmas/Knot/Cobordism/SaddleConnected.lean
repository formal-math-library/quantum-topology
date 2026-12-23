/-
The saddle surface is connected: it joins one circle to two.
-/
import Canon.Lemmas.Knot.Cobordism.SaddleCobordism

/-!
# The saddle surface is connected

The saddle from an ellipse to two ovals is connected, with one circle below and two above: it
attaches a band to the cylinder over the ellipse, where a product joins equally many circles.
The time `σ` of its profile is monotone, so a point of the surface slides down, at a fixed
second coordinate, to the ellipse.

* `Knot.monotone_saddleTime`: the time of the saddle is monotone.
* `Knot.isConnected_surface_saddleCobordism`: the surface of the saddle is connected.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The time `σ` of the saddle is monotone. -/
theorem monotone_saddleTime : Monotone saddleTime := by
  have hl : ∀ {u t : ℝ}, u ≤ t → t ≤ 9 / 16 → saddleTime u ≤ saddleTime t := by
    intro u t hut ht
    rcases le_or_gt u (1 / 4) with h | h
    · rw [saddleTime_of_le h]
      exact saddleTime_nonneg t
    · rw [saddleTime, saddleTime, smoothStep_of_le (by norm_num) ht,
        smoothStep_of_le (by norm_num) (hut.trans ht)]
      have h1 := monotone_smoothStep (a := 1 / 4) (b := 7 / 16) (by norm_num) hut
      have h2 := smoothStep_nonneg (1 / 4) (7 / 16) u
      nlinarith
  have hr : ∀ {u t : ℝ}, u ≤ t → 9 / 16 ≤ u → saddleTime u ≤ saddleTime t := by
    intro u t hut hu
    rcases le_or_gt (5 / 8) t with h | h
    · rw [saddleTime_of_ge h]
      exact saddleTime_le_one u
    · rw [saddleTime, saddleTime, smoothStep_of_ge (by norm_num) (by linarith : 7 / 16 ≤ u),
        smoothStep_of_ge (by norm_num) (by linarith : 7 / 16 ≤ t)]
      have h1 := monotone_smoothStep (a := 9 / 16) (b := 5 / 8) (by norm_num) hut
      have h2 := smoothStep_le_one (9 / 16) (5 / 8) t
      nlinarith
  intro u t hut
  rcases le_or_gt t (9 / 16) with h | h
  · exact hl hut h
  · rcases le_or_gt (9 / 16) u with h' | h'
    · exact hr hut h'
    · exact (hl h'.le le_rfl).trans (hr h.le le_rfl)

/-- Along the time the profile of the saddle stays nonnegative backwards: where it is nonnegative
at a time, it is so at every earlier time. -/
theorem saddleProfile_nonneg_of_le {q u t : ℝ} (hut : u ≤ t) (h : 0 ≤ saddleProfile q t) :
    0 ≤ saddleProfile q u := by
  have hq : q ^ 2 ≤ 4 := by
    by_contra hc
    exact absurd h (not_le.2 (saddleProfile_neg_of_lt (not_le.1 hc) t))
  rcases le_or_gt 1 (q ^ 2) with h1 | h1
  · rw [saddleProfile_of_le_sq (by linarith)]
    linarith
  · have hb := saddleBump_nonneg q
    have hm := monotone_saddleTime hut
    rw [saddleProfile] at h ⊢
    have h4 : 0 < (4 - q ^ 2) / 16 := by linarith
    have hf := (mul_nonneg_iff_of_pos_left h4).1 h
    refine mul_nonneg h4.le ?_
    have : saddleTime u * (saddleBump q * (1 - q ^ 2)) ≤
        saddleTime t * (saddleBump q * (1 - q ^ 2)) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg hb (by linarith))
    linarith

/-- The surface of the saddle, from one circle to two, is connected. -/
theorem isConnected_surface_saddleCobordism : IsConnected saddleCobordism.surface := by
  let B : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := Set.range fun θ : ℝ => (saddleBottom 0 θ, 0)
  have hBc : IsPreconnected B :=
    isPreconnected_range ((saddleBottom.contMDiff 0).continuous.prodMk continuous_const)
  have hBsub : B ⊆ saddleCobordism.surface := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨?_, le_rfl, zero_le_one⟩
    have h := (mem_carrier_saddleBottom_iff (saddleBottom 0 θ)).1 (Set.mem_iUnion.2 ⟨0, θ, rfl⟩)
    show _ = (0 : ℝ) ∧ _
    exact ⟨h.1, by rw [saddleProfile_of_le _ (by norm_num : (0 : ℝ) ≤ 1 / 4), h.2]⟩
  refine ⟨⟨_, hBsub ⟨0, rfl⟩⟩, isPreconnected_of_forall (saddleBottom 0 0, 0) ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨hx2, hx0⟩ := (mem_carrier_saddleCobordism_iff x t).1 hx
  let ε : ℝ := if 0 ≤ x 0 then 1 else -1
  have hε : ε * ε = 1 ∧ ε * |x 0| = x 0 := by
    by_cases h : 0 ≤ x 0
    · simp [ε, h, abs_of_nonneg h]
    · simp [ε, h, abs_of_neg (not_le.1 h)]
  have hsq : Real.sqrt (saddleProfile (x 1) t) = |x 0| := by rw [← hx0, Real.sqrt_sq_eq_abs]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun u =>
    (!₂[ε * Real.sqrt (saddleProfile (x 1) u), x 1, 0], u)
  have hγc : Continuous γ := by
    have h : Continuous fun u => saddleProfile (x 1) u :=
      contDiff_saddleProfile.continuous.comp (continuous_const.prodMk continuous_id)
    fun_prop
  have hγsub : ∀ u ∈ Set.Icc 0 t, γ u ∈ saddleCobordism.surface := by
    intro u hu
    refine ⟨(mem_carrier_saddleCobordism_iff _ u).2 ⟨by simp, ?_⟩, hu.1, hu.2.trans ht.2⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, Real.sq_sqrt (saddleProfile_nonneg_of_le hu.2 (hx0 ▸ sq_nonneg _)), sq ε, hε.1,
      one_mul]
  have hγt : γ t = (x, t) := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    · simp [γ, hsq, hε.2]
    · simp [γ]
    · simp [γ, hx2]
  refine ⟨γ '' Set.Icc 0 t ∪ B, Set.union_subset (Set.image_subset_iff.2 hγsub) hBsub,
    Or.inr ⟨0, rfl⟩, Or.inl ⟨t, ⟨ht.1, le_rfl⟩, hγt⟩, ?_⟩
  have h0 : γ 0 ∈ B := by
    obtain ⟨hc, -⟩ := hγsub 0 ⟨le_rfl, ht.1⟩
    have h := (mem_carrier_saddleCobordism_iff _ _).1 hc
    obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 ((mem_carrier_saddleBottom_iff (γ 0).1).2
      ⟨h.1, h.2.trans (saddleProfile_of_le _ (by norm_num : (0 : ℝ) ≤ 1 / 4))⟩)
    exact ⟨θ, Prod.ext (by rw [← hθ, Subsingleton.elim i 0]) rfl⟩
  exact IsPreconnected.union (γ 0) ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩ h0
    (isPreconnected_Icc.image γ hγc.continuousOn) hBc

end Knot
