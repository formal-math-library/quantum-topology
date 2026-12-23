/-
The heights of a link over a small parallelogram at a crossing of its diagram.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SectorRegions

/-!
# The heights of a link near a crossing

Over a small parallelogram about a crossing, with sides parallel to the two strands, a link does not
have a certain height; over two of its sides it is lower, over the other two it is higher.

## Main results

* `FurtherProofs.HaydenSundberg.exists_height_of_crossing`
-/

open Set Filter Topology ComplexCurve Diagram Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {X : Σ P : PD, P.Orientation} {F : Frame X}
  {A : X.1.toRaw.ComplexDrawing X.2.toRaw F.n}

/-- The points of a link near a crossing lie on the two branches through it. -/
theorem exists_link_eq_of_dist_lt (hcomp : A.comp = F.comp) (hpar : A.par = F.par)
    (e : X.1.toRaw.Dart) {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∀ i s, dist (A.curve i s) (A.point e) < r →
      ∃ τ : ℝ, |τ| < η ∧ ∃ d, (d = e ∨ d = X.1.toRaw.rot e) ∧
        F.link i s = F.link (F.comp d) (F.par d + X.2.toRaw.sgn d * τ) ∧
        A.curve i s = A.curve (A.comp d) (A.par d + X.2.toRaw.sgn d * τ) := by
  obtain ⟨r, hr, hnear⟩ := exists_near_param_of_dist_lt Real.two_pi_pos A.continuous_curve
    A.periodic (A.point e) hη
  refine ⟨r, hr, fun i s hd => ?_⟩
  obtain ⟨s', hs', hss'⟩ := hnear i s hd
  have key : ∀ d, SameParam i (A.comp d) s' (A.par d) → ∃ τ : ℝ, |τ| < η ∧
      F.link i s = F.link (F.comp d) (F.par d + X.2.toRaw.sgn d * τ) ∧
      A.curve i s = A.curve (A.comp d) (A.par d + X.2.toRaw.sgn d * τ) := by
    rintro d ⟨hj, m, hm⟩
    have h1 : A.par d + X.2.toRaw.sgn d * (X.2.toRaw.sgn d * (s - s')) =
        s - m * (2 * Real.pi) := by
      rw [← mul_assoc, X.2.toRaw.sgn_mul_self]
      linarith
    refine ⟨X.2.toRaw.sgn d * (s - s'), ?_, ?_, ?_⟩
    · rw [abs_mul, X.2.toRaw.abs_sgn, one_mul]
      exact hss'
    · rw [← hcomp, ← hpar, h1, ← hj]
      exact ((F.link.periodic i).sub_int_mul_eq m).symm
    · rw [h1, ← hj]
      exact ((A.periodic i).sub_int_mul_eq m).symm
  rcases A.sameParam_of_curve_eq e i s' hs' with h | h
  · obtain ⟨τ, hτ, h1⟩ := key e h
    exact ⟨τ, hτ, e, .inl rfl, h1⟩
  · obtain ⟨τ, hτ, h1⟩ := key _ h
    exact ⟨τ, hτ, _, .inr rfl, h1⟩

/-- **The heights of a link near a crossing.** -/
theorem exists_height_of_crossing (hcomp : A.comp = F.comp) (hpar : A.par = F.par)
    {c : X.1.Crossing} (ho : X.1.oddOver c = true) :
    ∃ h : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, ∀ i s,
      A.curve i s = A.point (c, 0) + a * (ε * A.dir (c, 0)) + b * (ε * A.dir (c, 1)) →
        F.link i s 2 ≠ h ∧ ((a = 1 ∨ a = -1) → F.link i s 2 < h) ∧
          ((b = 1 ∨ b = -1) → h < F.link i s 2) := by
  have hm := F.isMarking
  have hlt : F.link (F.comp (c, 0)) (F.par (c, 0)) 2 < F.link (F.comp (c, 1)) (F.par (c, 1)) 2 :=
    (F.isProjectionOf.2 _ _ _ _ (hm.2.1 c).1.symm fun h => (hm.2.1 c).2 h.symm).1
      ((hm.2.2.1 c).1 ho)
  obtain ⟨h, h0, h1⟩ := exists_between hlt
  set u := A.dir (c, 0)
  set v := A.dir (c, 1)
  have hΔ : 0 < cross u v := A.cross_dir_pos (c, 0)
  have hcont : ∀ d, Continuous fun τ : ℝ =>
      F.link (F.comp d) (F.par d + X.2.toRaw.sgn d * τ) 2 := fun d => by
    have := (F.link.contMDiff (F.comp d)).continuous
    fun_prop
  have e0 := (hcont (c, 0)).continuousAt.eventually_lt (x₀ := 0)
    (continuousAt_const (y := h)) (by simpa using h0)
  have e1 := (continuousAt_const (y := h)).eventually_lt (x₀ := 0)
    (hcont (c, 1)).continuousAt (by simpa using h1)
  obtain ⟨η₀, hη₀, h2⟩ := Metric.eventually_nhds_iff.1 (e0.and e1)
  obtain ⟨η₁, hη₁, h3⟩ := exists_forall_ne_of_hasDerivAt (A.hasDerivAt_branch (c, 0)) hΔ.ne'
    zero_le_one
  obtain ⟨η₂, hη₂, h4⟩ := exists_forall_ne_of_hasDerivAt (A.hasDerivAt_branch (c, 1)) (v := u)
    (by rw [cross_swap]; exact neg_ne_zero.2 hΔ.ne') zero_le_one
  obtain ⟨r, hr, hnear⟩ := exists_link_eq_of_dist_lt hcomp hpar (c, 0)
    (lt_min hη₀ (lt_min hη₁ hη₂))
  refine ⟨h, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < ‖u‖ + ‖v‖ + 1))] with ε hε a ha b
    hb i s his
  have hd : dist (A.curve i s) (A.point (c, 0)) < r := by
    rw [his, add_assoc, dist_eq_norm, add_sub_cancel_left]
    have h5 : ∀ {x : ℝ} (w : ℂ), x ∈ Icc (-1 : ℝ) 1 → ‖(x : ℂ) * (ε * w)‖ ≤ ε * ‖w‖ :=
      fun {x} w hx => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact mul_le_of_le_one_left (by have := hε.1; positivity) (abs_le.2 hx)
    have h6 := (lt_div_iff₀ (by positivity)).1 hε.2
    have h7 := norm_add_le (a * (ε * u)) (b * (ε * v))
    have h8 := h5 u ha
    have h9 := h5 v hb
    nlinarith [hε.1]
  obtain ⟨τ, hτ, d, hd, hl, hcu⟩ := hnear i s hd
  simp only [lt_min_iff] at hτ
  have hτ0 := h2 (show dist τ 0 < η₀ by rw [dist_zero_right]; exact hτ.1)
  have habs : ∀ {x y : ℝ}, x ∈ Icc (-1 : ℝ) 1 → (y = 1 ∨ y = -1) → |x * ε| ≤ 1 * |y * ε| ∧
      y * ε ≠ 0 := by
    rintro x y hx hy
    have h5 : |y| = 1 := by rcases hy with rfl | rfl <;> simp
    refine ⟨?_, mul_ne_zero (fun h => by simp [h] at h5) hε.1.ne'⟩
    rw [abs_mul, abs_mul, h5, one_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hx) (abs_nonneg ε)
  have hpt : ∀ d, A.curve (A.comp d) (A.par d + X.2.toRaw.sgn d * 0) = A.point d := fun d => by
    rw [mul_zero, add_zero]
    rfl
  rcases hd with rfl | rfl
  · -- on the lower strand
    rw [hl]
    refine ⟨hτ0.1.ne, fun _ => hτ0.1, fun hb' => ?_⟩
    refine absurd ?_ (h3 (a * ε) (b * ε) τ (habs ha hb').1 (habs ha hb').2 hτ.2.1)
    rw [← hcu, his, hpt]
    push_cast
    ring
  · -- on the upper strand
    rw [hl]
    refine ⟨hτ0.2.ne', fun ha' => ?_, fun _ => hτ0.2⟩
    refine absurd ?_ (h4 (b * ε) (a * ε) τ (habs hb ha').1 (habs hb ha').2 hτ.2.2)
    have h5 : A.point (c, 1) = A.point (c, 0) := A.point_rot (c, 0)
    refine hcu.symm.trans ?_
    rw [his, hpt, h5]
    push_cast
    ring

end FurtherProofs.HaydenSundberg

end
