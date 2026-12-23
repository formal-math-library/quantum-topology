/-
The upper circles of two open books that differ by a twist.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TwistSurface

/-!
# The upper circles of a twist

On the surface of a twist the upper circles of the first book are at one height in disjoint bands,
those of the second at slowly climbing heights.  In each band but that of the twist the two cross
twice; in that band they cross once, on the page.

## Main definitions

* `FurtherProofs.ContactClass.levelCircles`, `slowCircles`: the two families.
* `FurtherProofs.ContactClass.IsSlowTwist`: the heights climb slowly enough.

## Main results

* `FurtherProofs.ContactClass.IsTwistSurface.mem_lower_iff`, `mem_level_iff`, `mem_slow_iff`: the
  families in the bands.
* `FurtherProofs.ContactClass.IsTwistSurface.exists_of_mem_inter`: the crossings.
* `FurtherProofs.ContactClass.IsTwistSurface.crosses_level_slow`: transversality.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis.Isotopy
open FloerAnalysis.Surgery (graphCircle range_graphCircle)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

section Heights

variable {κ ε k : ℝ}

theorem contDiff_slowHeight : ContDiff ℝ ∞ (slowHeight κ ε k) := by
  unfold slowHeight
  fun_prop

theorem periodic_slowHeight : Periodic (slowHeight κ ε k) (2 * π) := fun t => by
  simp only [slowHeight, Real.cos_add_two_pi]

theorem deriv_slowHeight (t : ℝ) : deriv (slowHeight κ ε k) t = ε * Real.sin t := by
  have := (((Real.hasDerivAt_cos t).const_sub k).const_mul ε).const_add κ
  rw [neg_neg] at this
  exact this.deriv

theorem abs_slowHeight_sub_le (hε : 0 ≤ ε) (hk : |k| ≤ 1) (t : ℝ) :
    |slowHeight κ ε k t - κ| ≤ 2 * ε := by
  rw [slowHeight, add_sub_cancel_left, abs_mul, abs_of_nonneg hε, mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [Real.abs_cos_le_one t])) hε

theorem slowHeight_eq_iff (hε : ε ≠ 0) {t : ℝ} : slowHeight κ ε k t = κ ↔ Real.cos t = k := by
  rw [slowHeight, add_eq_left, mul_eq_zero, or_iff_right hε, sub_eq_zero, eq_comm]

/-- Two angles with one cosine and positive sines differ by whole turns. -/
theorem exists_eq_add_of_cos_eq {s t : ℝ} (h : Real.cos t = Real.cos s) (hs : 0 < Real.sin s)
    (ht : 0 < Real.sin t) : ∃ m : ℤ, t = s + m * (2 * π) := by
  obtain ⟨l, hl | hl⟩ := Real.cos_eq_cos_iff.1 h
  · exact ⟨-l, by push_cast; linarith⟩
  · rw [show t = -s + l * (2 * π) by linarith, Real.sin_add_int_mul_two_pi, Real.sin_neg] at ht
    linarith

end Heights

variable {S : Type} {d : ℕ} {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S}
  {Q : Set S} {i₀ : Fin d} {κ ε k : ℝ} {z : S}

/-- The circles at the height `κ` in the bands `G`. -/
abbrev levelCircles (G : Fin d → ℝ × ℝ → S) (κ : ℝ) (i : Fin d) : Circle → S :=
  graphCircle (G i) fun _ => κ

/-- The circles at slowly climbing heights, that of the band `i₀` in the band `B`. -/
abbrev slowCircles (G : Fin d → ℝ × ℝ → S) (B : ℝ × ℝ → S) (i₀ : Fin d) (κ ε k : ℝ) (i : Fin d) :
    Circle → S :=
  graphCircle (update G i₀ B i) (slowHeight κ ε k)

/-- The heights climb slowly from near `κ`, and the circle at them in the twisted band misses off
the page the circle at the height `κ` in the band `i₀`. -/
structure IsSlowTwist (G : Fin d → ℝ × ℝ → S) (B : ℝ × ℝ → S) (i₀ : Fin d) (κ ε k : ℝ) : Prop where
  slope_mem : ε ∈ Ioo (0 : ℝ) (1 / 16)
  shift_mem : k ∈ Ioo (-(1 / 16) : ℝ) (1 / 16)
  apply_ne : ∀ t s : ℝ, Real.sin t ≤ 0 → B (t, slowHeight κ ε k t) ≠ G i₀ (s, κ)

variable [TopologicalSpace S] [ChartedSpace ℂ S]

namespace IsTwistSurface

variable (h : IsTwistSurface a G B Q i₀ κ z)
include h

theorem abs_level_lt : |κ| < 1 := by
  obtain ⟨h1, h2⟩ := h.height_mem
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem isBand_update (i : Fin d) : IsBand (update G i₀ B i) := by
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [update_self]
    exact h.isBand_twisted
  · rw [update_of_ne hi]
    exact h.isBand i

theorem level_exp (i : Fin d) (t : ℝ) : levelCircles G κ i (Circle.exp t) = G i (t, κ) :=
  Manifold.circleDescent_exp ((h.isBand i).periodic_graph fun _ => rfl) t

theorem slow_exp (i : Fin d) (t : ℝ) :
    slowCircles G B i₀ κ ε k i (Circle.exp t) = update G i₀ B i (t, slowHeight κ ε k t) :=
  Manifold.circleDescent_exp ((h.isBand_update i).periodic_graph periodic_slowHeight) t

/-- Over the page the slowly climbing circles are in the bands `G`. -/
theorem slow_exp_of_sin (i : Fin d) {t : ℝ} (ht : i ≠ i₀ ∨ 0 ≤ Real.sin t) :
    slowCircles G B i₀ κ ε k i (Circle.exp t) = G i (t, slowHeight κ ε k t) := by
  rw [h.slow_exp]
  rcases eq_or_ne i i₀ with rfl | hi
  · have h0 : 0 ≤ Real.sin t := ht.resolve_left fun h => h rfl
    rw [update_self]
    exact h.twisted_apply (t, slowHeight κ ε k t) h0
  · rw [update_of_ne hi]

/-- The lower circles are over the page the graphs of `-cos / 2`. -/
theorem mem_lower_iff (i : Fin d) {t y : ℝ} (ht : 0 < Real.sin t) (hy : |y| < 1) :
    G i (t, y) ∈ circleSet a ↔ y = -Real.cos t / 2 := by
  constructor
  · intro hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hs : 0 < Real.sin s := not_le.1 fun hs =>
      h.lower_notMem j s hs (hu ▸ (h.mem_page_iff i (t, y) hy).2 ht)
    rw [h.lower_apply j s hs.le] at hu
    have hs1 : |-Real.cos s / 2| < 1 := by
      rw [abs_div, abs_neg, abs_two]
      linarith [Real.abs_cos_le_one s]
    obtain rfl := h.eq_of_apply_eq j i (s, -Real.cos s / 2) (t, y) hs1 hy hu
    obtain ⟨h2, m, hm⟩ := (h.isBand j).injective (s, -Real.cos s / 2) (t, y) hs1 hy hu
    simp only at h2 hm
    rw [← h2, show s = t + m * (2 * π) by linarith, Real.cos_add_int_mul_two_pi]
  · rintro rfl
    rw [← h.lower_apply i t ht.le]
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩

/-- The circles at one height in the bands. -/
theorem mem_level_iff (i : Fin d) {t y : ℝ} (hy : |y| < 1) :
    G i (t, y) ∈ circleSet (levelCircles G κ) ↔ y = κ := by
  constructor
  · intro hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [h.level_exp] at hu
    obtain rfl := h.eq_of_apply_eq j i (s, κ) (t, y) h.abs_level_lt hy hu
    exact ((h.isBand j).injective (s, κ) (t, y) h.abs_level_lt hy hu).1.symm
  · rintro rfl
    rw [← h.level_exp i t]
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩

variable (hs : IsSlowTwist G B i₀ κ ε k)
include hs

theorem slowHeight_mem (t : ℝ) : slowHeight κ ε k t ∈ Ioo (0 : ℝ) (3 / 8) := by
  obtain ⟨h1, h2⟩ := h.height_mem
  have h3 := abs_le.1 (abs_slowHeight_sub_le (κ := κ) hs.slope_mem.1.le
    (abs_le.2 ⟨by linarith [hs.shift_mem.1], by linarith [hs.shift_mem.2]⟩ : |k| ≤ 1) t)
  exact ⟨by linarith [h3.1, hs.slope_mem.2], by linarith [h3.2, hs.slope_mem.2]⟩

theorem abs_slowHeight_lt (t : ℝ) : |slowHeight κ ε k t| < 1 := by
  obtain ⟨h1, h2⟩ := h.slowHeight_mem hs t
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The slowly climbing circles in the bands, for the band of the twist over the page. -/
theorem mem_slow_iff (i : Fin d) {t y : ℝ} (ht : i ≠ i₀ ∨ 0 < Real.sin t) (hy : |y| < 1) :
    G i (t, y) ∈ circleSet (slowCircles G B i₀ κ ε k) ↔ y = slowHeight κ ε k t := by
  constructor
  · intro hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hs1 := h.abs_slowHeight_lt hs s
    have key : G j (s, slowHeight κ ε k s) = G i (t, y) → y = slowHeight κ ε k t := fun hu => by
      obtain rfl := h.eq_of_apply_eq j i (s, slowHeight κ ε k s) (t, y) hs1 hy hu
      obtain ⟨h2, m, hm⟩ := (h.isBand j).injective (s, slowHeight κ ε k s) (t, y) hs1 hy hu
      simp only at h2 hm
      rw [← h2, show s = t + m * (2 * π) by linarith]
      exact periodic_slowHeight.int_mul m t
    rcases eq_or_ne j i₀ with rfl | hj
    · rcases eq_or_ne i j with rfl | hi
      · have h0 : 0 < Real.sin t := ht.resolve_left fun h => h rfl
        by_cases hs0 : Real.sin s ≤ 0
        · rw [h.slow_exp, update_self] at hu
          exact absurd (hu ▸ (h.mem_page_iff i (t, y) hy).2 h0)
            (h.twisted_notMem (s, _) hs1 hs0)
        · exact key (by rw [← hu, h.slow_exp_of_sin i (Or.inr (not_le.1 hs0).le)])
      · rw [h.slow_exp, update_self] at hu
        exact absurd hu (h.twisted_ne i hi _ _ hs1 hy)
    · exact key (by rw [← hu, h.slow_exp_of_sin j (Or.inl hj)])
  · rintro rfl
    rw [← h.slow_exp_of_sin i (ht.imp_right le_of_lt)]
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩

/-- **The crossings of the upper circles**: they are in one band, at the angles with cosine `k`,
and over the page in the band of the twist. -/
theorem exists_of_mem_inter {i j : Fin d} {s t : ℝ}
    (he : levelCircles G κ i (Circle.exp s) = slowCircles G B i₀ κ ε k j (Circle.exp t)) :
    i = j ∧ Real.cos t = k ∧ (∃ m : ℤ, s = t + m * (2 * π)) ∧ (j = i₀ → 0 < Real.sin t) := by
  have ht1 := h.abs_slowHeight_lt hs t
  rw [h.level_exp] at he
  have hpos : j = i₀ → 0 < Real.sin t := by
    rintro rfl
    by_contra h0
    rw [h.slow_exp, update_self] at he
    rcases eq_or_ne i j with rfl | hi
    · exact hs.apply_ne t s (not_lt.1 h0) he.symm
    · exact h.twisted_ne i hi _ _ ht1 h.abs_level_lt he.symm
  rw [h.slow_exp_of_sin j (or_iff_not_imp_left.2 fun hj => (hpos (not_not.1 hj)).le)] at he
  obtain rfl := h.eq_of_apply_eq i j (s, κ) (t, _) h.abs_level_lt ht1 he
  obtain ⟨h2, m, hm⟩ := (h.isBand i).injective (s, κ) (t, _) h.abs_level_lt ht1 he
  simp only at h2 hm
  exact ⟨rfl, (slowHeight_eq_iff hs.slope_mem.1.ne').1 h2.symm, ⟨m, by linarith⟩, hpos⟩

/-- The upper circles of the band of the twist cross in one point. -/
theorem inter_eq_singleton : range (levelCircles G κ i₀) ∩ range (slowCircles G B i₀ κ ε k i₀) =
    {G i₀ (Real.arccos k, κ)} := by
  have hk1 : -1 ≤ k := by linarith [hs.shift_mem.1]
  have hk2 : k ≤ 1 := by linarith [hs.shift_mem.2]
  have hcos := Real.cos_arccos hk1 hk2
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, h.level_exp i₀ _⟩,
    Circle.exp (Real.arccos k), ?_⟩)
  · rintro _ ⟨⟨u, rfl⟩, v, hv⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    obtain ⟨-, hc, ⟨m, rfl⟩, h0⟩ := h.exists_of_mem_inter hs hv.symm
    obtain ⟨l, rfl⟩ := exists_eq_add_of_cos_eq (hc.trans hcos.symm) (by
      rw [Real.sin_arccos]
      exact Real.sqrt_pos.2 (by nlinarith [hs.shift_mem.1, hs.shift_mem.2])) (h0 rfl)
    rw [mem_singleton_iff, h.level_exp, (h.isBand i₀).periodic_int, (h.isBand i₀).periodic_int]
  · rw [h.slow_exp_of_sin i₀ (Or.inr (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg k)
      (Real.arccos_le_pi k))), (slowHeight_eq_iff hs.slope_mem.1.ne').2 hcos]

/-- **The upper circles are transverse.** -/
theorem crosses_level_slow [RiemannSurface S] :
    Crosses (levelCircles G κ) (slowCircles G B i₀ κ ε k) := by
  intro i j u v he
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  obtain ⟨rfl, hc, ⟨m, rfl⟩, h0⟩ := h.exists_of_mem_inter hs he
  have hsin : Real.sin t ≠ 0 := fun h1 => by
    have := Real.sin_sq_add_cos_sq t
    rw [h1, hc] at this
    nlinarith [hs.shift_mem.1, hs.shift_mem.2]
  have hsm : ∀ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) := fun c hc =>
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hG := h.isBand i
  have e1 : Circle.exp (t + m * (2 * π)) = Circle.exp t := Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have ht : slowHeight κ ε k t = κ := (slowHeight_eq_iff hs.slope_mem.1.ne').2 hc
  have v1 : velocity (levelCircles G κ i) (Circle.exp t) = bandDeriv (G i) (t, κ) (1, 0) :=
    hG.velocity_eq (hsm _ (hG.isSmoothEmbedding_graph contDiff_const (fun _ => rfl)
      fun _ => h.abs_level_lt)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t κ))
      (Filter.Eventually.of_forall (h.level_exp i))
  have v2 : velocity (slowCircles G B i₀ κ ε k i) (Circle.exp t) =
      bandDeriv (G i) (t, slowHeight κ ε k t) (1, ε * Real.sin t) := by
    refine hG.velocity_eq (hsm _ ((h.isBand_update i).isSmoothEmbedding_graph contDiff_slowHeight
      periodic_slowHeight (h.abs_slowHeight_lt hs))) ((hasDerivAt_id t).prodMk ?_) ?_
    · rw [← deriv_slowHeight (κ := κ) (k := k) t]
      exact (contDiff_slowHeight.differentiable (by simp) t).hasDerivAt
    · by_cases hi : i = i₀
      · filter_upwards [Real.continuous_sin.continuousAt.eventually_const_lt (h0 hi)] with s hs'
          using h.slow_exp_of_sin i (Or.inr hs'.le)
      · exact Filter.Eventually.of_forall fun s => h.slow_exp_of_sin i (Or.inl hi)
  rw [e1, v1, v2, ht]
  exact hG.im_conj_mul_ne_zero h.abs_level_lt (by simpa using ⟨hs.slope_mem.1.ne', hsin⟩)

end IsTwistSurface

end FurtherProofs.ContactClass

end
