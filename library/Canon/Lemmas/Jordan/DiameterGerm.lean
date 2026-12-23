/-
Two germs of a half disc at a diameter of the disc.
-/
import Canon.Lemmas.Jordan.LineGerm
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Germs at a diameter

## Main results

* `Jordan.exists_homeomorph_comp_eq`
-/

open Set Metric Topology
open scoped ComplexConjugate

namespace Jordan

/-- An embedding of the disc in the open disc that keeps the real diameter real and some upper point
above it keeps the two sides. -/
theorem im_pos_iff_of_germ {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (hline : ∀ z ∈ closedBall (0 : ℂ) 1, (G z).im = 0 ↔ z.im = 0)
    {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (ha0 : 0 < a.im) (hGa : 0 < (G a).im) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : (0 < z.im → 0 < (G z).im) ∧ (z.im < 0 → (G z).im < 0) := by
  have key : ∀ {H : Set ℂ}, Convex ℝ H → (∀ w ∈ H, w.im ≠ 0) → ∀ b ∈ closedBall (0 : ℂ) 1 ∩ H,
      ∀ c ∈ closedBall (0 : ℂ) 1 ∩ H, 0 < (G b).im → 0 < (G c).im := by
    intro H hH hH0 b hb c hc hGb
    by_contra! h
    have h1 : IsPreconnected ((fun w => (G w).im) '' (closedBall (0 : ℂ) 1 ∩ H)) :=
      ((convex_closedBall 0 1).inter hH).isPreconnected.image _
        (Complex.continuous_im.comp_continuousOn (hG.mono inter_subset_left))
    obtain ⟨w, hw, hw0⟩ := h1.ordConnected.out (mem_image_of_mem _ hc) (mem_image_of_mem _ hb)
      ⟨h, hGb.le⟩
    exact hH0 w hw.2 ((hline w hw.1).1 hw0)
  have hup := key (convex_halfSpace_im_gt 0) (fun w hw => ne_of_gt hw)
  have hdn := key (convex_halfSpace_im_lt 0) (fun w hw => ne_of_lt hw)
  refine ⟨fun h => hup a ⟨ha, ha0⟩ z ⟨hz, h⟩ hGa, fun h => ?_⟩
  by_contra! h1
  have h2 : 0 < (G z).im := h1.lt_of_ne fun h2 => h.ne ((hline z hz).1 h2.symm)
  -- then no point is taken below the line
  have h3 : G '' ball 0 1 ⊆ {w | 0 ≤ w.im} := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := ball_subset_closedBall hw
    rcases lt_trichotomy w.im 0 with h3 | h3 | h3
    · exact (hdn z ⟨hz, h⟩ w ⟨hw', h3⟩ h2).le
    · exact ((hline w hw').2 h3).ge
    · exact (hup a ⟨ha, ha0⟩ w ⟨hw', h3⟩ hGa).le
  have h4 : IsOpen (G '' ball 0 1) := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball
    (hG.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
  have h5 := interior_maximal h3 h4 (mem_image_of_mem G (mem_ball_self one_pos))
  rw [Complex.interior_setOfPred_le_im] at h5
  exact h5.ne' ((hline 0 (mem_closedBall_self zero_le_one)).2 rfl)

/-- A germ at the real diameter of the disc, in its direction, extends. -/
theorem exists_homeomorph_of_germ {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (hline : ∀ z ∈ closedBall (0 : ℂ) 1, (G z).im = 0 ↔ z.im = 0)
    {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (ha0 : 0 < a.im) (hGa : 0 < (G a).im)
    (hdir : (G (-1)).re < (G 1).re) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : MapsTo G (closedBall 0 1) (ball 0 R)) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, Φ (r * z) = G z) ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      ∀ z, (Φ z).im = 0 ↔ z.im = 0 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let d : ℂ → ℂ := fun z => (r : ℂ)⁻¹ * z
  have hd : MapsTo d (closedBall 0 r) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr,
      mul_one]
    exact hz
  have hdi : ∀ z, (d z).im = r⁻¹ * z.im := fun z => by
    change ((r : ℂ)⁻¹ * z).im = _
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
  have hside := fun z hz => im_pos_iff_of_germ hG hi hline ha ha0 hGa (hd (x := z) hz)
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have h1 : ∀ c : ℂ, d (r * c) = c := fun c => inv_mul_cancel_left₀ hr0 c
  obtain ⟨Φ, hΦ, hoff, him⟩ := exists_homeomorph_extend_lineGerm (G := G ∘ d) hr hrR
    (hG.comp (by fun_prop) hd) (fun z hz w hw h => mul_left_cancel₀ (inv_ne_zero hr0)
      (hi (hd hz) (hd hw) h))
    (fun z hz h => (hside z hz).1 (by rw [hdi]; positivity))
    (fun z hz h => (hside z hz).2 (by rw [hdi]; exact mul_neg_of_pos_of_neg hr' h))
    (fun z hz h => (hline _ (hd hz)).2 (by rw [hdi, h, mul_zero])) (hR.comp hd) (by
      have h2 : ((-r : ℝ) : ℂ) = r * -1 := by push_cast; ring
      rw [Function.comp_apply, Function.comp_apply, h2, h1, ← mul_one (r : ℂ), h1]
      exact hdir)
  refine ⟨Φ, fun z hz => (hΦ ?_).trans (congrArg G (h1 z)), hoff, him⟩
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  nlinarith

/-- Two germs at the real diameter of the disc, on the same side of it, are carried to each other by
a homeomorphism of the disc that preserves the diameter. -/
theorem exists_homeomorph_comp_eq {G G' : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (hball : MapsTo G (closedBall 0 1) (ball 0 1))
    (hline : ∀ z ∈ closedBall (0 : ℂ) 1, (G z).im = 0 ↔ z.im = 0)
    (hG' : ContinuousOn G' (closedBall 0 1)) (hi' : InjOn G' (closedBall 0 1))
    (hball' : MapsTo G' (closedBall 0 1) (ball 0 1))
    (hline' : ∀ z ∈ closedBall (0 : ℂ) 1, (G' z).im = 0 ↔ z.im = 0) {a : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (ha0 : 0 < a.im) (hGa : 0 < (G a).im) (hGa' : 0 < (G' a).im)
    (hdir : (G (-1)).re < (G 1).re) (hdir' : (G' (-1)).re < (G' 1).re) :
    ∃ k : ℂ ≃ₜ ℂ, (∃ r < 1, ∀ z : ℂ, r < ‖z‖ → k z = z) ∧ (∀ z, (k z).im = 0 ↔ z.im = 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, k (G z) = G' z := by
  have key : ∀ {G : ℂ → ℂ}, ContinuousOn G (closedBall 0 1) → MapsTo G (closedBall 0 1) (ball 0 1) →
      ∃ R < 1, MapsTo G (closedBall 0 1) (ball 0 R) := fun {G} hG hball => by
    obtain ⟨R, hR, h⟩ := exists_lt_subset_ball
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hG).isClosed hball.image_subset
    exact ⟨R, hR, mapsTo_iff_image_subset.2 h⟩
  obtain ⟨R, hR, h⟩ := key hG hball
  obtain ⟨R', hR', h'⟩ := key hG' hball'
  have hpos : 0 < R := pos_of_mem_ball (h (mem_closedBall_self zero_le_one))
  have hmax : 0 < max R R' := lt_max_of_lt_left hpos
  obtain ⟨Φ, h1, h2, h3⟩ := exists_homeomorph_of_germ hG hi hline ha ha0 hGa hdir (half_pos hmax)
    (half_lt_self hmax) (h.mono_right (ball_subset_ball (le_max_left _ _)))
  obtain ⟨Φ', h1', h2', h3'⟩ := exists_homeomorph_of_germ hG' hi' hline' ha ha0 hGa' hdir'
    (half_pos hmax) (half_lt_self hmax) (h'.mono_right (ball_subset_ball (le_max_right _ _)))
  refine ⟨Φ.symm.trans Φ', ⟨_, max_lt hR hR', fun z hz => ?_⟩, fun z => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, Φ.symm_apply_eq.2 (h2 z hz.le).symm, h2' z hz.le]
  · rw [Homeomorph.trans_apply, h3', ← h3, Φ.apply_symm_apply]
  · rw [Homeomorph.trans_apply, Φ.symm_apply_eq.2 (h1 z hz).symm, h1' z hz]

end Jordan
