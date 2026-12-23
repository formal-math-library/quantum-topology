/-
The lenses between the upper circles of two open books that differ by a twist.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperLenses
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SingleCrossing
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SlowComplement

/-!
# The lenses of a twist

The upper circles of two open books that differ by a twist bound two lenses in each band but that
of the twist, and these are all the regions of the two families without the basepoint.

## Main results

* `FurtherProofs.ContactClass.IsTwistSurface.exists_lensTable`: the table of these regions.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.Surgery (range_graphCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The slowly climbing heights cross the height `κ` twice. -/
theorem isTwoCrossing_slowHeight {κ ε k : ℝ} (hε : 0 < ε) (hk : |k| < 1) :
    IsTwoCrossing (fun t => slowHeight κ ε k t - κ) (Real.arccos k) (2 * π - Real.arccos k) := by
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
  have hpi := Real.pi_pos
  have h0 : 0 < Real.arccos k := Real.arccos_pos.2 hk2
  have h1 : Real.arccos k < π := lt_of_le_of_ne (Real.arccos_le_pi k) fun e => by
    linarith [Real.arccos_eq_pi.1 e]
  have hcos : Real.cos (Real.arccos k) = k := Real.cos_arccos hk1.le hk2.le
  have hsin : 0 < Real.sin (Real.arccos k) := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hd : ∀ t, deriv (fun t => slowHeight κ ε k t - κ) t = ε * Real.sin t := fun t => by
    rw [deriv_sub_const, deriv_slowHeight]
  have hval : ∀ t, slowHeight κ ε k t - κ = ε * (k - Real.cos t) := fun t => by
    rw [slowHeight, add_sub_cancel_left]
  refine ⟨contDiff_slowHeight.sub contDiff_const, fun t => by
      simp only [periodic_slowHeight t], by linarith, by linarith, ?_, ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [hval, hcos, sub_self, mul_zero]
  · rw [hval, Real.cos_two_pi_sub, hcos, sub_self, mul_zero]
  · rw [hd]
    exact (mul_pos hε hsin).ne'
  · rw [hd, Real.sin_two_pi_sub, mul_neg]
    exact neg_ne_zero.2 (mul_pos hε hsin).ne'
  · rw [hval]
    refine mul_pos hε (sub_pos.2 (hcos ▸ ?_))
    rcases le_total t π with hle | hle
    · exact Real.strictAntiOn_cos ⟨h0.le, h1.le⟩ ⟨by linarith [ht.1], hle⟩ ht.1
    · rw [← Real.cos_two_pi_sub t]
      exact Real.strictAntiOn_cos ⟨h0.le, h1.le⟩ ⟨by linarith [ht.2], by linarith⟩
        (by linarith [ht.2])
  · rw [hval]
    refine mul_neg_of_pos_of_neg hε (sub_neg.2 (hcos ▸ ?_))
    rw [← Real.cos_sub_two_pi t, ← Real.cos_abs (t - 2 * π)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]⟩ ⟨h0.le, h1.le⟩ (by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2])

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε k : ℝ} {z : S}

namespace IsTwistSurface

variable (h : IsTwistSurface a G B Q i₀ κ z) (hs : IsSlowTwist G B i₀ κ ε k)
include h hs

omit [RiemannSurface S] in
/-- The bands of the other circles, with numbers, avoid the basepoint and the upper circles in the
band of the twist. -/
theorem exists_isBandFamily : ∃ (n : ℕ) (em : Fin n → Fin d), Injective em ∧ range em = {i₀}ᶜ ∧
    IsBandFamily (insert z (range (levelCircles G κ i₀) ∪ range (slowCircles G B i₀ κ ε k i₀)))
      fun i => G (em i) := by
  classical
  set e := Fintype.equivFin {j : Fin d // j ≠ i₀}
  have hemr : range (fun i => (e.symm i).1) = {i₀}ᶜ := by
    rw [show (fun i => (e.symm i).1) = Subtype.val ∘ e.symm from rfl,
      e.symm.surjective.range_comp]
    exact Subtype.range_coe
  have hem : Injective fun i => (e.symm i).1 := Subtype.val_injective.comp e.symm.injective
  have hne : ∀ i, (e.symm i).1 ≠ i₀ := fun i => (e.symm i).2
  refine ⟨_, _, hem, hemr, fun i => h.isBand _, fun i j p q hp hq he =>
    hem (h.eq_of_apply_eq _ _ p q hp hq he), fun i p hp => ?_⟩
  rintro (hz | ⟨u, hu⟩ | ⟨u, hu⟩)
  · exact h.basepoint_ne _ p hp hz
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [h.level_exp] at hu
    exact hne i (h.eq_of_apply_eq _ _ (s, κ) p h.abs_level_lt hp hu).symm
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [h.slow_exp, update_self] at hu
    exact h.twisted_ne _ (hne i) _ p (h.abs_slowHeight_lt hs s) hp hu

/-- **The table of the upper circles of a twist.** -/
theorem exists_lensTable (hb : IsPreconnected (circleSet (levelCircles G κ))ᶜ)
    (hbf : CurveFamily.IsCurveFamily (levelCircles G κ))
    (hcf : CurveFamily.IsCurveFamily (slowCircles G B i₀ κ ε k)) :
    ∃ n, ∃ T : RegionTable (range ∘ levelCircles G κ) (range ∘ slowCircles G B i₀ κ ε k)
        (range fun _ : Fin 1 => z) (Fin n × Bool) ((Fin n × Bool) ⊕ Unit),
      (0 < n → 2 ≤ d) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  obtain ⟨n, em, -, hemr, hfam⟩ := h.exists_isBandFamily hs
  have hne : ∀ i, em i ≠ i₀ := fun i => hemr.subset (mem_range_self i)
  have hk : |k| < 1 := abs_lt.2 ⟨by linarith [hs.shift_mem.1], by linarith [hs.shift_mem.2]⟩
  obtain ⟨H, hH, hpos, hlow, hup, -⟩ := hfam.exists_lensBands
    (f := fun _ _ => κ) (g := fun _ => slowHeight κ ε k) (fun _ => contDiff_const)
    (fun _ => contDiff_slowHeight) (fun _ _ => rfl) (fun _ => periodic_slowHeight)
    (fun _ _ => h.abs_level_lt) (fun _ => h.abs_slowHeight_lt hs)
    fun _ => ⟨_, _, isTwoCrossing_slowHeight hs.slope_mem.1 hk⟩
  have hsm : ∀ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) := fun c hc =>
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hz : z ∉ circleSet (levelCircles G κ) ∪ circleSet (slowCircles G B i₀ κ ε k) := by
    rintro (hm | hm) <;> obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm <;>
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    · rw [h.level_exp] at hu
      exact h.basepoint_ne i (s, κ) h.abs_level_lt hu
    · by_cases hi : i ≠ i₀ ∨ 0 ≤ Real.sin s
      · rw [h.slow_exp_of_sin i hi] at hu
        exact h.basepoint_ne i _ (h.abs_slowHeight_lt hs s) hu
      · push Not at hi
        obtain ⟨rfl, hs0⟩ := hi
        have := h.twisted_notMem (s, slowHeight κ ε k s) (h.abs_slowHeight_lt hs s) hs0.le
        rw [h.slow_exp, update_self] at hu
        rw [hu] at this
        exact this h.basepoint_mem
  obtain ⟨T, hT⟩ := exists_lensTable_of_single (em := em) hbf hcf (h.crosses_level_slow hs)
    (fun i => hsm _ ((h.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl)
      fun _ => h.abs_level_lt))
    (fun i => hsm _ ((h.isBand_update i).isSmoothEmbedding_graph contDiff_slowHeight
      periodic_slowHeight (h.abs_slowHeight_lt hs))) hemr hH hpos
    (fun i => by rw [hlow, range_graphCircle ((h.isBand _).periodic_graph fun _ => rfl)])
    (fun i => by rw [hup, range_graphCircle ((h.isBand_update _).periodic_graph
      periodic_slowHeight), update_of_ne (hne i)])
    (h.inter_eq_singleton hs) hz (h.isPreconnected_compl_slow hs hb)
  refine ⟨_, T, fun hn => ?_, hT⟩
  by_contra hd
  exact hne ⟨0, hn⟩ (Fin.ext (by omega))

end IsTwistSurface

end FurtherProofs.ContactClass

end
