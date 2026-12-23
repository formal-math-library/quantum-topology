/-
Decaying sections moved to another height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightMove
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ScalingContinuity
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds

/-!
# Moved decaying sections

A move of the height is a translation of the time far out and deep at the punctures, so it carries
a section that decays in the ends to one that decays at the same rate.

## Main results

* `FloerTheory.RectangleSigns.IsHeightMove.exists_hasPuncturedDecay`: the moved section decays.
-/

open Set Filter MeasureTheory FloerAnalysis
open HeegaardFloer (strip)
open Complex (equivRealProdCLM)
open scoped ContDiff Topology Real Pointwise

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H K k : ℝ} {g : ℝ → ℝ} {f : ℝ × ℝ → Fin d → ℂ}

/-- Beyond the two punctures the moduli there are not small. -/
theorem cornerSize_of_far {c : ℝ} {x : ℝ × ℝ} (hx : |c| + 1 ≤ |x.2|) :
    1 / 256 ≤ cornerSize c (equivRealProdCLM.symm x) := by
  refine not_lt.1 fun hlt => ?_
  have h1 := abs_sub_le_of_core hlt
  have h2 := abs_sub_abs_le_abs_sub x.2 c
  linarith

/-- Translations of the time keep the strip. -/
theorem vadd_strip (c : ℝ) : ((0, c) : ℝ × ℝ) +ᵥ (strip : Set (ℝ × ℝ)) = strip := by
  ext w
  simp [Set.mem_vadd_set_iff_neg_vadd_mem, strip]

/-- The weights of the decay after a bounded translation. -/
theorem exp_neg_mul_le_translate {s c : ℝ} (hk : 0 ≤ k) (hs : |s| ≤ |c|) (t : ℝ) :
    Real.exp (-k * |t + s|) ≤ Real.exp (k * |c|) * Real.exp (-k * |t|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_add_le (t + s) (-s)
  rw [add_neg_cancel_right, abs_neg] at h1
  nlinarith [mul_le_mul_of_nonneg_left hs hk]

/-- **A moved section decays.** -/
theorem IsHeightMove.exists_hasPuncturedDecay (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hk : 0 < k)
    (hf : Punctured.HasPuncturedDecay ({0, H} : Finset ℝ) K k f) :
    ∃ K', 0 ≤ K' ∧
      Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K' k fun p => f (movePoint g p) := by
  have g0 : g 0 = 0 := hg.low 0 (by norm_num)
  have gh : g h = H := by rw [hg.high h (by simp)]; ring
  obtain ⟨T, c₀, hfar⟩ := hg.far
  set R₀ := |T| + |c₀| + |h| + |H| + 12 with hR₀
  have hE : 1 ≤ Real.exp (k * |c₀|) := Real.one_le_exp (mul_nonneg hk.le (abs_nonneg _))
  have hm : ContDiff ℝ ∞ (movePoint g) :=
    contDiff_fst.prodMk (hg.contDiff.comp contDiff_snd)
  refine Punctured.exists_hasPuncturedDecay_of_ends (f := fun p => f (movePoint g p))
    (isSpaced_pair hh) (hf.contDiffOn.comp (hm.of_le (by simp)).contDiffOn hg.mapsTo_puncturedStrip)
    (fun x hx he => hf.edge_mem _ (hg.mapsTo_puncturedStrip hx) he) hk (R₀ := R₀)
    (K₀ := |K| * Real.exp (k * |c₀|)) (fun x hx hx' => ?_) fun c hc y hy hy' => ?_
  · obtain ⟨U, s, hU, hxU, hs, hgU⟩ : ∃ (U : Set ℝ) (s : ℝ), IsOpen U ∧ x.2 ∈ U ∧ |s| ≤ |c₀| ∧
        ∀ t ∈ U, g t = t + s := by
      rcases le_or_gt x.2 0 with h' | h'
      · refine ⟨Iio (1 / 20), 0, isOpen_Iio, ?_, by simp, fun t ht => ?_⟩
        · show x.2 < 1 / 20
          linarith
        · rw [hg.low t (le_of_lt ht), add_zero]
      · refine ⟨Ioi T, c₀, isOpen_Ioi, ?_, le_rfl, fun t ht => hfar t (le_of_lt ht)⟩
        rw [abs_of_pos h'] at hx'
        show T < x.2
        linarith [le_abs_self T, abs_nonneg c₀, abs_nonneg h, abs_nonneg H]
    have hmx : movePoint g x = x + (0, s) := Prod.ext (by simp [movePoint]) (hgU _ hxU)
    have hy := hg.mapsTo_puncturedStrip hx
    have hy2 : ∀ c' ∈ ({0, H} : Finset ℝ), 1 / 256 ≤ cornerSize c'
        (equivRealProdCLM.symm (movePoint g x)) := fun c' hc' => cornerSize_of_far (by
      rw [hmx]
      have h1 := abs_sub_abs_le_abs_sub x.2 (-s)
      rw [abs_neg, sub_neg_eq_add] at h1
      have h2 : |c'| ≤ |H| := by
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · simp
        · rw [Finset.mem_singleton.1 hc']
      show |c'| + 1 ≤ |x.2 + s|
      linarith [abs_nonneg T, abs_nonneg h])
    obtain ⟨h₀, h₁⟩ := hf.main_le _ hy hy2
    have hexp : Real.exp (-k * |(movePoint g x).2|) ≤ Real.exp (k * |c₀|) * Real.exp (-k * |x.2|) := by
      rw [hmx]
      exact exp_neg_mul_le_translate hk.le hs x.2
    have hb : ∀ {a : ℝ}, a ≤ K * Real.exp (-k * |(movePoint g x).2|) →
        a ≤ |K| * Real.exp (k * |c₀|) * Real.exp (-k * |x.2|) := fun ha => by
      rw [mul_assoc]
      exact ha.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hexp (abs_nonneg K)))
    refine ⟨hb h₀, ?_⟩
    have he : (fun p => f (movePoint g p)) =ᶠ[𝓝[strip] x] fun p => f (p + (0, s)) := by
      filter_upwards [nhdsWithin_le_nhds ((hU.preimage continuous_snd).mem_nhds hxU)] with q hq
      exact congrArg f (Prod.ext (by simp [movePoint]) (hgU _ hq))
    rw [he.fderivWithin_eq (congrArg f hmx), fderivWithin_comp_add_right, vadd_strip, ← hmx]
    exact hb h₁
  · have hgc : g c ∈ ({0, H} : Finset ℝ) := by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simp [g0]
      · simp [Finset.mem_singleton.1 hc, gh]
    have hcg : ∀ s, |s - c| ≤ 1 / 40 → g s = s + (g c - c) := fun s hs => by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [hg.low s (by linarith [(abs_le.1 hs).2]), g0]; ring
      · rw [Finset.mem_singleton.1 hc] at hs ⊢
        rw [gh]
        exact hg.high s hs
    have hsmall : ∀ t : ℝ, t < -2 → Real.exp (2 * π * t) < (1 / 20 : ℝ) ^ 2 := fun t ht => by
      have h1 : Real.exp (2 * π * t) < Real.exp (-12) :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
      refine h1.trans_le ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      calc (((1 : ℝ) / 20) ^ 2)⁻¹ ≤ (2 : ℝ) ^ 12 := by norm_num
        _ ≤ Real.exp 1 ^ 12 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    have hy2 : y.2 < -2 := by
      linarith [abs_nonneg T, abs_nonneg c₀, abs_nonneg h, abs_nonneg H]
    have heq : movePoint g (holoMap (cornerInv c) y) = holoMap (cornerInv (g c)) y :=
      IsHeightMove.movePoint_cornerInv hcg hy.1 (hsmall _ hy2)
    have hle : Real.exp (2 * π * y.2) ≤ 1 / 16 :=
      ((hsmall _ hy2).trans_le (by norm_num)).le
    obtain ⟨h₀, h₁⟩ := hf.corner_le _ hgc y hy hle
    have hb : ∀ {a : ℝ}, a ≤ K * Real.exp (k * y.2) →
        a ≤ |K| * Real.exp (k * |c₀|) * Real.exp (k * y.2) := fun ha =>
      ha.trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans
        (le_mul_of_one_le_right (abs_nonneg K) hE)) (Real.exp_pos _).le)
    refine ⟨hb (by rw [heq]; exact h₀), ?_⟩
    have he : (fun w => f (movePoint g (holoMap (cornerInv c) w))) =ᶠ[𝓝[strip] y]
        fun w => f (holoMap (cornerInv (g c)) w) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds (show y.2 ∈ Iio (-2 : ℝ) from hy2))]
        with w hw hw'
      exact congrArg f (IsHeightMove.movePoint_cornerInv hcg hw.1 (hsmall _ hw'))
    rw [he.fderivWithin_eq (congrArg f heq)]
    exact hb h₁

end FloerTheory.RectangleSigns

end
