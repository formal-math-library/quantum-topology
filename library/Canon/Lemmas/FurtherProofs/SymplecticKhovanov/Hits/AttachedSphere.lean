/-
Two maps of the strip that agree off a disc differ by a sphere.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Splicing

/-!
# Maps that agree off a disc

A map of the strip that agrees with another one off a disc in the interior is that one with a sphere
spliced in: the two maps of the disc, the second one read backwards, make up the sphere.

## Main results

* `SeidelSmith.exists_isSpliced_of_eq`: the sphere.
-/

open Filter Set Topology HeegaardFloer
open FloerAnalysis.Orientation (distFrom_add exists_eq_add)

noncomputable section

namespace SeidelSmith

/-- The point of the ray through `z` at the distance `s`. -/
def onRay (s : ℝ) (z : ℂ) : ℂ := (s / ‖z‖) • z

theorem onRay_norm (z : ℂ) : onRay ‖z‖ z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [onRay]
  · simp [onRay, div_self (norm_ne_zero_iff.2 hz)]

theorem norm_onRay (s : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖onRay s z‖ = |s| := by
  rw [onRay, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz),
    Real.norm_eq_abs]

theorem onRay_smul (s : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) : onRay s (a • z) = onRay s z := by
  rw [onRay, norm_smul, Real.norm_of_nonneg ha.le, smul_smul, div_mul_eq_mul_div, mul_comm a,
    mul_div_mul_right _ _ ha.ne', onRay]

theorem continuousAt_onRay {T : Type*} [TopologicalSpace T] {f : T → ℝ} {g : T → ℂ} {t : T}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) (h : g t = 0 → f t = 0) :
    ContinuousAt (fun t => onRay (f t) (g t)) t := by
  by_cases hz : g t = 0
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun t => |f t|) (fun t' => ?_) (by simpa [h hz] using hf.abs.tendsto))
    change ‖_ - onRay (f t) (g t)‖ ≤ _
    rw [show onRay (f t) (g t) = 0 by simp [onRay, hz], sub_zero]
    rcases eq_or_ne (g t') 0 with h₁ | h₁
    · simp [onRay, h₁]
    · rw [norm_onRay _ h₁]
  · exact (hf.div hg.norm (norm_ne_zero_iff.2 hz)).smul hg

variable {X : Type*}

open Classical in
/-- The map `u` of the disc of radius `ρ`, and beyond it the map `w` of this disc read backwards: at
the distance `s` between `ρ` and `2 ρ` it is `w` at the distance `2 ρ - s`. -/
def doubled (u w : ℂ → X) (ρ s : ℝ) (z : ℂ) : X :=
  if s ≤ ρ then u (onRay s z) else w (onRay (2 * ρ - s) z)

variable [TopologicalSpace X]

theorem continuousAt_doubled {u w : ℂ → X} {ρ : ℝ} (hu : Continuous u) (hw : Continuous w)
    (hρ : 0 < ρ) (h : ∀ z : ℂ, ‖z‖ = ρ → u z = w z) {T : Type*} [TopologicalSpace T] {f : T → ℝ}
    {g : T → ℂ} {t : T} (hf : ContinuousAt f t) (hg : ContinuousAt g t) (hz : g t = 0 → f t = 0) :
    ContinuousAt (fun t => doubled u w ρ (f t) (g t)) t := by
  have h₁ : ContinuousAt (fun t => u (onRay (f t) (g t))) t :=
    hu.continuousAt.comp (continuousAt_onRay hf hg hz)
  have h₂ : g t ≠ 0 → ContinuousAt (fun t => w (onRay (2 * ρ - f t) (g t))) t := fun hz0 =>
    hw.continuousAt.comp (continuousAt_onRay (continuousAt_const.sub hf) hg fun h0 => absurd h0 hz0)
  rcases lt_trichotomy (f t) ρ with hs | hs | hs
  · refine h₁.congr ?_
    filter_upwards [hf.eventually_lt_const hs] with a ha
    exact (if_pos ha.le).symm
  · have hz0 : g t ≠ 0 := fun h0 => hρ.ne' (hs.symm.trans (hz h0))
    have e : w (onRay (2 * ρ - f t) (g t)) = u (onRay (f t) (g t)) := by
      rw [hs, two_mul, add_sub_cancel_right, h _ ((norm_onRay _ hz0).trans (abs_of_pos hρ))]
    change Tendsto _ _ (𝓝 (doubled u w ρ (f t) (g t)))
    rw [doubled, if_pos hs.le]
    exact h₁.tendsto.if' (e ▸ (h₂ hz0).tendsto)
  · refine (h₂ fun h0 => (hρ.trans hs).ne' (hz h0)).congr ?_
    filter_upwards [hf.eventually_const_lt hs] with a ha
    exact (if_neg ha.not_ge).symm

/-- **Maps that agree off a disc** in the interior of the strip differ by a sphere. -/
theorem exists_isSpliced_of_eq {u w : ℝ × ℝ → X} {c : ℝ × ℝ} {ρ : ℝ}
    (hw : ContinuousOn w HeegaardFloer.strip) (hu : ContinuousOn u HeegaardFloer.strip) (hρ : 0 < ρ)
    (hdisc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (h : ∀ q ∈ HeegaardFloer.strip, ρ ≤ StripRep.distFrom c q → u q = w q) :
    ∃ S : C(OnePoint ℂ, X), StripRep.IsSpliced w u S c ρ := by
  classical
  -- the two maps in the disc, continued beyond it
  set D : ℂ → ℝ × ℝ := fun z => c + Complex.equivRealProdCLM ((ρ / max ρ ‖z‖) • z) with hD
  have hmax : ∀ z : ℂ, 0 < max ρ ‖z‖ := fun z => hρ.trans_le (le_max_left _ _)
  have hDc : Continuous D := continuous_const.add (Complex.equivRealProdCLM.continuous.comp
    ((continuous_const.div (continuous_const.max continuous_norm) fun z => (hmax z).ne').smul
      continuous_id))
  have hDs : ∀ z, D z ∈ HeegaardFloer.strip := fun z => by
    have h₁ := hdisc (D z) (by
      rw [hD, distFrom_add, norm_smul, Real.norm_of_nonneg (div_pos hρ (hmax z)).le,
        div_mul_eq_mul_div, div_le_iff₀ (hmax z)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le)
    exact ⟨Ioo_subset_Icc_self h₁.1, h₁.2⟩
  have hDe : ∀ z, ‖z‖ ≤ ρ → D z = c + Complex.equivRealProdCLM z := fun z hz => by
    rw [hD]
    simp only
    rw [max_eq_left hz, div_self hρ.ne', one_smul]
  have hU : Continuous (u ∘ D) := hu.comp_continuous hDc hDs
  have hW : Continuous (w ∘ D) := hw.comp_continuous hDc hDs
  have hUW : ∀ z : ℂ, ‖z‖ = ρ → (u ∘ D) z = (w ∘ D) z := fun z hz =>
    h _ (hDs z) (by rw [hDe z hz.le, distFrom_add, hz])
  set G := doubled (u ∘ D) (w ∘ D) ρ with hG
  have hGc : ∀ {T : Type} [TopologicalSpace T] {f : T → ℝ} {g : T → ℂ} {t : T},
      ContinuousAt f t → ContinuousAt g t → (g t = 0 → f t = 0) →
        ContinuousAt (fun t => G (f t) (g t)) t := continuousAt_doubled hU hW hρ hUW
  -- the sphere
  have hS : Continuous fun ζ : ℂ => G (2 * ρ * (‖ζ‖ / (1 + ‖ζ‖))) ζ :=
    continuous_iff_continuousAt.2 fun ζ => hGc (Continuous.continuousAt
      (continuous_const.mul (continuous_norm.div (continuous_const.add continuous_norm)
        fun ζ => (by positivity : (0 : ℝ) < 1 + ‖ζ‖).ne'))) continuousAt_id (by rintro rfl; simp)
  have hlim : Tendsto (fun ζ : ℂ => G (2 * ρ * (‖ζ‖ / (1 + ‖ζ‖))) ζ) (coclosedCompact ℂ)
      (𝓝 (w c)) := by
    rw [coclosedCompact_eq_cocompact]
    have h₁ : Tendsto (fun ζ : ℂ => onRay (2 * ρ - 2 * ρ * (‖ζ‖ / (1 + ‖ζ‖))) ζ) (cocompact ℂ)
        (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ζ => 2 * ρ / (1 + ‖ζ‖)) ?_
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop))
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with ζ hζ
      have h₂ : (0 : ℝ) < 1 + ‖ζ‖ := by positivity
      rw [norm_onRay _ hζ, show 2 * ρ - 2 * ρ * (‖ζ‖ / (1 + ‖ζ‖)) = 2 * ρ / (1 + ‖ζ‖) by
        field_simp; ring, abs_of_nonneg (by positivity)]
    have h₂ := (hW.tendsto 0).comp h₁
    rw [Function.comp_apply, hDe 0 (by simpa using hρ.le), map_zero, add_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
      with ζ hζ
    refine (if_neg (not_le.2 ?_)).symm
    have h₃ : (0 : ℝ) < 1 + ‖ζ‖ := by positivity
    rw [mul_div_assoc', lt_div_iff₀ h₃]
    nlinarith
  -- the homotopy
  set z : ℝ × ℝ → ℂ := fun q => Complex.equivRealProd.symm q - Complex.equivRealProd.symm c with hz
  have hzc : Continuous z := Complex.equivRealProdCLM.symm.continuous.sub continuous_const
  set R : ℝ → ℝ → ℝ := fun τ t => (1 - τ) * min (4 * t) (3 * ρ - 2 * t) + τ * t with hR
  have hK : Continuous fun a : ℝ × ℝ × ℝ => G (R a.1 ‖z a.2‖) (z a.2) :=
    continuous_iff_continuousAt.2 fun a => hGc (Continuous.continuousAt (by fun_prop))
      (hzc.comp continuous_snd).continuousAt fun h0 => by simp [hR, h0, hρ.le]
  have hq : ∀ q, c + Complex.equivRealProdCLM (z q) = q := fun q => by apply Prod.ext <;> simp [hz]
  have hGu : ∀ q, ‖z q‖ ≤ ρ → G ‖z q‖ (z q) = u q := fun q h₁ => by
    rw [hG, doubled, if_pos h₁, onRay_norm, Function.comp_apply, hDe _ h₁, hq]
  refine ⟨OnePoint.continuousMapMk ⟨_, hS⟩ (w c) hlim, hρ, hdisc, rfl,
    fun τ q => if ρ ≤ ‖z q‖ then w q else G (R τ ‖z q‖) (z q), ?_, fun q hq' => ⟨?_, ?_, ?_⟩⟩
  · rintro a ha
    have hwa : ContinuousWithinAt (fun a : ℝ × ℝ × ℝ => w a.2) (Icc 0 1 ×ˢ HeegaardFloer.strip) a :=
      (hw a.2 ha.2).comp continuousWithinAt_snd fun b hb => hb.2
    have hza : Continuous fun a : ℝ × ℝ × ℝ => ‖z a.2‖ := (hzc.comp continuous_snd).norm
    rcases lt_trichotomy ρ ‖z a.2‖ with h₁ | h₁ | h₁
    · refine hwa.congr_of_eventuallyEq ?_ (if_pos h₁.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hza.continuousAt.eventually_const_lt h₁)]
        with b hb using if_pos hb.le
    · have e : G (R a.1 ‖z a.2‖) (z a.2) = w a.2 := by
        rw [← h _ ha.2 h₁.le, ← hGu _ h₁.ge, ← h₁,
          show R a.1 ρ = ρ by simp only [hR]; rw [min_eq_right (by linarith)]; ring]
      change Tendsto _ _ (𝓝 (if ρ ≤ ‖z a.2‖ then w a.2 else _))
      rw [if_pos h₁.le]
      exact hwa.tendsto.if' (e ▸ hK.continuousWithinAt.tendsto)
    · refine hK.continuousWithinAt.congr_of_eventuallyEq ?_ (if_neg h₁.not_ge)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hza.continuousAt.eventually_lt_const h₁)]
        with b hb using if_neg hb.not_ge
  · simp only [StripRep.attachSphere]
    split_ifs with h₁ h₂
    · rfl
    · have h₃ : 0 < ‖z q‖ := lt_of_lt_of_le (half_pos hρ) h₂
      have h₄ : R 0 ‖z q‖ = 3 * ρ - 2 * ‖z q‖ := by
        simp only [hR, sub_zero, one_mul, zero_mul, add_zero]
        exact min_eq_right (by linarith [show ρ / 2 ≤ ‖z q‖ from h₂])
      have h₅ : onRay (2 * ρ - R 0 ‖z q‖) (z q) = (2 - ρ / ‖z q‖) • z q := by
        rw [onRay, h₄]
        congr 1
        field_simp
        ring
      have h₆ : ‖onRay (2 * ρ - R 0 ‖z q‖) (z q)‖ ≤ ρ := by
        rw [norm_onRay _ (norm_pos_iff.1 h₃), h₄, abs_le]
        constructor <;> linarith [show ρ / 2 ≤ ‖z q‖ from h₂, show ‖z q‖ < ρ from not_le.1 h₁]
      rw [hG, doubled, if_neg (by linarith [show ‖z q‖ < ρ from not_le.1 h₁]), Function.comp_apply,
        hDe _ h₆, h₅, map_smul]
      congr 2
    · have h₃ : ‖z q‖ < ρ / 2 := not_le.1 h₂
      have h₄ : R 0 ‖z q‖ = 4 * ‖z q‖ := by
        simp only [hR, sub_zero, one_mul, zero_mul, add_zero]
        exact min_eq_left (by linarith)
      have h₅ : 0 < ρ / 2 - ‖z q‖ := by linarith
      have h₆ : z q / ((ρ / 2 - ‖z q‖ : ℝ) : ℂ) = (ρ / 2 - ‖z q‖)⁻¹ • z q := by
        rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      change _ = G _ (z q / ((ρ / 2 - ‖z q‖ : ℝ) : ℂ))
      rw [h₆, hG, doubled, doubled, onRay_smul _ (inv_pos.2 h₅), onRay_smul _ (inv_pos.2 h₅), h₄,
        norm_smul, Real.norm_of_nonneg (inv_pos.2 h₅).le]
      obtain ⟨a, ha⟩ : ∃ a, a = ρ / 2 - ‖z q‖ := ⟨_, rfl⟩
      have h₇ : 0 < a + ‖z q‖ := by rw [ha]; linarith
      rw [← ha] at h₅ ⊢
      rw [show 2 * ρ * (a⁻¹ * ‖z q‖ / (1 + a⁻¹ * ‖z q‖)) = 4 * ‖z q‖ by
        rw [show ρ = 2 * (a + ‖z q‖) by rw [ha]; ring]
        field_simp
        ring]
  · simp only
    split_ifs with h₁
    · exact (h q hq' h₁).symm
    · rw [show R 1 ‖z q‖ = ‖z q‖ by simp [hR], hGu q (not_le.1 h₁).le]
  · exact fun h₁ τ _ => if_pos h₁

end SeidelSmith
