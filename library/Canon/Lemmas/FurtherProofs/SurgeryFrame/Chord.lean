/-
The chords of a closed curve in space that has a tube.
-/
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The chords of a closed curve

The chords `K t - K s` of a smooth closed curve, divided by `(t - s) (1 - (t - s))`, extend to the
pairs of equal points by the derivative.  If the curve is the core of a tube, they are never
opposite to the vectors from a thin longitude to the curve.

## Main results

* `FurtherProofs.SurgeryFrame.exists_quotient`: the quotients of a continuously differentiable map
  in a fixed direction extend continuously to zero.
* `FurtherProofs.SurgeryFrame.IsTube.exists_chord`: the chords of the core of a tube.
-/

open Set Function MeasureTheory
open scoped Topology

noncomputable section

namespace FurtherProofs.SurgeryFrame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The difference quotients of a continuously differentiable map in the direction `v` extend
continuously to the increment zero, where they are the derivative. -/
theorem exists_quotient [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (v : E) :
    ∃ Q : E × ℝ → F, Continuous Q ∧ (∀ p x, f (p + x • v) - f p = x • Q (p, x)) ∧
      ∀ p, Q (p, 0) = fderiv ℝ f p v := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  refine ⟨fun y => ∫ q in (0 : ℝ)..1, fderiv ℝ f (y.1 + (q * y.2) • v) v, ?_, fun p x => ?_,
    fun p => by simp⟩
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact (hd.comp (by fun_prop)).clm_apply continuous_const
  · rw [← intervalIntegral.integral_smul]
    have h (q : ℝ) : HasDerivAt (fun q : ℝ => f (p + (q * x) • v))
        (x • fderiv ℝ f (p + (q * x) • v) v) q := by
      have h₁ : HasDerivAt (fun q : ℝ => p + (q * x) • v) (x • v) q := by
        simpa using (((hasDerivAt_id q).mul_const x).smul_const v).const_add p
      simpa [comp_def] using (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt q h₁
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => h q)]
    · simp
    · exact (((hd.comp (by fun_prop)).clm_apply continuous_const).const_smul
        x).intervalIntegrable _ _

/-- A compactness argument: if `W` is no multiple of `G` at `r = 0` where `t - s` is zero or one,
then for small `r` the vector `r W` is no multiple `c G` with `(t - s) (1 - (t - s)) ≤ c`. -/
theorem exists_forall_smul_ne {G : ℝ × ℝ → E} {W : ℝ × ℝ × ℝ → E} (hG : Continuous G)
    (hW : Continuous W) (h0 : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → G (s, t) ≠ 0)
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (t - s) * (1 - (t - s)) = 0 →
      ∀ a : ℝ, W (s, t, 0) ≠ a • G (s, t)) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ c : ℝ,
      (t - s) * (1 - (t - s)) ≤ c → r • W (s, t, r) ≠ c • G (s, t) := by
  let Z : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 1 ∩ ({p | p.1 ≤ p.2.1} ∩
    ({p | (1 - p.2.2.2) • W (p.1, p.2.1, p.2.2.1) = p.2.2.2 • G (p.1, p.2.1)} ∩
      {p | (p.2.1 - p.1) * (1 - (p.2.1 - p.1)) * (1 - p.2.2.2) ≤ p.2.2.1 * p.2.2.2}))
  have hZ : IsCompact Z := isCompact_Icc.inter_right <|
    (isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hclosed : IsClosed ((fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) '' Z) :=
    (hZ.image (by fun_prop)).isClosed
  have hmem : (0 : ℝ) ∉ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) '' Z := by
    rintro ⟨⟨s, t, r, b⟩, ⟨⟨hl, hu⟩, hst, heq, hle⟩, hr⟩
    have hs0 : 0 ≤ s := hl.1
    have ht1 : t ≤ 1 := hu.2.1
    have hb1 : b ≤ 1 := hu.2.2.2
    simp only [mem_ofPred_eq] at hst heq hle hr
    subst hr
    rcases hb1.eq_or_lt with rfl | hb
    · exact h0 s t hs0 hst ht1 (by simpa using heq.symm)
    · have hx : (t - s) * (1 - (t - s)) = 0 := by
        refine le_antisymm ?_ (mul_nonneg (by linarith) (by linarith))
        by_contra hc
        nlinarith [mul_pos (not_le.1 hc) (sub_pos.2 hb)]
      refine h s t hs0 hst ht1 hx ((1 - b)⁻¹ * b) ?_
      rw [mul_smul, ← heq, inv_smul_smul₀ (by linarith)]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hclosed.isOpen_compl.mem_nhds hmem)
  refine ⟨min (ε / 2) 1, by positivity, fun r hr s t hs hst ht c hc heq => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
  have hc0 : 0 ≤ c := (mul_nonneg (by linarith) (by linarith)).trans hc
  refine hball (a := r) ?_ ⟨(s, t, r, (r + c)⁻¹ * c), ⟨⟨?_, ?_⟩, hst, ?_, ?_⟩, rfl⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
    linarith [hr.2.trans (min_le_left _ _)]
  · exact ⟨hs, hs.trans hst, hr0.le, by positivity⟩
  · refine ⟨hst.trans ht, ht, hr1, ?_⟩
    show (r + c)⁻¹ * c ≤ 1
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · have h1 : 1 - (r + c)⁻¹ * c = (r + c)⁻¹ * r := by field_simp; ring
    show (1 - (r + c)⁻¹ * c) • W (s, t, r) = ((r + c)⁻¹ * c) • G (s, t)
    rw [h1, mul_smul, mul_smul, heq]
  · have h1 : 1 - (r + c)⁻¹ * c = (r + c)⁻¹ * r := by field_simp; ring
    show (t - s) * (1 - (t - s)) * (1 - (r + c)⁻¹ * c) ≤ r * ((r + c)⁻¹ * c)
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (r + c)⁻¹ * r by positivity)]

variable {τ : ℝ × ℂ → ℝ × ℂ}

/-- The derivative of a tube has period one. -/
theorem IsTube.fderiv_add_one (h : IsTube τ) (s : ℝ) (z : ℂ) :
    fderiv ℝ τ (s + 1, z) = fderiv ℝ τ (s, z) := by
  have h₁ : (fun p => τ (p + (1, 0))) = τ := funext fun p => by
    simpa [Prod.add_def] using h.periodic p.1 p.2
  have h₂ := fderiv_comp_add_right (𝕜 := ℝ) (f := τ) (x := (s, z)) ((1, 0) : ℝ × ℂ)
  rw [h₁] at h₂
  simpa using h₂.symm

/-- Along the core of a tube the derivative across it is no multiple of the derivative along it. -/
theorem IsTube.fderiv_ne_smul (h : IsTube τ) (s a : ℝ) :
    fderiv ℝ τ (s, 0) (0, 1) ≠ a • fderiv ℝ τ (s, 0) (1, 0) := fun he => by
  rw [← map_smul] at he
  simpa using congrArg Prod.snd (h.injective_fderiv _ he)

/-- **Chords.**  The chords of the core of a tube, scaled to have no zeros, are never opposite to
the vectors from a thin longitude to the core. -/
theorem IsTube.exists_chord (h : IsTube τ) :
    ∃ G : ℝ × ℝ → ℝ × ℂ, Continuous G ∧ (∀ s, G (s, s) = fderiv ℝ τ (s, 0) (1, 0)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → G (s, t) ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, G (s, 1) = -G (0, s)) ∧
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ c : ℝ, 0 ≤ c →
        τ (t, 0) - τ (s, (r : ℂ)) ≠ -(c • G (s, t)) ∧ τ (s, 0) - τ (t, (r : ℂ)) ≠ c • G (s, t) := by
  obtain ⟨A, hA, hA₁, hA₀⟩ := exists_quotient h.contDiff (1, 0)
  obtain ⟨B, hB, hB₁, hB₀⟩ := exists_quotient h.contDiff (0, 1)
  have hper : τ (1, 0) = τ (0, 0) := by simpa using h.periodic 0 0
  -- the chords from `s` to `t` and from `s + 1` to `t`
  have hA₂ (s t : ℝ) : τ (t, 0) - τ (s, 0) = (t - s) • A ((s, 0), t - s) := by
    simpa using hA₁ (s, 0) (t - s)
  have hA₃ (s t : ℝ) : τ (t, 0) - τ (s, 0) = (t - s - 1) • A ((s + 1, 0), t - s - 1) := by
    have := hA₁ (s + 1, 0) (t - s - 1)
    rw [h.periodic] at this
    simpa using this
  have hB₂ (s r : ℝ) : τ (s, (r : ℂ)) - τ (s, 0) = r • B ((s, 0), r) := by
    simpa using hB₁ (s, 0) r
  let G (p : ℝ × ℝ) : ℝ × ℂ := A ((p.1, 0), p.2 - p.1) - A ((p.1 + 1, 0), p.2 - p.1 - 1)
  have hG : Continuous G := by fun_prop
  have hG₁ (s t : ℝ) : τ (t, 0) - τ (s, 0) = ((t - s) * (1 - (t - s))) • G (s, t) := by
    linear_combination (norm := module) (1 - (t - s)) • hA₂ s t + (t - s) • hA₃ s t
  have hG₀ (s : ℝ) : G (s, s) = fderiv ℝ τ (s, 0) (1, 0) := by
    have h₂ := hA₃ s s
    simp at h₂
    simp [G, hA₀, ← h₂]
  have hG₂ : G (0, 1) = -fderiv ℝ τ (0, 0) (1, 0) := by
    have h₂ := hA₂ 0 1
    have h₃ := h.fderiv_add_one 0 0
    simp [hper] at h₂ h₃
    simp [G, hA₀, ← h₂, h₃]
  have hne₀ (s : ℝ) : fderiv ℝ τ (s, 0) (1, 0) ≠ 0 := fun he => by
    simpa using congrArg Prod.fst (h.injective_fderiv _ (he.trans (map_zero _).symm))
  have hne (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : G (s, t) ≠ 0 := fun hz => by
    rcases hst.eq_or_lt with rfl | hst
    · exact hne₀ s ((hG₀ s).symm.trans hz)
    obtain ⟨-, k, hk⟩ := h.eq_imp (s, 0) (t, 0) <| by
      rw [eq_comm, ← sub_eq_zero, hG₁, hz, smul_zero]
    have hk₀ : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
    obtain rfl : s = 0 := by linarith
    obtain rfl : t = 1 := by linarith
    exact hne₀ 0 (neg_eq_zero.1 (hG₂.symm.trans hz))
  refine ⟨G, hG, hG₀, hne, fun s hs => ?_, ?_⟩
  · rcases hs.1.eq_or_lt with rfl | h₀
    · rw [hG₂, hG₀]
    rcases hs.2.eq_or_lt with rfl | h₁
    · rw [hG₂, hG₀, neg_neg]
      simpa using congrArg (· (1, 0)) (h.fderiv_add_one 0 0)
    have h₂ := hG₁ s 1
    rw [hper, ← neg_sub, hG₁ 0 s, sub_zero, sub_sub_cancel, mul_comm (1 - s), ← smul_neg] at h₂
    exact (smul_right_injective _ (mul_pos h₀ (sub_pos.2 h₁)).ne' h₂).symm
  have hx (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hx : (t - s) * (1 - (t - s)) = 0) :
      s = t ∨ s = 0 ∧ t = 1 := by
    rcases mul_eq_zero.1 hx with hx | hx
    · exact .inl (sub_eq_zero.1 hx).symm
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨r₁, hr₁, h₁⟩ := exists_forall_smul_ne (W := fun p => B ((p.1, 0), p.2.2)) hG
    (by fun_prop) hne fun s t hs hst ht h₀ a => by
      rcases hx s t hs ht h₀ with rfl | ⟨rfl, rfl⟩
      · simpa [hB₀, hG₀] using h.fderiv_ne_smul s a
      · simpa [hB₀, hG₂] using h.fderiv_ne_smul 0 (-a)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_forall_smul_ne (W := fun p => -B ((p.2.1, 0), p.2.2)) hG
    (by fun_prop) hne fun s t hs hst ht h₀ a => by
      rcases hx s t hs ht h₀ with rfl | ⟨rfl, rfl⟩
      · simpa [hB₀, hG₀, neg_eq_iff_eq_neg] using h.fderiv_ne_smul s (-a)
      · have h₃ := h.fderiv_add_one 0 0
        simp only [zero_add] at h₃
        simpa [hB₀, hG₂, h₃] using h.fderiv_ne_smul 0 a
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr s t hs hst ht c hc => ⟨fun he => ?_, fun he => ?_⟩⟩
  · refine h₁ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ s t hs hst ht
      ((t - s) * (1 - (t - s)) + c) (by linarith) ?_
    linear_combination (norm := module) hG₁ s t - hB₂ s r - he
  · refine h₂ r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩ s t hs hst ht
      ((t - s) * (1 - (t - s)) + c) (by linarith) ?_
    linear_combination (norm := module) hG₁ s t + hB₂ t r + he

end FurtherProofs.SurgeryFrame
