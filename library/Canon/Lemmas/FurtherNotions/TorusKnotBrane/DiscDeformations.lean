/-
The deformations of an invariant disc as a representation of the circle.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscObstructions

/-!
# The deformations of a disc

The third component of a deformation vanishes, and the first two are proportional.  So a deformation
is given by the modes `-k` of its first component with `0 ≤ k ≤ min (Pμ) (Qμ)`.  They are complex
numbers for `k > 0` and an imaginary number for `k = 0`.

## Main results

* `FurtherNotions.TorusKnotBrane.finrank_weightPart_discH0`: the weights.
* `FurtherNotions.TorusKnotBrane.finrank_weightPart_zero_discH0`: the fixed part.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open Complex ComplexConjugate Metric Real GromovWitten.TorusKnotBrane

variable {P Q μ : ℕ} {ε κ₀ κ₁ : ℝ} {s : puncturedSections}

/-- A section that extends to the disc is determined by its modes. -/
theorem eq_zero_of_sectionMode (hs : s ∈ (interiorSections P Q μ).toSubmodule)
    (h : ∀ i k, sectionMode P Q μ i k s = 0) : s = 0 := by
  obtain ⟨F, hF, hsF⟩ := hs
  have h0 (i : Fin 3) : Set.EqOn (fun t => F t i) 0 (ball 0 1) := by
    have hd : DifferentiableOn ℂ (fun t => F t i) (ball 0 1) := differentiableOn_pi.1 hF i
    have hr : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    have hp := (hd.mono (closedBall_subset_ball (hr.trans_lt (by norm_num)))).hasFPowerSeriesOnBall
      (by norm_num)
    refine (hd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) ?_
    filter_upwards [hp.hasFPowerSeriesAt.eventually_hasSum_sub] with w hw
    refine hw.unique ((hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun n => ?_)
    have h1 : circleAverage (fun t => t ^ (-(n - discWeight P Q μ i + discWeight P Q μ i)) *
      s.1 t i) 0 (1 / 2) = 0 := h i (n - discWeight P Q μ i)
    rw [circleAverage_eq_circleIntegral (by norm_num)] at h1
    refine Eq.trans ?_ ((congrArg (w ^ n • ·) h1).trans (smul_zero _))
    rw [cauchyPowerSeries_apply, hr, smul_comm (w ^ n), ← circleIntegral.integral_smul (w ^ n)]
    congr 1
    refine circleIntegral.integral_congr (by norm_num) fun t ht => ?_
    rw [mem_sphere_zero_iff_norm] at ht
    have ht0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ by norm_num)
    simp only [sub_zero, sub_add_cancel, zpow_neg, zpow_natCast, smul_eq_mul, div_pow,
      hsF (mem_puncturedDisc.2 ⟨ht ▸ by norm_num, ht0⟩)]
    ring
  refine Subtype.ext (funext fun t => ?_)
  by_cases ht : t ∈ puncturedDisc
  · rw [hsF ht]
    exact funext fun i => h0 i ht.1
  · exact s.2.2 t ht

/-- The modes of a deformation of the disc. -/
theorem sectionMode_of_deformation (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (h₀ : 0 < κ₀)
    (h₁ : 0 < κ₁)
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    (hs : s ∈ (interiorSections P Q μ).toSubmodule)
    (hs' : s ∈ (boundarySections P Q ε μ).toSubmodule) (k : ℤ) :
    sectionMode P Q μ 2 k s = 0 ∧
      sectionMode P Q μ 0 k s = -conj (sectionMode P Q μ 0 (-k) s) ∧
      P * sectionMode P Q μ 0 k s = Q * sectionMode P Q μ 1 k s := by
  have hP' : (0 : ℤ) < P * μ := by positivity
  have hQ' : (0 : ℤ) < Q * μ := by positivity
  have hκ₀ : (κ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₀.ne'
  have h2 (k : ℤ) : sectionMode P Q μ 2 k s = 0 := by
    rcases lt_or_ge k ((P + Q) * μ) with hk | hk
    · exact sectionMode_eq_zero hs (by simp [discWeight]; linarith)
    · obtain ⟨e0, e1, e2⟩ := sectionMode_tangent hT hs' k
      rw [sectionMode_eq_zero hs (i := 0) (k := -k) (by simp [discWeight]; linarith),
        sectionMode_eq_zero hs (i := 2) (k := -k) (by simp [discWeight]; linarith)] at e0 e2
      rw [sectionMode_eq_zero hs (i := 1) (k := -k) (by simp [discWeight]; linarith)] at e1 e2
      rw [sectionMode_eq_zero hs (i := 2) (k := -k) (by simp [discWeight]; linarith)] at e1
      simp only [map_zero, add_zero, sub_zero] at e0 e1 e2
      have hD : ((P ^ 2 + Q ^ 2 + κ₀ * κ₁ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      refine (mul_eq_zero.1 ?_).resolve_left hD
      push_cast
      linear_combination P * e0 - Q * e1 + κ₀ * e2
  obtain ⟨e0, e1, e2⟩ := sectionMode_tangent hT hs' k
  simp only [h2, map_zero, add_zero, sub_zero, mul_zero] at e0 e1 e2
  have e0 := (mul_eq_zero.1 e0).resolve_left hκ₀
  have e1 := (mul_eq_zero.1 e1).resolve_left hκ₀
  exact ⟨h2 k, eq_neg_of_add_eq_zero_left e0, by linear_combination (P * e0 - Q * e1 - e2) / 2⟩

/-- A deformation of the disc is determined by the modes of its first component. -/
theorem deformation_eq_zero (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (h₀ : 0 < κ₀) (h₁ : 0 < κ₁)
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    (hs : s ∈ (interiorSections P Q μ).toSubmodule)
    (hs' : s ∈ (boundarySections P Q ε μ).toSubmodule)
    (h : ∀ n : ℕ, sectionMode P Q μ 0 (-n) s = 0) : s = 0 := by
  have hm := sectionMode_of_deformation hP hQ hμ h₀ h₁ hT hs hs'
  have h0 (k : ℤ) : sectionMode P Q μ 0 k s = 0 := by
    rcases k.natAbs_eq with hk | hk
    · rw [(hm k).2.1, hk, h, map_zero, neg_zero]
    · rw [hk, h]
  refine eq_zero_of_sectionMode hs (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2
    ⟨fun k => ?_, fun k => (hm k).1⟩⟩)
  have h1 := (hm k).2.2
  rw [h0, mul_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 hQ.ne')

/-- The deformation of weight `k` with a given mode. -/
theorem exists_deformation (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ)
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    {k : ℕ} (hk : k ≤ min (P * μ) (Q * μ)) {b : ℂ} (hb : k = 0 → conj b = -b) :
    ∃ s ∈ (interiorSections P Q μ).toSubmodule, s ∈ (boundarySections P Q ε μ).toSubmodule ∧
      ∀ n : ℕ, sectionMode P Q μ 0 (-n) s = if n = k then b else 0 := by
  have hP' : (0 : ℤ) < P * μ := by positivity
  have hQ' : (0 : ℤ) < Q * μ := by positivity
  obtain ⟨hp, hq⟩ := le_min_iff.1 hk
  zify at hp hq
  let d : ℤ → ℂ := fun n => if n = -k then b else if n = k then -conj b else 0
  have hd (n : ℤ) : conj (d (-n)) = -d n := by
    simp only [d, neg_eq_iff_eq_neg, neg_neg]
    split_ifs
    · exact hb (by omega)
    · rw [neg_neg]
    · rw [map_neg, conj_conj]
    · rw [map_zero, neg_zero]
  have hd0 {n : ℤ} (hn : n < -k) : d n = 0 := by
    simp only [d]
    rw [if_neg (by omega), if_neg (by omega)]
  have hi : modeSection P Q μ ![d, (P / Q : ℂ) • d, 0] ∈ (interiorSections P Q μ).toSubmodule := by
    refine modeSection_mem_interiorSections (Fin.forall_fin_succ.2 ⟨fun n _ hn => ?_,
      Fin.forall_fin_two.2 ⟨fun n _ hn => ?_, fun _ _ _ => rfl⟩⟩)
    · exact hd0 (by simp [discWeight] at hn; linarith)
    · have h : d n = 0 := hd0 (by simp [discWeight] at hn; linarith)
      simp [h]
  refine ⟨_, hi, modeSection_mem_boundarySections hT fun n => ?_, fun n => ?_⟩
  · have h : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    simp [hd]
    field_simp
    ring
  · rcases lt_or_ge (n : ℤ) ((P + Q) * μ) with hn | hn
    · rw [sectionMode_modeSection _ _ _ _ _ (Finset.mem_Ioo.2 ⟨by linarith, by linarith⟩)]
      simp only [d, Matrix.cons_val_zero, neg_inj, Nat.cast_inj]
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
    · rw [sectionMode_eq_zero hi (by simp [discWeight]; linarith), if_neg]
      rintro rfl
      linarith

/-- The modes `-k` with `k ≥ 0` of the first component of a deformation. -/
def deformationModes (P Q : ℕ) (ε : ℝ) (μ : ℕ) : discH0 P Q ε μ →ₗ[ℝ] (ℕ → ℂ) :=
  LinearMap.pi fun n => (sectionMode P Q μ 0 (-n)).domRestrict
    (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toSubmodule


/-- The modes determine the deformation. -/
theorem deformationModes_injective (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    Function.Injective (deformationModes P Q ε μ) := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  exact (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext
    (deformation_eq_zero hP hQ hμ h₀ h₁ hT v.2.1 v.2.2 (congrFun hv))

/-- The circle acts on the modes by characters. -/
theorem deformationModes_apply (P Q : ℕ) (ε : ℝ) (μ : ℕ) (a : Circle)
    (v : discH0 P Q ε μ) (n : ℕ) :
    deformationModes P Q ε μ ((discH0 P Q ε μ).ρ a v) n =
      (a : ℂ) ^ n * deformationModes P Q ε μ v n :=
  (sectionMode_sectionRotation P Q μ a v.1 0 (-n)).trans (by rw [neg_neg, zpow_natCast]; rfl)

/-- The deformations of weight `k` are given by one mode, which is imaginary for `k = 0` and
vanishes if `k` is greater than a winding of the disc. -/
theorem finrank_weightPart_eq (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) {k : ℕ}
    {W : Submodule ℝ ℂ}
    (hW : ∀ b, b ∈ W ↔ (k = 0 → conj b = -b) ∧ (min (P * μ) (Q * μ) < k → b = 0)) :
    Module.finrank ℝ (weightPart (discH0 P Q ε μ).ρ k) = Module.finrank ℝ W := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hL := deformationModes_injective hP hQ hμ ε
  have hρ (v : discH0 P Q ε μ) : v ∈ weightPart (discH0 P Q ε μ).ρ k ↔
      ∀ n, n ≠ k → deformationModes P Q ε μ v n = 0 :=
    mem_weightPart_iff (n := fun n => n) hL (deformationModes_apply P Q ε μ)
  let f : weightPart (discH0 P Q ε μ).ρ k →ₗ[ℝ] ℂ :=
    (LinearMap.proj k ∘ₗ deformationModes P Q ε μ).domRestrict _
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext (hL (funext fun n => ?_))
    rw [Submodule.coe_zero, map_zero, Pi.zero_apply]
    by_cases hn : n = k
    · rw [hn]
      exact hv
    · exact (hρ _).1 v.2 n hn
  have hr : LinearMap.range f = W := by
    ext b
    rw [hW]
    constructor
    · rintro ⟨v, rfl⟩
      have hm := sectionMode_of_deformation hP hQ hμ h₀ h₁ hT v.1.2.1 v.1.2.2 (-k)
      refine ⟨?_, fun hk => ?_⟩
      · rintro rfl
        rw [Nat.cast_zero, neg_zero, neg_zero] at hm
        exact (neg_eq_iff_eq_neg.2 hm.2.1).symm
      · rcases min_lt_iff.1 hk with hk | hk <;> zify at hk
        · have h := hm.2.2
          rw [sectionMode_eq_zero v.1.2.1 (i := 1) (by simp [discWeight]; linarith), mul_zero] at h
          exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hP.ne')
        · exact sectionMode_eq_zero v.1.2.1 (by simp [discWeight]; linarith)
    · rintro ⟨h1, h2⟩
      rcases le_or_gt k (min (P * μ) (Q * μ)) with hk | hk
      · obtain ⟨s, hs, hs', h⟩ := exists_deformation hP hQ hμ hT hk h1
        exact ⟨⟨⟨s, hs, hs'⟩, (hρ _).2 fun n hn => (h n).trans (if_neg hn)⟩,
          (h k).trans (if_pos rfl)⟩
      · exact ⟨0, (map_zero f).trans (h2 hk).symm⟩
  rw [← hr, LinearMap.finrank_range_of_inj hf]

/-- **The weights of the circle on the deformations of a disc.** -/
theorem finrank_weightPart_discH0 (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) {k : ℕ}
    (hk : 0 < k) : Module.finrank ℝ (weightPart (discH0 P Q ε μ).ρ k) =
      if k ≤ min (P * μ) (Q * μ) then 2 else 0 := by
  split_ifs with h
  · rw [finrank_weightPart_eq hP hQ hμ ε (W := ⊤) fun b => ?_, finrank_top, finrank_real_complex]
    exact iff_of_true trivial ⟨fun h0 => absurd h0 hk.ne', fun h1 => absurd h h1.not_ge⟩
  · rw [finrank_weightPart_eq hP hQ hμ ε (W := ⊥) fun b => ?_, finrank_bot]
    exact ⟨fun h1 => ⟨fun h0 => absurd h0 hk.ne', fun _ => h1⟩, fun h1 => h1.2 (not_le.1 h)⟩

/-- The deformations that the circle fixes turn the disc in itself. -/
theorem finrank_weightPart_zero_discH0 (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    Module.finrank ℝ (weightPart (discH0 P Q ε μ).ρ 0) = 1 := by
  rw [finrank_weightPart_eq hP hQ hμ ε (W := ℝ ∙ I) fun b => ?_, finrank_span_singleton I_ne_zero]
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun _ => by simp, fun h => absurd h (Nat.not_lt_zero _)⟩
  · rintro ⟨h, -⟩
    have h1 := congrArg re (h rfl)
    rw [conj_re, neg_re] at h1
    exact ⟨b.im, Complex.ext (by simp; linarith) (by simp)⟩

end FurtherNotions.TorusKnotBrane
