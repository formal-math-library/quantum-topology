/-
The scales and the weighted areas for pieces that are put into another one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Placed

/-!
# Scales for glued pieces

When marked points are put in at small scales about some of the marked points of the half plane, the
scale is comparable with the old one away from these points and with that of the new points near
them; and so are the weighted areas.

## Main definitions

* `KnotContact.Gluing.gluedMarks X Y x lam`: the marked points.

## Main results

* `KnotContact.Gluing.scale_outer`, `KnotContact.Gluing.scale_inner`: the scales.
* `KnotContact.Gluing.area_restrict_le`: comparison of weighted areas.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open ScaledHalfPlane (area density scale scale_le_mul_scale)

variable {ι : Type*} [Fintype ι] {X : Finset ℂ} {Y : ι → Finset ℂ} {x lam : ι → ℝ} {C r : ℝ}
  {z : ℂ}

/-- The marked points of a glued piece. -/
def gluedMarks (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam : ι → ℝ) : Finset ℂ :=
  (X \ Finset.univ.image fun i => (x i : ℂ)) ∪
    Finset.univ.biUnion fun i => (Y i).image fun a => lam i * a + x i

theorem mem_gluedMarks {a : ℂ} : a ∈ gluedMarks X Y x lam ↔
    (a ∈ X ∧ ∀ i, a ≠ x i) ∨ ∃ i, ∃ b ∈ Y i, a = lam i * b + x i := by
  simp only [gluedMarks, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
    true_and, not_exists, Finset.mem_biUnion]
  refine or_congr (and_congr_right fun _ => forall_congr' fun i => ne_comm) ?_
  exact exists_congr fun i => exists_congr fun b => and_congr_right fun _ => eq_comm

theorem card_gluedMarks_le {n : ℕ} (hX : X.card ≤ n) (hY : ∀ i, (Y i).card ≤ n) :
    (gluedMarks X Y x lam).card ≤ n + Fintype.card ι * n := by
  refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_le_card
    Finset.sdiff_subset).trans hX) (Finset.card_biUnion_le.trans ?_))
  refine (Finset.sum_le_card_nsmul _ _ n fun i _ => Finset.card_image_le.trans (hY i)).trans_eq ?_
  rw [Finset.card_univ, smul_eq_mul]

/-- Away from the points `x i` the scale for the glued piece is that of the first one. -/
theorem scale_outer (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty) (hYC : ∀ i, ∀ a ∈ Y i, ‖a‖ ≤ C)
    (hxX : ∀ i, (x i : ℂ) ∈ X) (hlam : ∀ i, 0 < lam i) (hz : z ∉ X) (hz' : z ∉ gluedMarks X Y x lam)
    (h : ∀ i, 2 * C * lam i ≤ ‖z - x i‖) :
    scale (gluedMarks X Y x lam) z ≤ 2 * √X.card * scale X z ∧
      scale X z ≤ 2 * √(gluedMarks X Y x lam).card * scale (gluedMarks X Y x lam) z := by
  have hb (i : ι) {a : ℂ} (ha : a ∈ Y i) : ‖lam i * a‖ ≤ ‖z - x i‖ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam i).le]
    nlinarith [h i, mul_le_mul_of_nonneg_left (hYC i a ha) (hlam i).le]
  constructor
  · refine scale_le_mul_scale hX hz hz' zero_le_two fun a ha => ?_
    by_cases hax : ∀ i, a ≠ x i
    · exact ⟨a, mem_gluedMarks.2 (.inl ⟨ha, hax⟩), by linarith [norm_nonneg (z - a)]⟩
    push Not at hax
    obtain ⟨i, rfl⟩ := hax
    obtain ⟨b, hbY⟩ := hY i
    refine ⟨lam i * b + x i, mem_gluedMarks.2 (.inr ⟨i, b, hbY, rfl⟩), ?_⟩
    have h1 := norm_sub_le (z - x i) (lam i * b)
    rw [sub_sub, add_comm (x i : ℂ)] at h1
    linarith [hb i hbY, norm_nonneg (z - x i)]
  · have hg : (gluedMarks X Y x lam).Nonempty := by
      obtain ⟨a, ha⟩ := hX
      by_cases hax : ∀ i, a ≠ x i
      · exact ⟨a, mem_gluedMarks.2 (.inl ⟨ha, hax⟩)⟩
      push Not at hax
      obtain ⟨i, rfl⟩ := hax
      obtain ⟨b, hbY⟩ := hY i
      exact ⟨_, mem_gluedMarks.2 (.inr ⟨i, b, hbY, rfl⟩)⟩
    refine scale_le_mul_scale hg hz' hz zero_le_two fun a ha => ?_
    obtain ⟨haX, -⟩ | ⟨i, b, hbY, rfl⟩ := mem_gluedMarks.1 ha
    · exact ⟨a, haX, by linarith [norm_nonneg (z - a)]⟩
    · refine ⟨x i, hxX i, ?_⟩
      have h1 := norm_sub_norm_le (z - x i) (lam i * b)
      rw [sub_sub, add_comm (x i : ℂ)] at h1
      linarith [hb i hbY]

/-- Near the point `x i` the scale for the glued piece is that of the piece put in there. -/
theorem scale_inner {i : ι} (hY : (Y i).Nonempty) (hYC : ∀ i, ∀ a ∈ Y i, ‖a‖ ≤ C)
    (hx : Function.Injective x) (hxX : ∀ i, (x i : ℂ) ∈ X) (hlam : ∀ i, 0 < lam i)
    (hlam' : ∀ i, C * lam i ≤ r) (hr : ∀ a ∈ X, a ≠ x i → 3 * r ≤ ‖a - x i‖)
    (hz : z ∉ gluedMarks X Y x lam) (h : ‖z - x i‖ ≤ r) :
    scale (gluedMarks X Y x lam) z ≤
        √(Y i).card * scale ((Y i).image fun a => lam i * a + x i) z ∧
      scale ((Y i).image fun a => lam i * a + x i) z ≤
        2 * √(gluedMarks X Y x lam).card * scale (gluedMarks X Y x lam) z := by
  have hb (j : ι) {a : ℂ} (ha : a ∈ Y j) : ‖lam j * a‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam j).le]
    refine (mul_le_mul_of_nonneg_left (hYC j a ha) (hlam j).le).trans ?_
    rw [mul_comm]
    exact hlam' j
  have hsub {a : ℂ} (ha : a ∈ (Y i).image fun a : ℂ => (lam i * a + x i : ℂ)) :
      a ∈ gluedMarks X Y x lam := by
    obtain ⟨b, hbY, rfl⟩ := Finset.mem_image.1 ha
    exact mem_gluedMarks.2 (.inr ⟨i, b, hbY, rfl⟩)
  have hz' : z ∉ (Y i).image fun a : ℂ => (lam i * a + x i : ℂ) := fun h => hz (hsub h)
  obtain ⟨c, hcY⟩ := hY
  constructor
  · refine (scale_le_mul_scale ⟨_, Finset.mem_image_of_mem _ hcY⟩ hz' hz zero_le_one fun a ha =>
      ⟨a, hsub ha, (one_mul _).ge⟩).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_image_le))
      (by unfold scale; positivity)
  · refine scale_le_mul_scale ⟨_, hsub (Finset.mem_image_of_mem _ hcY)⟩ hz hz' zero_le_two
      fun a ha => ?_
    by_cases hai : a ∈ (Y i).image fun a : ℂ => (lam i * a + x i : ℂ)
    · exact ⟨a, hai, by linarith [norm_nonneg (z - a)]⟩
    have h1 : 2 * r ≤ ‖a - x i‖ := by
      obtain ⟨haX, hax⟩ | ⟨j, b, hbY, rfl⟩ := mem_gluedMarks.1 ha
      · linarith [hr a haX (hax i), (norm_nonneg (z - x i)).trans h]
      · have hji : j ≠ i := by
          rintro rfl
          exact hai (Finset.mem_image_of_mem _ hbY)
        have h2 := hr (x j) (hxX j) fun h => hji (hx (Complex.ofReal_injective h))
        have h3 := norm_sub_le (lam j * b + x j - x i : ℂ) (lam j * b)
        have h4 : (lam j * b + x j - x i : ℂ) - lam j * b = x j - x i := by ring
        rw [h4] at h3
        linarith [hb j hbY]
    refine ⟨_, Finset.mem_image_of_mem _ hcY, ?_⟩
    have h2 : ‖z - (lam i * c + x i)‖ ≤ ‖z - x i‖ + ‖lam i * c‖ := by
      have := norm_sub_le (z - x i) (lam i * c)
      rwa [sub_sub, add_comm (x i : ℂ)] at this
    have h3 : ‖a - x i‖ ≤ ‖z - x i‖ + ‖z - a‖ := by
      have := norm_sub_le (z - x i) (z - a)
      rwa [sub_sub_sub_cancel_left] at this
    linarith [hb i hcY]

/-- The weighted densities for two scales. -/
theorem weight_mul_density_le {σ σ' k p q δ : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (hk1 : 1 ≤ k)
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hpq : p ≤ q) (h : σ ≤ k * σ') :
    (σ' ^ (-δ) * p) ^ 4 * (σ' ^ 2)⁻¹ ≤ (k ^ δ * k) ^ 4 * ((σ ^ (-δ) * q) ^ 4 * (σ ^ 2)⁻¹) := by
  have hk : 0 < k := zero_lt_one.trans_le hk1
  have h1 : σ' ^ (-δ) ≤ k ^ δ * σ ^ (-δ) := by
    rw [Real.rpow_neg hσ'.le, Real.rpow_neg hσ.le, ← div_eq_mul_inv, ← Real.div_rpow hk.le hσ.le,
      ← Real.inv_rpow hσ'.le]
    refine Real.rpow_le_rpow (inv_nonneg.2 hσ'.le) ?_ hδ
    rw [inv_le_iff_one_le_mul₀ hσ', div_mul_eq_mul_div, one_le_div hσ]
    exact h
  have h2 : (σ' ^ 2)⁻¹ ≤ k ^ 4 * (σ ^ 2)⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1 (by simp : 2 ≤ 4))
      (by positivity))
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
      one_le_div (by positivity), ← mul_pow]
    gcongr
  calc (σ' ^ (-δ) * p) ^ 4 * (σ' ^ 2)⁻¹
      ≤ (k ^ δ * σ ^ (-δ) * q) ^ 4 * (k ^ 4 * (σ ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

/-- A comparison of the weighted areas. -/
theorem area_restrict_le {X X' : Finset ℂ} {w w' : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K) {S : Set ℂ}
    (hS : MeasurableSet S) (h : ∀ z ∈ upperHalf, z ∈ S → z ∉ X → z ∉ X' →
      w' z ^ 4 * density X' z ≤ K * (w z ^ 4 * density X z)) :
    (area X' w').restrict S ≤ ENNReal.ofReal K • area X w := by
  rw [area, restrict_withDensity hS, area, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (withDensity_mono ?_) ((restrict_withDensity hS _).ge.trans
    Measure.restrict_le_self)
  have hn (X : Finset ℂ) : ∀ᵐ z ∂(volume.restrict upperHalf).restrict S, z ∉ X :=
    ae_restrict_of_ae (ae_restrict_of_ae (X.countable_toSet.ae_notMem volume))
  filter_upwards [ae_restrict_mem hS, hn X, hn X',
    ae_restrict_of_ae (ae_restrict_mem (measurableSet_le measurable_const Complex.measurable_im))]
    with z h1 h2 h3 h4
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (h z h4 h1 h2 h3)

/-- A bound of the weighted area. -/
theorem area_le {w : ℂ → ℝ} {K : ℝ} {S : Set ℂ} (hS : MeasurableSet S)
    (h : ∀ z ∈ upperHalf, z ∈ S → z ∉ X → w z ^ 4 * density X z ≤ K) :
    area X w S ≤ ENNReal.ofReal K * volume S := by
  rw [area, withDensity_apply _ hS]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal K) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hS,
      ae_restrict_of_ae (ae_restrict_of_ae (X.countable_toSet.ae_notMem volume)),
      ae_restrict_of_ae (ae_restrict_mem (measurableSet_le measurable_const Complex.measurable_im))]
      with z h1 h2 h3
    exact ENNReal.ofReal_le_ofReal (h z h3 h1 h2)
  · rw [setLIntegral_const]
    exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)

/-- Norms for comparable measures. -/
theorem eLpNorm_le_ofReal_mul {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ ν : Measure α} {m : ℝ} (hm : 0 ≤ m) (h : ν ≤ ENNReal.ofReal (m ^ 4) • μ) (f : α → E) :
    eLpNorm f 4 ν ≤ ENNReal.ofReal m * eLpNorm f 4 μ := by
  refine (eLpNorm_le_of_measure_le_smul h).trans_eq ?_
  rw [smul_eq_mul, ENNReal.ofReal_pow hm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The norm of a sum up to a factor, where only one summand is measurable. -/
theorem eLpNorm_le_two_mul_add {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → E} {g : α → F} {h : α → ℝ}
    (hh : Measurable h) (hf : ∀ᵐ z ∂μ, ‖f z‖ₑ ≤ ‖g z‖ₑ + ‖h z‖ₑ) :
    eLpNorm f 4 μ ≤ 2 * (eLpNorm g 4 μ + eLpNorm h 4 μ) := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤), h4]
  have h1 : ∫⁻ z, ‖f z‖ₑ ^ (4 : ℝ) ∂μ ≤
      (2 : ℝ≥0∞) ^ (3 : ℝ) * (∫⁻ z, ‖g z‖ₑ ^ (4 : ℝ) ∂μ + ∫⁻ z, ‖h z‖ₑ ^ (4 : ℝ) ∂μ) := by
    rw [← lintegral_add_right _ (hh.enorm.pow_const _), ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae (hf.mono fun z hz => ?_)
    refine (ENNReal.rpow_le_rpow hz (by norm_num)).trans ?_
    have := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖g z‖ₑ ‖h z‖ₑ (p := 4) (by norm_num)
    norm_num at this ⊢
    exact this
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine mul_le_mul' ?_ (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
  rw [← ENNReal.rpow_mul]
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
    (by norm_num : (3 : ℝ) * (1 / 4) ≤ 1)).trans_eq (ENNReal.rpow_one 2)

end KnotContact.Gluing
