/-
Norms of functions on the half plane with glued marked points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.GluedScale
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CutOff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Norms for glued pieces

Marked points are put into small half discs about some of the marked points of the half plane.  A
function is bounded by one for the old marked points outside these half discs, by one for the new
marked points inside, and by small constants in between; this bounds its norm.

## Main definitions

* `KnotContact.Gluing.IsMarkNest X Y x lam n C r`: marked points that are put in at small scales.
* `KnotContact.Gluing.neckAnnulus x lam i`: the annulus where the pieces meet.

## Main results

* `KnotContact.Gluing.exists_eLpNorm_glued_le`: the bound of the norm.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open ScaledHalfPlane (area density_eq eLpNorm_comp_affine scale scale_image_eq scale_nonneg
  scale_pos)

variable {ι : Type*} [Fintype ι] {X : Finset ℂ} {Y : ι → Finset ℂ} {x lam : ι → ℝ} {C r δ : ℝ}

/-- Marked points that are put into half discs of radius `r` about the points `x i`, at small
scales. -/
structure IsMarkNest (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam : ι → ℝ) (n : ℕ) (C r : ℝ) :
    Prop where
  nonempty : X.Nonempty
  nonempty_inner : ∀ i, (Y i).Nonempty
  card_le : X.card ≤ n
  card_inner_le : ∀ i, (Y i).card ≤ n
  norm_le : ∀ i, ∀ a ∈ Y i, ‖a‖ ≤ C
  injective : Function.Injective x
  mem : ∀ i, (x i : ℂ) ∈ X
  abs_le : ∀ i, |x i| ≤ C
  apart : ∀ i, ∀ a ∈ X, a ≠ x i → 3 * r ≤ ‖a - x i‖
  pos : ∀ i, 0 < lam i
  small : ∀ i, 2 * Real.exp 1 * C * √(lam i) ≤ 1
  le_radius : ∀ i, C * lam i ≤ r
  sqrt_lt_radius : ∀ i, Real.exp 1 * √(lam i) < r

namespace IsMarkNest
variable {n : ℕ} {i : ι} {z : ℂ} (h : IsMarkNest X Y x lam n C r)

include h

theorem nonempty_glued : (gluedMarks X Y x lam).Nonempty := by
  obtain ⟨a, ha⟩ := h.nonempty
  by_cases hax : ∀ i, a ≠ x i
  · exact ⟨a, mem_gluedMarks.2 (.inl ⟨ha, hax⟩)⟩
  push Not at hax
  obtain ⟨i, rfl⟩ := hax
  obtain ⟨b, hb⟩ := h.nonempty_inner i
  exact ⟨_, mem_gluedMarks.2 (.inr ⟨i, b, hb, rfl⟩)⟩

omit [Fintype ι] in
theorem mul_le_sqrt (i : ι) : 2 * Real.exp 1 * C * lam i ≤ √(lam i) := by
  have h2 := mul_le_mul_of_nonneg_right (h.small i) (Real.sqrt_nonneg (lam i))
  rwa [mul_assoc, Real.mul_self_sqrt (h.pos i).le, one_mul] at h2

private theorem scale_glued_le {σ : ℝ}
    (hσ : σ ≤ 2 * √(gluedMarks X Y x lam).card * scale (gluedMarks X Y x lam) z) :
    σ ≤ 2 * √(n + Fintype.card ι * n : ℕ) * scale (gluedMarks X Y x lam) z := by
  have := card_gluedMarks_le (x := x) (lam := lam) h.card_le h.card_inner_le
  refine hσ.trans (mul_le_mul_of_nonneg_right ?_ (scale_nonneg _ _))
  gcongr

/-- The scale away from the marked points that are put in. -/
theorem scale_outer (hz : z ∉ X) (hz' : z ∉ gluedMarks X Y x lam)
    (hS : ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖) :
    scale (gluedMarks X Y x lam) z ≤ 2 * √n * scale X z ∧
      scale X z ≤ 2 * √(n + Fintype.card ι * n : ℕ) * scale (gluedMarks X Y x lam) z := by
  obtain ⟨h1, h2⟩ := Gluing.scale_outer h.nonempty h.nonempty_inner h.norm_le h.mem h.pos hz hz'
    fun i => le_of_mul_le_mul_left (by linarith [h.mul_le_sqrt i, hS i]) (Real.exp_pos 1)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right ?_ (scale_nonneg _ _)), h.scale_glued_le h2⟩
  have := h.card_le
  gcongr

/-- The scale near the marked points that are put in. -/
theorem scale_inner (hz : z ∉ gluedMarks X Y x lam) (hzr : ‖z - x i‖ ≤ r) :
    scale (gluedMarks X Y x lam) z ≤ √n * (lam i * scale (Y i) ((z - x i) / lam i)) ∧
      lam i * scale (Y i) ((z - x i) / lam i) ≤
        2 * √(n + Fintype.card ι * n : ℕ) * scale (gluedMarks X Y x lam) z := by
  obtain ⟨h1, h2⟩ := Gluing.scale_inner (h.nonempty_inner i) h.norm_le h.injective h.mem h.pos
    h.le_radius (h.apart i) hz hzr
  rw [scale_image_eq (h.pos i)] at h1 h2
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (mul_nonneg (h.pos i).le (scale_nonneg _ _))), h.scale_glued_le h2⟩
  exact_mod_cast h.card_inner_le i

end IsMarkNest

/-- The weight of a point near the punctures is bounded. -/
theorem one_add_norm_sq_rpow_le (hδ : 0 ≤ δ) {a : ℝ} (ha : |a| ≤ C) {z : ℂ}
    (hz : ‖z - a‖ ≤ r) : (1 + ‖z‖ ^ 2) ^ δ ≤ (1 + (C + r) ^ 2) ^ δ := by
  have h1 : ‖z‖ ≤ C + r := by
    have h2 := norm_add_le (z - a) a
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  gcongr

theorem ae_area {X : Finset ℂ} {w : ℂ → ℝ} : ∀ᵐ z ∂area X w, z ∈ upperHalf ∧ z ∉ X := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const Complex.measurable_im),
    ae_restrict_of_ae (X.countable_toSet.ae_notMem volume)] with z h1 h2
  exact ⟨h1, h2⟩

/-- The part of the norm near one of the pieces that are put in. -/
theorem exists_eLpNorm_inner_le (n : ℕ) (C : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (A : ℝ)
    (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam : ι → ℝ) (f g : ℂ → Vec) (i : ι),
      IsMarkNest X Y x lam n C r →
      (∀ z ∈ upperHalf, z ∉ gluedMarks X Y x lam → Real.exp 1 * ‖z - x i‖ < √(lam i) →
        ‖f z‖ ≤ A * ‖g ((z - x i) / lam i)‖) →
      eLpNorm f 4 ((area (gluedMarks X Y x lam) (endWeight (gluedMarks X Y x lam) δ δ)).restrict
        {z | Real.exp 1 * ‖z - x i‖ < √(lam i)}) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (lam i ^ (-δ)) *
            eLpNorm g 4 (area (Y i) (endWeight (Y i) δ 0))) := by
  set k : ℝ := 2 * √(n + Fintype.card ι * n : ℕ) + 1 with hk
  set B : ℝ := (1 + (C + r) ^ 2) ^ δ with hB
  refine ⟨A * (k ^ δ * k * B), by positivity, fun X Y x lam f g i h hf => ?_⟩
  have hS : MeasurableSet {z : ℂ | Real.exp 1 * ‖z - x i‖ < √(lam i)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hl := h.pos i
  have hs : 0 < √(lam i) := Real.sqrt_pos.2 hl
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hSr {z : ℂ} (hz : Real.exp 1 * ‖z - x i‖ < √(lam i)) : ‖z - x i‖ ≤ r := by
    have h1 := h.sqrt_lt_radius i
    nlinarith [norm_nonneg (z - x i)]
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  have hm : (area (gluedMarks X Y x lam) (endWeight (gluedMarks X Y x lam) δ δ)).restrict
      {z | Real.exp 1 * ‖z - x i‖ < √(lam i)} ≤
        ENNReal.ofReal ((k ^ δ * k * B * lam i ^ (-δ)) ^ 4) •
          area ((Y i).image fun a => lam i * a + x i)
            fun z => endWeight (Y i) δ 0 ((z - x i) / lam i) := by
    refine area_restrict_le (by positivity) hS fun z hz hzS hzi hzg => ?_
    obtain ⟨-, h2⟩ := h.scale_inner hzg (hSr hzS)
    rw [← scale_image_eq hl] at h2
    have hYi : ((Y i).image fun a : ℂ => (lam i * a + x i : ℂ)).Nonempty :=
      (h.nonempty_inner i).image _
    have hg := h.nonempty_glued
    have h3 := weight_mul_density_le (scale_pos hYi hzi) (scale_pos hg hzg) hk1 hδ (by positivity)
      (one_add_norm_sq_rpow_le hδ (h.abs_le i) (hSr hzS)) (h2.trans (mul_le_mul_of_nonneg_right
        (lt_add_one _).le (scale_nonneg _ _)))
    rw [density_eq hg hzg, density_eq hYi hzi]
    refine h3.trans_eq ?_
    rw [scale_image_eq hl, Real.mul_rpow hl.le (scale_nonneg _ _), endWeight, Real.rpow_zero]
    ring
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z => g ((z - x i) / lam i)) (c := A) ?_
    4).trans ?_
  · filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ae_area] with z h1 h2
    exact hf z h2.1 h2.2 h1
  rw [ENNReal.ofReal_mul hA, mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_le_ofReal_mul (by positivity) hm _).trans_eq ?_)
  have h1 := eLpNorm_comp_affine hl one_pos (x i) (Y i) (endWeight (Y i) δ 0) g
  simp only [one_smul, inv_one, one_mul] at h1
  rw [h1, ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- The annulus about the point `x i` where the pieces meet. -/
def neckAnnulus (x lam : ι → ℝ) (i : ι) : Set ℂ :=
  {z | √(lam i) ≤ Real.exp 1 * ‖z - x i‖ ∧ ‖z - x i‖ ≤ Real.exp 1 * √(lam i)}

omit [Fintype ι] in
theorem measurableSet_neckAnnulus (x lam : ι → ℝ) (i : ι) :
    MeasurableSet (neckAnnulus x lam i) := by
  have h1 : Measurable fun z : ℂ => ‖z - x i‖ := by fun_prop
  exact (measurableSet_le measurable_const (h1.const_mul _)).inter
    (measurableSet_le h1 measurable_const)

omit [Fintype ι] in
/-- The area of the annulus where the pieces meet. -/
theorem exists_area_annulus_le (n : ℕ) (C : ℝ) {r δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam : ι → ℝ) (i : ι),
      IsMarkNest X Y x lam n C r → area X (endWeight X δ δ) (neckAnnulus x lam i) ≤
        ENNReal.ofReal ((K * √(lam i) ^ (-δ)) ^ 4) := by
  set k : ℝ := Real.exp 1 * √n + 1 with hk
  set B : ℝ := (1 + (C + r) ^ 2) ^ δ with hB
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  refine ⟨k ^ δ * k * B * (Real.exp 1 ^ 2 * Real.pi + 1), by positivity, fun X Y x lam i h => ?_⟩
  have hs : 0 < √(lam i) := Real.sqrt_pos.2 (h.pos i)
  refine (area_le (K := (k ^ δ * k) ^ 4 * ((√(lam i) ^ (-δ) * B) ^ 4 * (√(lam i) ^ 2)⁻¹))
    (measurableSet_neckAnnulus x lam i) fun z hz hzS hzX => ?_).trans ?_
  · have h1 : ‖z - x i‖ ≤ r := hzS.2.trans (h.sqrt_lt_radius i).le
    obtain ⟨a, haX, ha⟩ := ScaledHalfPlane.exists_norm_sub_le h.nonempty hzX
    have h2 : ‖z - x i‖ ≤ √n * scale X z := by
      refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (by exact_mod_cast h.card_le)) (scale_nonneg _ _)))
      by_cases hax : a = x i
      · rw [hax]
      have h3 := norm_sub_le (z - x i) (z - a)
      rw [sub_sub_sub_cancel_left] at h3
      linarith [h.apart i a haX hax, norm_nonneg (z - x i)]
    rw [density_eq h.nonempty hzX]
    refine weight_mul_density_le hs (scale_pos h.nonempty hzX) hk1 hδ (by positivity)
      (one_add_norm_sq_rpow_le hδ (h.abs_le i) h1) (hzS.1.trans ?_)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    linarith [scale_nonneg X z]
  · have h1 : volume (neckAnnulus x lam i) ≤
        ENNReal.ofReal ((Real.exp 1 * √(lam i)) ^ 2 * Real.pi) := by
      refine (measure_mono (t := Metric.closedBall (x i : ℂ) (Real.exp 1 * √(lam i))) fun z hz =>
        mem_closedBall_iff_norm.2 hz.2).trans_eq ?_
      rw [Complex.volume_closedBall, ENNReal.ofReal_mul (p := (Real.exp 1 * √(lam i)) ^ 2)
        (by positivity), ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi,
        ENNReal.ofReal_coe_nnreal]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Real.exp 1 ^ 2 * Real.pi ≤ (Real.exp 1 ^ 2 * Real.pi + 1) ^ 4 :=
      (lt_add_one _).le.trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by simp))
    calc (k ^ δ * k) ^ 4 * ((√(lam i) ^ (-δ) * B) ^ 4 * (√(lam i) ^ 2)⁻¹) *
          ((Real.exp 1 * √(lam i)) ^ 2 * Real.pi)
        = (k ^ δ * k * B * √(lam i) ^ (-δ)) ^ 4 * (Real.exp 1 ^ 2 * Real.pi) := by
          field_simp
      _ ≤ (k ^ δ * k * B * √(lam i) ^ (-δ)) ^ 4 * (Real.exp 1 ^ 2 * Real.pi + 1) ^ 4 := by gcongr
      _ = _ := by ring

/-- The part of the norm away from the pieces that are put in. -/
theorem exists_eLpNorm_outer_le (n : ℕ) (C : ℝ) {r δ : ℝ} (hδ : 0 ≤ δ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam τ : ι → ℝ) (f g : ℂ → Vec),
      IsMarkNest X Y x lam n C r → (∀ i, 0 ≤ τ i) →
      (∀ z ∈ upperHalf, z ∉ X → z ∉ gluedMarks X Y x lam →
        (∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖) →
        ‖f z‖ ≤ A * (‖g z‖ + ∑ i, (neckAnnulus x lam i).indicator (fun _ => τ i) z)) →
      eLpNorm f 4 ((area (gluedMarks X Y x lam) (endWeight (gluedMarks X Y x lam) δ δ)).restrict
        {z | ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖}) ≤
          ENNReal.ofReal K * (eLpNorm g 4 (area X (endWeight X δ δ)) +
            ∑ i, ENNReal.ofReal (τ i * √(lam i) ^ (-δ))) := by
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_area_annulus_le (ι := ι) n C (r := r) hδ
  set k : ℝ := 2 * √(n + Fintype.card ι * n : ℕ) + 1 with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  refine ⟨A * (k ^ δ * k) * (2 * (K₁ + 1)), by positivity, fun X Y x lam τ f g h hτ hf => ?_⟩
  have hm (i : ι) : Measurable ((neckAnnulus x lam i).indicator fun _ => τ i) :=
    measurable_const.indicator (measurableSet_neckAnnulus x lam i)
  set h' : ℂ → ℝ := fun z => ∑ i, (neckAnnulus x lam i).indicator (fun _ => τ i) z with hh'
  have hmh : Measurable h' := Finset.measurable_fun_sum _ fun i _ => hm i
  have hS : MeasurableSet {z : ℂ | ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖} := by
    rw [ofPred_forall]
    exact .iInter fun i => measurableSet_le measurable_const (by fun_prop)
  have hμ : (area (gluedMarks X Y x lam) (endWeight (gluedMarks X Y x lam) δ δ)).restrict
      {z | ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖} ≤ ENNReal.ofReal ((k ^ δ * k) ^ 4) •
        area X (endWeight X δ δ) := by
    refine area_restrict_le (by positivity) hS fun z hz hzS hzX hzg => ?_
    obtain ⟨-, h2⟩ := h.scale_outer hzX hzg hzS
    rw [density_eq h.nonempty_glued hzg, density_eq h.nonempty hzX]
    exact weight_mul_density_le (scale_pos h.nonempty hzX) (scale_pos h.nonempty_glued hzg) hk1 hδ
      (by positivity) le_rfl (h2.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le
        (scale_nonneg _ _)))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z => ‖g z‖ + h' z) (c := A) ?_ 4).trans ?_
  · filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ae_area,
      ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_of_ae (X.countable_toSet.ae_notMem volume)))] with z h1 h2 h3
    exact (hf z h2.1 h3 h2.2 h1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA, mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_le_ofReal_mul (by positivity) hμ _).trans
    (mul_le_mul' le_rfl ?_))
  refine (eLpNorm_le_two_mul_add (g := g) hmh (.of_forall fun z => ?_)).trans ?_
  · refine (enorm_add_le _ _).trans_eq ?_
    rw [enorm_norm]
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left' ?_) ?_
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hK₁)
  have h2 : h' = ∑ i, (neckAnnulus x lam i).indicator fun _ => τ i := by
    ext z
    rw [Finset.sum_apply]
  rw [h2, Finset.mul_sum]
  refine (eLpNorm_sum_le (fun i _ => (hm i).aestronglyMeasurable) (by norm_num)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [eLpNorm_indicator_const (measurableSet_neckAnnulus x lam i) (by norm_num) (by norm_num),
    Real.enorm_of_nonneg (hτ i), ENNReal.ofReal_mul (hτ i), mul_left_comm]
  refine mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (hK₁' X Y x lam i h) (by positivity)).trans ?_)
  rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))

omit [Fintype ι] in
private theorem eLpNorm_restrict_union_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : α → E) (S T : Set α) : eLpNorm f 4 (μ.restrict (S ∪ T)) ≤
      eLpNorm f 4 (μ.restrict S) + eLpNorm f 4 (μ.restrict T) := by
  refine (eLpNorm_mono_measure f (Measure.restrict_union_le S T)).trans ?_
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤), lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by norm_num)

/-- Norms on finitely many parts of a space. -/
theorem eLpNorm_le_add_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    (f : α → E) {S : Set α} {T : ι → Set α} (h : ∀ z, z ∈ S ∨ ∃ i, z ∈ T i) :
    eLpNorm f 4 μ ≤ eLpNorm f 4 (μ.restrict S) + ∑ i, eLpNorm f 4 (μ.restrict (T i)) := by
  classical
  have key (s : Finset ι) : eLpNorm f 4 (μ.restrict (S ∪ ⋃ i ∈ s, T i)) ≤
      eLpNorm f 4 (μ.restrict S) + ∑ i ∈ s, eLpNorm f 4 (μ.restrict (T i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert, union_left_comm, Finset.sum_insert hi, add_left_comm]
      exact (eLpNorm_restrict_union_le f _ _).trans (add_le_add le_rfl ih)
  refine le_trans ?_ (key Finset.univ)
  rw [show S ∪ ⋃ i ∈ Finset.univ, T i = univ from eq_univ_of_forall fun z => by simpa using h z,
    Measure.restrict_univ]

/-- **The norm of a function on the half plane with the glued marked points.** -/
theorem exists_eLpNorm_glued_le (n : ℕ) (C : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (A : ℝ)
    (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Finset ℂ) (Y : ι → Finset ℂ) (x lam τ : ι → ℝ) (f g : ℂ → Vec)
      (g' : ι → ℂ → Vec), IsMarkNest X Y x lam n C r → (∀ i, 0 ≤ τ i) →
      (∀ z ∈ upperHalf, z ∉ X → z ∉ gluedMarks X Y x lam →
        (∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖) →
        ‖f z‖ ≤ A * (‖g z‖ + ∑ i, (neckAnnulus x lam i).indicator (fun _ => τ i) z)) →
      (∀ i, ∀ z ∈ upperHalf, z ∉ gluedMarks X Y x lam → Real.exp 1 * ‖z - x i‖ < √(lam i) →
        ‖f z‖ ≤ A * ‖g' i ((z - x i) / lam i)‖) →
      eLpNorm f 4 (area (gluedMarks X Y x lam) (endWeight (gluedMarks X Y x lam) δ δ)) ≤
        ENNReal.ofReal K * (eLpNorm g 4 (area X (endWeight X δ δ)) +
          ∑ i, (ENNReal.ofReal (τ i * √(lam i) ^ (-δ)) + ENNReal.ofReal (lam i ^ (-δ)) *
            eLpNorm (g' i) 4 (area (Y i) (endWeight (Y i) δ 0)))) := by
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_eLpNorm_outer_le (ι := ι) n C (r := r) hδ A hA
  obtain ⟨K₂, hK₂, hK₂'⟩ := exists_eLpNorm_inner_le (ι := ι) n C hr hδ A hA
  refine ⟨K₁ + K₂, by positivity, fun X Y x lam τ f g g' h hτ h1 h2 => ?_⟩
  refine (eLpNorm_le_add_sum f (S := {z | ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖})
    (T := fun i => {z | Real.exp 1 * ‖z - x i‖ < √(lam i)}) fun z => ?_).trans ?_
  · by_cases hz : ∀ i, √(lam i) ≤ Real.exp 1 * ‖z - x i‖
    · exact .inl hz
    · push Not at hz
      exact .inr hz
  refine (add_le_add (hK₁' X Y x lam τ f g h hτ h1) (Finset.sum_le_sum fun i _ =>
    hK₂' X Y x lam f (g' i) i h (h2 i))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← add_assoc, ENNReal.ofReal_add hK₁ hK₂, add_mul]
  refine add_le_add (mul_le_mul' le_rfl le_self_add) (mul_le_mul' le_rfl le_add_self)

end KnotContact.Gluing
