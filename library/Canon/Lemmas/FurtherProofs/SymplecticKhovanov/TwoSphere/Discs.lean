/-
Holomorphic discs between the spheres over the two half circles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.HalfCircles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Spheres

/-!
# Discs between the two spheres

The spheres over the two halves of the unit circle meet in the two diagonal matrices.  A holomorphic
disc between them is constant, or it leads from one diagonal matrix to the other one and its
diagonal entry is a translation of the strip.  For every slope at the centre there is exactly one
such disc.

## Main definitions

* `SeidelSmith.IsLensDisc`: holomorphic discs between the two spheres.

## Main results

* `SeidelSmith.IsLensDisc.eq_or_exists`: the two kinds of discs.
* `SeidelSmith.IsLensDisc.eqOn`: the disc with a given slope at the centre is unique.
* `SeidelSmith.exists_isLensDisc`: it exists.
-/

open Complex EmbeddedKahler FurtherTheory.SymplecticKhovanov HeegaardFloer HeegaardFloer.ModelDisk
open Metric Set SymplecticKhovanov
open scoped ComplexConjugate

noncomputable section

namespace SeidelSmith

/-- The function `f` is a holomorphic disc in the fibre.  It maps the right half of the circle to
the sphere over the lower half circle and the left half to that over the upper half circle. -/
structure IsLensDisc (f : ℂ → Slice 1) : Prop where
  diffContOnCl : DiffContOnCl ℂ f (ball 0 1)
  mem_fibre : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ)
  mem_right : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ lens (-1) '' hermitianSphere
  mem_left : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ lens 1 '' hermitianSphere

namespace IsLensDisc

variable {f g : ℂ → Slice 1} (h : IsLensDisc f)
include h

/-- The entries are continuous and holomorphic. -/
theorem continuousOn_entry (i j : Fin 2) :
    ContinuousOn (fun z => entry i j (f z)) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z => entry i j (f z)) (ball 0 1) := by
  have h1 := h.diffContOnCl.2
  rw [closure_ball _ one_ne_zero] at h1
  exact ⟨(entry i j).continuous.comp_continuousOn h1,
    (entry i j).differentiable.comp_differentiableOn h.diffContOnCl.1⟩

/-- The diagonal entry maps half circles to half circles. -/
theorem mapsHalfCircles : MapsHalfCircles fun z => entry 0 0 (f z) := by
  have h1 : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  refine ⟨(h.continuousOn_entry 0 0).1, (h.continuousOn_entry 0 0).2, fun z hz => ?_,
    fun z hz h0 => ?_, fun z hz h0 => ?_⟩
  · rcases le_total 0 z.re with h0 | h0
    · exact ((mem_image_lens_iff h1).1 (h.mem_right z hz h0)).2.1
    · exact ((mem_image_lens_iff (one_pow 2)).1 (h.mem_left z hz h0)).2.1
  · linarith [((mem_image_lens_iff h1).1 (h.mem_right z hz h0)).2.2.1]
  · linarith [((mem_image_lens_iff (one_pow 2)).1 (h.mem_left z hz h0)).2.2.1]

/-- On the circle the entries off the diagonal have equal moduli. -/
theorem norm_entry_eq {z : ℂ} (hz : ‖z‖ = 1) : ‖entry 0 1 (f z)‖ = ‖entry 1 0 (f z)‖ := by
  rcases le_total 0 z.re with h0 | h0
  · exact ((mem_image_lens_iff (by norm_num)).1 (h.mem_right z hz h0)).2.2.2
  · exact ((mem_image_lens_iff (one_pow 2)).1 (h.mem_left z hz h0)).2.2.2

/-- The entries off the diagonal have equal moduli. -/
theorem norm_entry_sq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖entry 0 1 (f z)‖ ^ 2 = ‖1 - entry 0 0 (f z) ^ 2‖ ∧
      ‖entry 1 0 (f z)‖ ^ 2 = ‖1 - entry 0 0 (f z) ^ 2‖ := by
  have h1 := h.continuousOn_entry 0 0
  have h2 := h.continuousOn_entry 0 1
  have h3 := h.continuousOn_entry 1 0
  have h4 := fun z hz => mem_fibre_one_iff.1 (h.mem_fibre z hz)
  exact ⟨norm_sq_eq h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 (fun z hz => h.mapsHalfCircles.norm_le hz)
    (fun z hz => h4 z hz) (fun z hz => h.norm_entry_eq hz) hz,
    norm_sq_eq h1.1 h1.2 h3.1 h3.2 h2.1 h2.2 (fun z hz => h.mapsHalfCircles.norm_le hz)
    (fun z hz => (mul_comm _ _).trans (h4 z hz)) (fun z hz => (h.norm_entry_eq hz).symm) hz⟩

/-- **The two kinds of discs.** -/
theorem eq_or_exists : (∀ z ∈ closedBall (0 : ℂ) 1, f z = f I) ∨
    entry 0 0 (f (-I)) = -1 ∧ entry 0 0 (f I) = 1 ∧ ∃ t : ℝ, |t| < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun t z := by
  have h0 := h.mapsHalfCircles
  have hI : I ∈ closedBall (0 : ℂ) 1 := by simp
  have hc : entry 0 0 (f (-I)) = entry 0 0 (f I) → ∀ z ∈ closedBall (0 : ℂ) 1, f z = f I := by
    intro he z hz
    have h1 := h0.apply_I_eq (z := I) (by simp) (by simp)
    have h2 : ∀ w ∈ closedBall (0 : ℂ) 1, entry 0 1 (f w) = 0 ∧ entry 1 0 (f w) = 0 := by
      intro w hw
      have h3 : 1 - entry 0 0 (f w) ^ 2 = 0 := by
        have h4 : entry 0 0 (f w) = entry 0 0 (f I) := h0.eq_of_eq he hw
        rw [h4]
        rcases h1 with h1 | h1 <;> simp [h1]
      have h4 := h.norm_entry_sq hw
      simpa [h3] using h4
    exact slice_one_ext ((h2 z hz).1.trans (h2 I hI).1.symm) ((h2 z hz).2.trans (h2 I hI).2.symm)
      (h0.eq_of_eq he hz)
  rcases h0.apply_I_eq (z := -I) (by simp) (by simp) with h1 | h1 <;>
    rcases h0.apply_I_eq (z := I) (by simp) (by simp) with h2 | h2
  · exact .inl (hc (h1.trans h2.symm))
  · exact (h0.not_reversed h1 h2).elim
  · exact .inr ⟨h1, h2, h0.exists_eq_diskTranslationFun h1 h2⟩
  · exact .inl (hc (h1.trans h2.symm))

variable {s t : ℝ}

/-- Inside the disc the entries off the diagonal are not zero. -/
theorem entry_ne_zero (ht : |t| < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun t z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : entry 0 1 (f z) ≠ 0 ∧ entry 1 0 (f z) ≠ 0 := by
  have hz' := ball_subset_closedBall hz
  have h1 := norm_diskTranslationFun_lt ht (mem_ball_zero_iff.1 hz)
  have h2 : 1 - entry 0 0 (f z) ^ 2 ≠ 0 := fun h0 => by
    have h3 : entry 0 0 (f z) ^ 2 = 1 := (sub_eq_zero.1 h0).symm
    rw [hf z hz'] at h3
    have h4 := congrArg norm h3
    rw [norm_pow, norm_mul, norm_neg, norm_I, one_mul, norm_one] at h4
    exact (pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero).ne h4
  rw [← mem_fibre_one_iff.1 (h.mem_fibre z hz')] at h2
  exact mul_ne_zero_iff.1 h2

/-- Inside the disc the slope is finite. -/
theorem one_add_entry_ne_zero (ht : |t| < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun t z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 1 + entry 0 0 (f z) ≠ 0 := fun h0 => by
  obtain ⟨h1, h2⟩ := h.entry_ne_zero ht hf hz
  refine mul_ne_zero h1 h2 ?_
  rw [mem_fibre_one_iff.1 (h.mem_fibre z (ball_subset_closedBall hz))]
  linear_combination (1 - entry 0 0 (f z)) * h0

/-- **The disc with a given slope at the centre** is unique. -/
theorem eqOn (hs : |s| < 1) (ht : |t| < 1) (hg : IsLensDisc g)
    (hf' : ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun s z)
    (hg' : ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (g z) = -I * diskTranslationFun t z)
    (h0 : entry 1 0 (f 0) * (1 + entry 0 0 (g 0)) = entry 1 0 (g 0) * (1 + entry 0 0 (f 0))) :
    EqOn f g (closedBall 0 1) := by
  have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hc : ∀ r : ℝ, -I * diskTranslationFun r 0 = -r := fun r => by
    simp [diskTranslationFun, ← mul_assoc]
  have hn : ∀ r : ℝ, |r| < 1 → ‖(1 - (-(r : ℂ)) ^ 2)‖ = 1 - r ^ 2 ∧ 0 < 1 - r := fun r hr => by
    have h1 := abs_lt.1 hr
    rw [show (1 - (-(r : ℂ)) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    exact ⟨rfl, by linarith⟩
  have h1 := (h.norm_entry_sq h0b).2
  have h2 := (hg.norm_entry_sq h0b).2
  rw [hf' 0 h0b, hc, (hn s hs).1] at h1
  rw [hg' 0 h0b, hc, (hn t ht).1] at h2
  rw [hf' 0 h0b, hg' 0 h0b, hc, hc] at h0
  have h3 : ∀ r : ℝ, ‖(1 + -(r : ℂ))‖ ^ 2 = (1 - r) ^ 2 := fun r => by
    rw [show (1 + -(r : ℂ)) = ((1 - r : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs,
      sq_abs]
  obtain rfl : s = t := by
    have h4 := congrArg (fun z => ‖z‖ ^ 2) h0
    simp only [norm_mul, mul_pow, h1, h2, h3] at h4
    have h5 : (1 - s) * (1 - t) * (2 * (s - t)) = 0 := by linear_combination h4
    have h6 := (mul_eq_zero.1 h5).resolve_left (mul_pos (hn s hs).2 (hn t ht).2).ne'
    linarith
  have hb : entry 1 0 (f 0) = entry 1 0 (g 0) := mul_right_cancel₀ (fun h5 => by
    have h6 := h3 s
    rw [h5, norm_zero] at h6
    nlinarith [(hn s hs).2]) h0
  have ha : entry 0 1 (f 0) = entry 0 1 (g 0) := by
    have h5 := mem_fibre_one_iff.1 (h.mem_fibre 0 h0b)
    have h6 := mem_fibre_one_iff.1 (hg.mem_fibre 0 h0b)
    rw [hf' 0 h0b, ← hg' 0 h0b, ← h6, hb] at h5
    exact mul_right_cancel₀ (hg.entry_ne_zero hs hg' (mem_ball_self one_pos)).2 h5
  have key : ∀ z ∈ closedBall (0 : ℂ) 1, ‖entry 0 1 (f z)‖ = ‖entry 0 1 (g z)‖ ∧
      ‖entry 1 0 (f z)‖ = ‖entry 1 0 (g z)‖ := fun z hz => by
    have h5 := h.norm_entry_sq hz
    have h6 := hg.norm_entry_sq hz
    rw [hf' z hz, ← hg' z hz] at h5
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h5.1.trans h6.1.symm),
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h5.2.trans h6.2.symm)⟩
  have h5 := h.continuousOn_entry
  have h6 := hg.continuousOn_entry
  have h7 := eqOn_of_norm_eq (h5 0 1).1 (h5 0 1).2 (h6 0 1).1 (h6 0 1).2
    (fun z hz => (key z (ball_subset_closedBall hz)).1)
    (fun z hz => (hg.entry_ne_zero hs hg' hz).1) ha
  have h8 := eqOn_of_norm_eq (h5 1 0).1 (h5 1 0).2 (h6 1 0).1 (h6 1 0).2
    (fun z hz => (key z (ball_subset_closedBall hz)).2)
    (fun z hz => (hg.entry_ne_zero hs hg' hz).2) hb
  exact fun z hz => slice_one_ext (h7 hz) (h8 hz) ((hf' z hz).trans (hg' z hz).symm)

end IsLensDisc

/-- **The disc with a given slope at the centre** exists. -/
theorem exists_isLensDisc {s : ℂ} (hs : s ≠ 0) : ∃ (f : ℂ → Slice 1) (t : ℝ), IsLensDisc f ∧
    |t| < 1 ∧ (∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun t z) ∧
      entry 1 0 (f 0) = s * (1 + entry 0 0 (f 0)) := by
  have hn : 0 < ‖s‖ := norm_pos_iff.2 hs
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (‖s‖ ^ 2 - 1) / (‖s‖ ^ 2 + 1) := ⟨_, rfl⟩
  have ht1 : |t| < 1 := by
    rw [ht, abs_div, abs_of_pos (by positivity : 0 < ‖s‖ ^ 2 + 1), div_lt_one (by positivity),
      abs_lt]
    constructor <;> nlinarith
  have h1 : ‖s‖ ^ 2 * (1 - t) = 1 + t := by
    rw [ht]
    field_simp
    ring
  let r (z : ℂ) : ℂ := (1 + diskTranslationFun t z ^ 2) ^ (2⁻¹ : ℂ)
  have hr : ∀ z, r z ^ 2 = 1 + diskTranslationFun t z ^ 2 := fun z => by
    have := cpow_nat_inv_pow (1 + diskTranslationFun t z ^ 2) two_ne_zero
    exact_mod_cast this
  have hre : ∀ z : ℂ, 1 - ‖diskTranslationFun t z‖ ^ 2 ≤ (1 + diskTranslationFun t z ^ 2).re :=
    fun z => by
      have h2 := (re_le_norm (-diskTranslationFun t z ^ 2)).trans (norm_neg _).le
      rw [norm_pow, neg_re] at h2
      rw [add_re, one_re]
      linarith
  have hrc : ContinuousOn r (closedBall 0 1) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (f := fun z => 1 + diskTranslationFun t z ^ 2)
      (continuousAt_cpow_const_of_re_pos (.inl ((sub_nonneg.2 (pow_le_one₀ (norm_nonneg _)
        (norm_diskTranslationFun_le ht1 (mem_closedBall_zero_iff.1 hz)))).trans (hre z))) (by simp))
      (continuousOn_const.add ((continuousOn_diskTranslationFun ht1).pow 2) z hz)
  have hrd : DifferentiableOn ℂ r (ball 0 1) := fun z hz =>
    ((differentiableOn_const _).add ((differentiableOn_diskTranslationFun ht1).pow 2) z hz).cpow
      (differentiableWithinAt_const _) (.inl ((sub_pos.2 (pow_lt_one₀ (norm_nonneg _)
        (norm_diskTranslationFun_lt ht1 (mem_ball_zero_iff.1 hz)) two_ne_zero)).trans_le (hre z)))
  have hT0 : diskTranslationFun t 0 = -I * t := by simp [diskTranslationFun]
  have hr0 : r 0 ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by
    rw [hr, hT0]
    push_cast
    linear_combination (t ^ 2 : ℂ) * I_sq
  have ht2 : 0 < 1 - t ∧ 0 < 1 + t := by
    have := abs_lt.1 ht1
    constructor <;> linarith
  have hr0' : r 0 ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hr0
    have h2 : (0 : ℝ) = 1 - t ^ 2 := by exact_mod_cast hr0
    nlinarith
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = s * (1 - t) / r 0 := ⟨_, rfl⟩
  have hω1 : ‖ω‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    have h2 : ‖r 0‖ ^ 2 = 1 - t ^ 2 := by
      rw [← norm_pow, hr0, norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    have h3 : ‖(1 - t : ℂ)‖ = 1 - t := by
      rw [show (1 - t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
        abs_of_pos ht2.1]
    rw [hω, norm_div, norm_mul, div_pow, h2, h3, one_pow, div_eq_one_iff_eq (by nlinarith)]
    linear_combination (1 - t) * h1
  have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hω1
  have hab : ∀ z, ω⁻¹ * r z * (ω * r z) = 1 - (-I * diskTranslationFun t z) ^ 2 := fun z => by
    linear_combination (r z ^ 2) * inv_mul_cancel₀ hω0 + hr z + diskTranslationFun t z ^ 2 * I_sq
  have hmem : ∀ (σ : ℝ) (z : ℂ), σ ^ 2 = 1 → ‖z‖ = 1 → 0 ≤ -σ * z.re →
      ofEntries (ω⁻¹ * r z, ω * r z, -I * diskTranslationFun t z) ∈ lens σ '' hermitianSphere := by
    intro σ z hσ hz h0
    refine (mem_image_lens_iff hσ).2 ⟨hab z, by simp [norm_diskTranslationFun_eq ht1 hz], ?_,
      by simp [hω1]⟩
    have h2 : (-I * diskTranslationFun t z).im = -(diskTranslationFun t z).re := by simp
    have h3 : 0 ≤ (1 - t ^ 2) / normSq (1 + I * t * z) :=
      div_nonneg (by nlinarith) (normSq_nonneg _)
    rw [entry_zero_zero_ofEntries, h2, re_diskTranslationFun]
    nlinarith
  refine ⟨fun z => ofEntries (ω⁻¹ * r z, ω * r z, -I * diskTranslationFun t z), t,
    ⟨ofEntries.differentiable.comp_diffContOnCl ⟨?_, ?_⟩, fun z _ => mem_fibre_one_iff.2 (hab z),
      fun z hz h0 => hmem _ z (by norm_num) hz (by simpa using h0),
      fun z hz h0 => hmem _ z (one_pow 2) hz (by simpa using h0)⟩, ht1, fun z hz => rfl, ?_⟩
  · exact (hrd.const_mul _).prodMk ((hrd.const_mul _).prodMk
      ((differentiableOn_diskTranslationFun ht1).const_mul _))
  · rw [closure_ball _ one_ne_zero]
    exact (continuousOn_const.mul hrc).prodMk ((continuousOn_const.mul hrc).prodMk
      (continuousOn_const.mul (continuousOn_diskTranslationFun ht1)))
  · simp only [entry_one_zero_ofEntries, entry_zero_zero_ofEntries]
    rw [hω, div_mul_cancel₀ _ hr0', hT0]
    linear_combination (-(s * t)) * I_sq

end SeidelSmith
