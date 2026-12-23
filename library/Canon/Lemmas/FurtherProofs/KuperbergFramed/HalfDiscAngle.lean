/-
The angle of a field of plane vectors on a half disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RayTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleSigns

/-!
# The angle of a field of plane vectors on a half disc

A path of fields of plane vectors on a punctured disc, which point to the right on the positive half
of the real axis and to the left on the negative one. If the last field turns by half a turn along
one half circle, then so does the first one along all half circles.

## Main results

* `FurtherProofs.KuperbergFramed.exists_halfDisc_angle`: the angle of the first field.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- A continuous angle of vectors of the right half plane stays near zero. -/
theorem abs_lt_of_isPreconnected {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsPreconnected Q) {f : X → ℂ} {a : X → ℝ} (ha : ContinuousOn a Q)
    (haf : ∀ x ∈ Q, IsAngle (f x).re (f x).im (a x)) (hpos : ∀ x ∈ Q, 0 < (f x).re) {x₀ x : X}
    (hx₀ : x₀ ∈ Q) (h0 : |a x₀| < 1 / 4) (hx : x ∈ Q) : |a x| < 1 / 4 := by
  by_contra! h1
  obtain ⟨y, hy, hya : |a y| = 1 / 4⟩ := hQ.intermediate_value hx₀ hx ha.abs ⟨h0.le, h1⟩
  exact (abs_lt_of_isAngle (haf y hy) (hpos y hy) (by rw [hya]; norm_num)).ne hya

/-- The points of a half plane lie on half circles. -/
theorem halfArc_arccos {z : ℂ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hz : 0 ≤ ε * z.im) :
    halfArc ‖z‖ ε (Real.arccos (z.re / ‖z‖) / π) = z := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [halfArc]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : |z.re / ‖z‖| ≤ 1 := by
    rw [abs_div, abs_norm]
    exact div_le_one_of_le₀ (Complex.abs_re_le_norm z) hn.le
  have h2 : ε * π * (Real.arccos (z.re / ‖z‖) / π) = ε * Real.arccos (z.re / ‖z‖) := by
    field_simp
  have h3 : ‖z‖ * √(1 - (z.re / ‖z‖) ^ 2) = |z.im| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn.le]
    congr 1
    have h4 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h4
    field_simp
    linarith
  have h4 : Real.cos (ε * Real.arccos (z.re / ‖z‖)) = z.re / ‖z‖ ∧
      ‖z‖ * Real.sin (ε * Real.arccos (z.re / ‖z‖)) = z.im := by
    rcases hε with rfl | rfl
    · rw [one_mul, Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2, Real.sin_arccos, h3,
        abs_of_nonneg (by simpa using hz)]
      exact ⟨rfl, rfl⟩
    · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2,
        Real.sin_arccos, mul_neg, h3, abs_of_nonpos (by simpa using hz), neg_neg]
      exact ⟨rfl, rfl⟩
  rw [halfArc, h2]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h4.1, mul_div_cancel₀ _ hn.ne']
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h4.2]

/-- **The angle on a half disc** of the first field of a path of fields. -/
theorem exists_halfDisc_angle {T : unitInterval × ℂ → ℂ} {r ρ ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hT : ∀ t z, z ≠ 0 → ‖z‖ < r → ContinuousAt T (t, z) ∧ T (t, z) ≠ 0)
    (hx : ∀ t, ∀ x ∈ Ioo 0 r, 0 < (T (t, (x : ℝ))).re ∧ (T (t, (-x : ℝ))).re < 0)
    (hρ : ρ ∈ Ioo 0 r) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hbT : ∀ θ ∈ Icc (0 : ℝ) 1,
      IsAngle (T (1, halfArc ρ ε θ)).re (T (1, halfArc ρ ε θ)).im (b θ))
    (hb0 : |b 0| < 1 / 4) (hb1 : |b 1 - ε / 2| < 1 / 4) :
    ∃ a : ℂ → ℝ, ContinuousOn a {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ ε * z.im} ∧
      (∀ z, z ≠ 0 → ‖z‖ < r → 0 ≤ ε * z.im → IsAngle (T (0, z)).re (T (0, z)).im (a z)) ∧
      ∀ x : ℝ, x ∈ Ioo 0 r → |a x| < 1 / 4 ∧ |a (-x) - ε / 2| < 1 / 4 := by
  let D : Set (ℝ × ℝ × ℝ) := Ioo 0 r ×ˢ univ
  let f : ℝ × ℝ × ℝ → ℂ := fun q => T (projIcc 0 1 zero_le_one q.2.2, halfArc q.1 ε q.2.1)
  have hne : ∀ {x θ : ℝ}, x ∈ Ioo 0 r → halfArc x ε θ ≠ 0 ∧ ‖halfArc x ε θ‖ < r := fun {x θ} h => by
    rw [← norm_ne_zero_iff, norm_halfArc, abs_of_pos h.1]
    exact ⟨h.1.ne', h.2⟩
  have hf : ContinuousOn f D := fun q hq => ((hT _ _ (hne hq.1).1 (hne hq.1).2).1.comp
    (f := fun q : ℝ × ℝ × ℝ => (projIcc 0 1 zero_le_one q.2.2, halfArc q.1 ε q.2.1))
    ((continuous_projIcc.comp (continuous_snd.comp continuous_snd)).prodMk
      ((continuous_halfArc ε).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)))).continuousAt).continuousWithinAt
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  obtain ⟨A, hA, hAf, hA0⟩ := exists_continuousOn_isAngle (D := D)
    ((convex_Ioo 0 r).prod convex_univ) (isOpen_Ioo.prod isOpen_univ) hf
    (fun q hq => (hT _ _ (hne hq.1).1 (hne hq.1).2).2) (x₀ := (ρ, 0, 1)) ⟨hρ, mem_univ _⟩
    (a₀ := b 0) (by simpa only [f, hp1] using hbT 0 (by simp))
  have hA1 : A (ρ, 1, 1) = b 1 := by
    obtain ⟨m, hm⟩ := exists_int_forall_eq_add (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      (f := fun θ => (T (1, halfArc ρ ε θ)).re) (g := fun θ => (T (1, halfArc ρ ε θ)).im)
      (a := fun θ => A (ρ, θ, 1)) (b := b)
      (hA.comp (by fun_prop) fun θ _ => ⟨hρ, mem_univ _⟩) hb
      (fun θ _ => by simpa only [f, hp1] using hAf (ρ, θ, 1) ⟨hρ, mem_univ _⟩) hbT
    have h1 := hm 0 (by simp)
    have h2 := hm 1 (by simp)
    rw [hA0] at h1
    linarith
  have hQ : ∀ θ : ℝ, IsPreconnected (Ioo 0 r ×ˢ ({θ} ×ˢ univ) : Set (ℝ × ℝ × ℝ)) := fun θ =>
    isPreconnected_Ioo.prod (isPreconnected_singleton.prod isPreconnected_univ)
  have hQD : ∀ θ : ℝ, (Ioo 0 r ×ˢ ({θ} ×ˢ univ) : Set (ℝ × ℝ × ℝ)) ⊆ D := fun θ =>
    prod_mono_right (subset_univ _)
  have h0 : ∀ x ∈ Ioo 0 r, |A (x, 0, 0)| < 1 / 4 := fun x h =>
    abs_lt_of_isPreconnected (hQ 0) (f := f) (hA.mono (hQD 0)) (fun q hq => hAf q (hQD 0 hq))
      (fun q hq => by
        simp only [f, show q.2.1 = 0 from hq.2.1, halfArc_zero]
        exact (hx _ _ hq.1).1) (x₀ := (ρ, 0, 1)) ⟨hρ, rfl, mem_univ _⟩ (by rwa [hA0])
      ⟨h, rfl, mem_univ _⟩
  have h1 : ∀ x ∈ Ioo 0 r, |A (x, 1, 0) - ε / 2| < 1 / 4 := fun x h =>
    abs_lt_of_isPreconnected (hQ 1) (f := fun q => -f q) (a := fun q => A q - ε / 2)
      ((hA.mono (hQD 1)).sub continuousOn_const)
      (fun q hq => isAngle_neg (hAf q (hQD 1 hq)) hε)
      (fun q hq => by
        simp only [f, show q.2.1 = 1 from hq.2.1, halfArc_one hε, Complex.neg_re, neg_pos]
        exact (hx _ _ hq.1).2) (x₀ := (ρ, 1, 1)) ⟨hρ, rfl, mem_univ _⟩ (by rwa [hA1])
      ⟨h, rfl, mem_univ _⟩
  refine ⟨fun z => A (‖z‖, Real.arccos (z.re / ‖z‖) / π, 0), ?_, fun z hz hzr hzε => ?_,
    fun x h => ⟨?_, ?_⟩⟩
  · refine hA.comp (fun z hz => ?_) fun z hz => ⟨⟨norm_pos_iff.2 hz.1, hz.2.1⟩, mem_univ _⟩
    exact (continuous_norm.continuousAt.prodMk (((Real.continuous_arccos.continuousAt.comp
      (f := fun z : ℂ => z.re / ‖z‖) (Complex.continuous_re.continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.2 hz.1))).div_const π).prodMk
          continuousAt_const)).continuousWithinAt
  · have h2 := hAf (‖z‖, Real.arccos (z.re / ‖z‖) / π, 0) ⟨⟨norm_pos_iff.2 hz, hzr⟩, mem_univ _⟩
    simpa only [f, hp0, halfArc_arccos hε hzε] using h2
  · simpa [abs_of_pos h.1, h.1.ne'] using h0 x h
  · have h2 : (-x) / x = -1 := by rw [neg_div, div_self h.1.ne']
    simpa [abs_of_pos h.1, h2, Real.pi_ne_zero] using h1 x h

end FurtherProofs.KuperbergFramed
