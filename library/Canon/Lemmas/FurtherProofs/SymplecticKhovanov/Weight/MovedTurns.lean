/-
The turns of paths whose ends move.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Turns

/-!
# The turns of paths whose ends move

The ends of a path about the origin are moved to two given points, in the half planes about them,
and then the path has a number of turns.  In a family of paths with ends in these half planes it
changes only when a path passes the origin, and then by the sign of the passage.

## Main definitions

* `SymplecticKhovanov.turnsBetween p q γ`: the turns of `γ`, its ends moved to `p` and `q`.

## Main results

* `SymplecticKhovanov.turnsBetween_sub_turnsBetween`: the change of the turns in a family.
* `SymplecticKhovanov.turnsBetween_eq`: paths that are near each other have the same turns.
-/

open Set Complex ContinuousLog Filter
open scoped Real ComplexConjugate Topology

noncomputable section

namespace SymplecticKhovanov

/-- A complex factor does not change the orientation. -/
theorem planeDet_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) : planeDet (c • L) = ‖c‖ ^ 2 * planeDet L := by
  have h1 : linearPart (c • L) = c * linearPart L := by
    simp only [linearPart, _root_.smul_apply, smul_eq_mul]
    ring
  have h2 : antiPart (c • L) = c * antiPart L := by
    simp only [antiPart, _root_.smul_apply, smul_eq_mul]
    ring
  rw [planeDet_eq, planeDet_eq, h1, h2, norm_mul, norm_mul]
  ring

/-- The derivative of a product at a zero of one factor. -/
theorem hasFDerivAt_mul_of_eq_zero {f g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (hz : f z = 0)
    (hf : HasFDerivAt f L z) (hg : ContinuousAt g z) :
    HasFDerivAt (fun w => f w * g w) (g z • L) z := by
  have h1 := (hasFDerivAt_iff_isLittleO.1 hf).mul_isBigO (hg.tendsto.isBigO_one ℂ)
  have h2 := (L.isBigO_sub (𝓝 z) z).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 hg.tendsto))
  refine hasFDerivAt_iff_isLittleO.2 ((h1.add h2).congr (fun w => ?_) fun w => mul_one _)
  simp only [hz, _root_.smul_apply, smul_eq_mul]
  ring

/-- The turns of the path `γ` on the unit interval about the origin, when its ends are moved to `p`
and `q`, each in the half plane about this point. -/
def turnsBetween (p q : ℂ) (γ : ℝ → ℂ) : ℤ :=
  turns fun t => γ t * exp (-((1 - t) * log (γ 0 / p) + t * log (γ 1 / q)))

variable {p q : ℂ} {a b : ℝ}

/-- **Turns in a family of paths whose ends move.**  Let the paths `t ↦ f (s + t i)`, for `s` from
`a` to `b`, have their ends in the half planes about `p` and `q`, and let `f` have finitely many
zeros, none at `a` and `b`, with invertible differentials.  Then the turns of the last path are
those of the first one and the signed number of zeros. -/
theorem turnsBetween_sub_turnsBetween {f : ℂ → ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b ×ℂ Icc 0 1)) (hp : ∀ s ∈ Icc a b, 0 < (f s / p).re)
    (hq : ∀ s ∈ Icc a b, 0 < (f (s + I) / q).re) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z ∈ Ioo a b ×ℂ Ioo 0 1) (hfZ : ∀ z ∈ Icc a b ×ℂ Icc 0 1, f z = 0 → z ∈ Z)
    (L : ℂ → ℂ →L[ℝ] ℂ) (hL : ∀ z ∈ Z, f z = 0 ∧ HasFDerivAt f (L z) z ∧ planeDet (L z) ≠ 0) :
    turnsBetween p q (fun t => f (b + t * I)) - turnsBetween p q (fun t => f (a + t * I)) =
      ∑ z ∈ Z, orientationSign (L z) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using hp a (left_mem_Icc.2 hab)
  have hq0 : q ≠ 0 := by
    rintro rfl
    simpa using hq a (left_mem_Icc.2 hab)
  let E : ℂ → ℂ := fun z => exp (-((1 - z.im) * log (f z.re / p) + z.im * log (f (z.re + I) / q)))
  have hE : ContinuousOn E (Icc a b ×ℂ Icc 0 1) := by
    have h0 : ContinuousOn (fun z : ℂ => f z.re) (Icc a b ×ℂ Icc 0 1) :=
      hf.comp (by fun_prop) fun z hz => by simpa [mem_reProdIm] using hz.1
    have h1 : ContinuousOn (fun z : ℂ => f (z.re + I)) (Icc a b ×ℂ Icc 0 1) :=
      hf.comp (by fun_prop) fun z hz => by simpa [mem_reProdIm] using hz.1
    exact ((((by fun_prop : Continuous fun z : ℂ => 1 - (z.im : ℂ)).continuousOn.mul
      ((h0.div_const p).clog fun z hz => .inl (hp _ hz.1))).add
        ((by fun_prop : Continuous fun z : ℂ => (z.im : ℂ)).continuousOn.mul
          ((h1.div_const q).clog fun z hz => .inl (hq _ hz.1)))).neg).cexp
  have hturns : ∀ c : ℝ, turnsBetween p q (fun t => f (c + t * I)) =
      turns fun t => f (c + t * I) * E (c + t * I) := fun c => by
    simp [turnsBetween, E]
  have hne : ∀ {z w : ℂ}, 0 < (z / w).re → z / w ≠ 0 := fun h h0 => by simp [h0] at h
  have h := turns_sub_turns (f := fun z => f z * E z) (p := p) (q := q) hab (hf.mul hE)
    (fun s hs => ?_) (fun s hs => ?_) Z hZ (fun z hz h0 => hfZ z hz ?_) (fun z => E z • L z)
    fun z hz => ⟨?_, ?_, ?_⟩
  · rw [hturns, hturns, h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [orientationSign, orientationSign, planeDet_smul, sign_mul, sign_pos, one_mul]
    exact pow_pos (norm_pos_iff.2 (exp_ne_zero _)) 2
  · have h1 : E s = (f s / p)⁻¹ := by
      simp [E, exp_neg, exp_log (hne (hp s hs))]
    have h2 : f s ≠ 0 := fun h0 => hne (hp s hs) (by simp [h0])
    simp only [h1]
    field_simp
  · have h1 : E (s + I) = (f (s + I) / q)⁻¹ := by
      simp [E, exp_neg, exp_log (hne (hq s hs))]
    have h2 : f (s + I) ≠ 0 := fun h0 => hne (hq s hs) (by simp [h0])
    simp only [h1]
    field_simp
  · exact (mul_eq_zero.1 h0).resolve_right (exp_ne_zero _)
  · simp [(hL z hz).1]
  · exact hasFDerivAt_mul_of_eq_zero (hL z hz).1 (hL z hz).2.1 (hE.continuousAt
      (mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hZ z hz))
        fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩))
  · rw [planeDet_smul]
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (exp_ne_zero _))) (hL z hz).2.2

/-- **Paths near each other have the same turns.** -/
theorem turnsBetween_eq {γ δ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hδ : ContinuousOn δ (Icc 0 1)) (hγδ : ∀ t ∈ Icc 0 1, ‖δ t - γ t‖ < ‖γ t‖)
    (hp : 0 < (γ 0 / p).re) (hp' : 0 < (δ 0 / p).re) (hq : 0 < (γ 1 / q).re)
    (hq' : 0 < (δ 1 / q).re) : turnsBetween p q δ = turnsBetween p q γ := by
  have hre : ∀ {w z z' : ℂ} {s : ℝ}, s ∈ Icc 0 1 → 0 < (z / w).re → 0 < (z' / w).re →
      0 < ((z + s * (z' - z)) / w).re := fun {w z z' s} hs h h' => by
    have h1 : ((z + s * (z' - z)) / w).re = (1 - s) * (z / w).re + s * (z' / w).re := by
      rw [show (z + s * (z' - z)) / w = ((1 - s : ℝ) : ℂ) * (z / w) + (s : ℂ) * (z' / w) by
        push_cast; ring, add_re, re_ofReal_mul, re_ofReal_mul]
    rw [h1]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using h
    · have := mul_nonneg (sub_nonneg.2 hs.2) h.le
      have := mul_pos hs0 h'
      linarith
  have h := turnsBetween_sub_turnsBetween (p := p) (q := q) (a := 0) (b := 1)
    (f := fun z => γ z.im + z.re * (δ z.im - γ z.im)) zero_le_one ?_ (fun s hs => ?_)
    (fun s hs => ?_) ∅ (by simp) (fun z hz h0 => ?_) (fun _ => 0) (by simp)
  · simpa [sub_eq_zero] using h
  · have him : MapsTo Complex.im (Icc (0 : ℝ) 1 ×ℂ Icc 0 1) (Icc 0 1) := fun z hz => hz.2
    exact (hγ.comp continuous_im.continuousOn him).add ((by fun_prop :
      Continuous fun z : ℂ => (z.re : ℂ)).continuousOn.mul ((hδ.comp continuous_im.continuousOn
        him).sub (hγ.comp continuous_im.continuousOn him)))
  · simpa using hre hs hp hp'
  · simpa using hre hs hq hq'
  · have h1 := hγδ z.im hz.2
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, norm_real, Real.norm_eq_abs] at h2
    have h3 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
    nlinarith [norm_nonneg (δ z.im - γ z.im)]

end SymplecticKhovanov
