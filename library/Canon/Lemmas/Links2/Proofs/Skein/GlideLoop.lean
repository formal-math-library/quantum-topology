import Canon.Lemmas.Links2.Proofs.Skein.GlideTube

/-!
# Straightening a framed curve in a tube along a Möbius band

In a tube along a Möbius band let a plane curve `γ` go once around the band and be lifted to the
height `l sin (πt)`. If the second half of its way is below everything that came before, the lifted
curve moves to the core of the band. The field of the plane that is nowhere tangent to `γ` comes
along and ends as the field across the core, up to a sign.

Away from the time `1/2` the lifted curve is not horizontal, so any horizontal field without zeros
will do; at the time `1/2` the curve goes down, and a field along the first axis is not tangent to
it. The field is turned through the chords of `γ`, which join its velocity to the chord that goes
once around the band.

## Main results

* `Published2.Links.BandLink.exists_isBandPath_core`: the way to the core.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.BandLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A quarter turn of a vector, with one coordinate multiplied by `c`. -/
def tilt (c : ℝ) (h : ℝ × ℝ) : ℝ × ℝ :=
  (-h.2, c * h.1)

/-- A quarter turn of a vector that is not zero is not zero. -/
theorem tilt_ne_zero {c : ℝ} (hc : c ≠ 0) {h : ℝ × ℝ} (hh : h ≠ 0) : tilt c h ≠ 0 := by
  intro h0
  simp only [tilt, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, hc, false_or] at h0
  exact hh (Prod.ext h0.2 h0.1)

/-- The area spanned by a vector and the quarter turn of another. -/
theorem area_tilt (c : ℝ) (x h : ℝ × ℝ) : area x (tilt c h) = c * (x.1 * h.1) + x.2 * h.2 := by
  simp only [area, tilt]
  ring

/-- The area is linear in the second vector. -/
theorem area_smul (a : ℝ) (x y : ℝ × ℝ) : area x (a • y) = a * area x y := by
  simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The area is additive in the second vector. -/
theorem area_add (x y z : ℝ × ℝ) : area x (y + z) = area x y + area x z := by
  simp only [area, Prod.fst_add, Prod.snd_add]
  ring

/-- Of the times in `[0, 1)` only `1/2` is one at which `cos (πt)` vanishes. -/
theorem cos_ne_zero_of_ne {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : t ≠ 1 / 2) :
    Real.cos (Real.pi * t) ≠ 0 := by
  have hpi := Real.pi_pos
  intro h0
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 h0
  have ht2 : t = (2 * m + 1) / 2 := by
    have : Real.pi * t = Real.pi * ((2 * m + 1) / 2) := by
      rw [hm]
      ring
    exact mul_left_cancel₀ hpi.ne' this
  have h1 : (-1 : ℝ) < m := by linarith [ht.1]
  have h2 : (m : ℝ) < 1 := by linarith [ht.2]
  have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
  have h4 : m < 1 := by exact_mod_cast h2
  obtain rfl : m = 0 := by lia
  exact h (by rw [ht2]; norm_num)

/-- The derivative of the height `l sin (πt)`. -/
theorem deriv_height (l t : ℝ) :
    deriv (fun t : ℝ => l * Real.sin (Real.pi * t)) t = l * (Real.cos (Real.pi * t) * Real.pi) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  exact (h1.sin.const_mul l).deriv

section Tube

variable {V : Set M} {l : ℝ} {N : ℝ × ℝ × ℝ → M} (hN : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ N)
  (hglide : ∀ s u v, N (s + 2 * Real.pi, -u, -v) = N (s, u, v))
  (himm : ∀ s u v, |u| ≤ l → |v| ≤ l → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v)) ∧
    I.IsInteriorPoint (N (s, u, v)) ∧ N (s, u, v) ∈ V)
  (hinj : ∀ s u v s' u' v', |u| ≤ l → |v| ≤ l → |u'| ≤ l → |v'| ≤ l →
    N (s, u, v) = N (s', u', v') →
    ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u ∧ v' = (-1) ^ k * v)

include hN hglide himm hinj

/-- **Moving lifted curves.** A smooth family of plane curves around the band, lifted to the height
`l sin (πt)`, with a smooth family of fields that do not vanish away from the time `1/2` and are
not tangent to the plane curve at that time. -/
theorem isBandPath_lift (hl : 0 < l) {γ ν : ℝ → ℝ → ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2) (hν : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2)
    (hγ1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, γ r (t + 1) = ((γ r t).1 + 2 * Real.pi, -(γ r t).2))
    (hν1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ν r (t + 1) = (-(ν r t).1, (ν r t).2))
    (hγl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |(γ r t).2| ≤ l)
    (hlt : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) (1 / 2), (γ r (1 - t)).2 < (γ r t).2)
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, t ≠ 1 / 2 → ν r t ≠ 0)
    (h2 : ∀ r ∈ Icc (0 : ℝ) 1, area (deriv (γ r) (1 / 2)) (ν r (1 / 2)) ≠ 0) :
    IsBandPath V
      (fun t => pushVector I N ((γ 0 t).1, (γ 0 t).2, l * Real.sin (Real.pi * t))
        ((ν 0 t).1, (ν 0 t).2, 0))
      fun t => pushVector I N ((γ 1 t).1, (γ 1 t).2, l * Real.sin (Real.pi * t))
        ((ν 1 t).1, (ν 1 t).2, 0) := by
  refine isBandPath_tube hN hglide himm hinj (h := fun _ t => l * Real.sin (Real.pi * t)) hγ hν
    (by fun_prop) hγ1 hν1 (fun _ _ t => ?_) hγl (fun _ _ t => ?_) (fun r hr => ?_)
    fun r hr t ht => ?_
  · simp only [mul_add, mul_one, Real.sin_add_pi]
    ring
  · rw [abs_mul, abs_of_pos hl]
    exact mul_le_of_le_one_right hl.le (Real.abs_sin_le_one _)
  · exact Skein.injective_lift_of_lt hl.ne' (fun t => by rw [hγ1 r hr]) (fun t => by rw [hγ1 r hr])
      (hlt r hr)
  · by_cases h : t = 1 / 2
    · rw [h]
      exact .inr (h2 r hr)
    · refine .inl ⟨?_, h0 r hr t ht h⟩
      rw [deriv_height]
      exact mul_ne_zero hl.ne' (mul_ne_zero (cos_ne_zero_of_ne ht h) Real.pi_ne_zero)

/-- **Turning the field through vectors that go down at the time `1/2`.** Along a lifted curve
whose shadow goes down at the time `1/2` the quarter turns of two families of vectors are joined if
the vectors do not vanish and point down at the time `1/2`. -/
theorem isBandPath_turn (hl : 0 < l) {γ : ℝ → ℝ × ℝ} {h : ℝ → ℝ → ℝ × ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hγ : ContDiff ℝ ∞ γ) (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hγ1 : ∀ t, γ (t + 1) = ((γ t).1 + 2 * Real.pi, -(γ t).2))
    (hh1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, h r (t + 1) = ((h r t).1, -(h r t).2))
    (hγl : ∀ t, |(γ t).2| ≤ l)
    (hlt : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (γ (1 - t)).2 < (γ t).2) (hdn : (deriv γ (1 / 2)).2 < 0)
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, h r t ≠ 0) (h2 : ∀ r ∈ Icc (0 : ℝ) 1, (h r (1 / 2)).2 < 0) :
    IsBandPath V
      (fun t => pushVector I N ((γ t).1, (γ t).2, l * Real.sin (Real.pi * t))
        ((σ • tilt (Real.cos (Real.pi * t) ^ 2) (h 0 t)).1,
          (σ • tilt (Real.cos (Real.pi * t) ^ 2) (h 0 t)).2, 0))
      fun t => pushVector I N ((γ t).1, (γ t).2, l * Real.sin (Real.pi * t))
        ((σ • tilt (Real.cos (Real.pi * t) ^ 2) (h 1 t)).1,
          (σ • tilt (Real.cos (Real.pi * t) ^ 2) (h 1 t)).2, 0) := by
  have hh2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (h q.1 q.2).2 := contDiff_snd.comp hh
  have hh3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (h q.1 q.2).1 := contDiff_fst.comp hh
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.cos (Real.pi * q.2) ^ 2 := by fun_prop
  refine isBandPath_lift hN hglide himm hinj hl (γ := fun _ => γ)
    (ν := fun r t => σ • tilt (Real.cos (Real.pi * t) ^ 2) (h r t)) (hγ.comp contDiff_snd)
    ((hh2.neg.prodMk (hc.mul hh3)).const_smul σ) (fun _ _ => hγ1)
    (fun r hr t => ?_) (fun _ _ => hγl) (fun _ _ => hlt) (fun r hr t ht ht2 => ?_) fun r hr => ?_
  · rw [hh1 r hr]
    simp only [tilt, mul_add, mul_one, Real.cos_add_pi, Prod.smul_mk, smul_eq_mul]
    ext
    · simp
    · simp
  · exact smul_ne_zero hσ (tilt_ne_zero (pow_ne_zero 2 (cos_ne_zero_of_ne ht ht2)) (h0 r hr t))
  · rw [area_smul, area_tilt, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have := mul_pos_of_neg_of_neg hdn (h2 r hr)
    exact mul_ne_zero hσ (by simpa using this.ne')

/-- **The way to the core.** A plane curve around the band whose way after the time `1/2` is below
everything before, lifted to the height `l sin (πt)` and framed by a field of the plane that is
nowhere tangent to it, moves to the core of the band framed across, up to a sign. -/
theorem exists_isBandPath_core (hl : 0 < l) {γ n : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hn : ContDiff ℝ ∞ n) (hγ1 : ∀ t, γ (t + 1) = ((γ t).1 + 2 * Real.pi, -(γ t).2))
    (hn1 : ∀ t, n (t + 1) = (-(n t).1, (n t).2)) (hγl : ∀ t, |(γ t).2| ≤ l)
    (hγi : Injective γ) (hγ0 : ∀ t, deriv γ t ≠ 0)
    (hgt : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (γ (1 / 2)).2 < (γ t).2)
    (hle : ∀ t ∈ Icc (1 / 2 : ℝ) 1, (γ t).2 ≤ (γ (1 / 2)).2) (hdn : (deriv γ (1 / 2)).2 < 0)
    (hind : ∀ t, area (deriv γ t) (n t) ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsBandPath V
      (fun t => pushVector I N ((γ t).1, (γ t).2, l * Real.sin (Real.pi * t)) ((n t).1, (n t).2, 0))
      fun t => pushVector I N (2 * Real.pi * t, 0, 0) (0, σ, 0) := by
  have hpi := Real.pi_pos
  have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hlt : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (γ (1 - t)).2 < (γ t).2 := fun t ht =>
    (hle (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_lt (hgt t ht)
  have hd1 := deriv_add_one_of_glide (hγ.differentiable (by simp)) hγ1
  -- the side of the field
  obtain ⟨σ, hσ, hσn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, 0 < σ * area (deriv γ t) (n t) := by
    have hc : Continuous fun t => area (deriv γ t) (n t) := by
      have := hγ'.continuous
      have := hn.continuous
      unfold area
      fun_prop
    rcases lt_or_gt_of_ne (hind 0) with h | h
    · refine ⟨-1, .inr rfl, fun t => ?_⟩
      by_contra ht
      obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ t)
        hc.continuousOn ⟨h.le, by linarith⟩
      exact hind s hs
    · refine ⟨1, .inl rfl, fun t => ?_⟩
      by_contra ht
      obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
        hc.continuousOn ⟨by linarith, h.le⟩
      exact hind s hs
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hsq : ∀ t, 0 < (deriv γ t).1 * (deriv γ t).1 + (deriv γ t).2 * (deriv γ t).2 := fun t => by
    by_contra h
    have h1 := mul_self_nonneg (deriv γ t).1
    have h2 := mul_self_nonneg (deriv γ t).2
    exact hγ0 t (Prod.ext (mul_self_eq_zero.1 (by linarith)) (mul_self_eq_zero.1 (by linarith)))
  refine ⟨σ, hσ, ?_⟩
  have h1c : ContDiff ℝ ∞ fun q : ℝ × ℝ => (deriv γ q.2).1 :=
    contDiff_fst.comp (hγ'.comp contDiff_snd)
  have h2c : ContDiff ℝ ∞ fun q : ℝ × ℝ => (deriv γ q.2).2 :=
    contDiff_snd.comp (hγ'.comp contDiff_snd)
  -- from the given field to the quarter turn of the velocity
  have hA : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
      area (deriv γ t) ((1 - r) • n t + r • σ • tilt 1 (deriv γ t)) ≠ 0 := fun r hr t h => by
    rw [area_add, area_smul, area_smul, area_smul, area_tilt, one_mul] at h
    have e : (1 - r) * (σ * area (deriv γ t) (n t)) + r * ((deriv γ t).1 * (deriv γ t).1 +
        (deriv γ t).2 * (deriv γ t).2) = 0 := by
      linear_combination σ * h - r * ((deriv γ t).1 * (deriv γ t).1 +
        (deriv γ t).2 * (deriv γ t).2) * hσσ
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0] at e
      have := hσn t
      simp at e
      rcases e with e | e
      · exact hσ0 e
      · exact hind t e
    · have := mul_nonneg (sub_nonneg.2 hr.2) (hσn t).le
      have := mul_pos h0 (hsq t)
      linarith
  have sa := isBandPath_lift hN hglide himm hinj hl (γ := fun _ => γ)
    (ν := fun r t => (1 - r) • n t + r • σ • tilt 1 (deriv γ t)) (hγ.comp contDiff_snd)
    (by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => n q.2 := hn.comp contDiff_snd
      unfold tilt
      fun_prop)
    (fun _ _ => hγ1)
    (fun r _ t => by
      rw [hn1, hd1]
      simp only [tilt]
      ext
      · simp
        ring
      · simp) (fun _ _ => hγl) (fun _ _ => hlt)
    (fun r hr t _ _ h0 => hA r hr t (by rw [h0]; simp [area])) (fun r hr => hA r hr _)
  -- the field becomes directed along the first axis at the time `1/2`
  have sb := isBandPath_lift hN hglide himm hinj hl (γ := fun _ => γ)
    (ν := fun r t => σ • tilt (1 - r + r * Real.cos (Real.pi * t) ^ 2) (deriv γ t))
    (hγ.comp contDiff_snd)
    (by
      unfold tilt
      fun_prop)
    (fun _ _ => hγ1)
    (fun r _ t => by
      rw [hd1]
      simp only [tilt, mul_add, mul_one, Real.cos_add_pi]
      ext
      · simp
      · simp) (fun _ _ => hγl) (fun _ _ => hlt)
    (fun r hr t ht ht2 => smul_ne_zero hσ0 (tilt_ne_zero (by
      have := sq_pos_of_ne_zero (cos_ne_zero_of_ne ht ht2)
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 this
        linarith [hr.2]) (hγ0 t)))
    (fun r hr => by
      rw [area_smul, area_tilt]
      refine mul_ne_zero hσ0 (ne_of_gt ?_)
      have h1 := mul_pos_of_neg_of_neg hdn hdn
      have h2 : 0 ≤ 1 - r + r * Real.cos (Real.pi * (1 / 2)) ^ 2 :=
        add_nonneg (sub_nonneg.2 hr.2) (mul_nonneg hr.1 (sq_nonneg _))
      have := mul_nonneg h2 (mul_self_nonneg (deriv γ (1 / 2)).1)
      linarith)
  -- turning the field through chords
  have hS := contDiff_secant hγ
  have sc := isBandPath_turn hN hglide himm hinj hl (h := fun r t => secant γ (t - r / 2) t) hσ0 hγ
    (hS.comp (f := fun q : ℝ × ℝ => (q.2 - q.1 / 2, q.2)) (by fun_prop)) hγ1
    (fun r _ t => by rw [← secant_add_one hγ hγ1, sub_add_eq_add_sub]) hγl hlt hdn
    (fun _ _ _ => secant_ne_zero hγ hγi hγ0 _ _) (fun r hr => by
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hdn
      · exact secant_snd_neg hγ (by linarith) (hgt _ ⟨by linarith [hr.2], by linarith⟩))
  have sd := isBandPath_turn hN hglide himm hinj hl
    (h := fun r t => secant γ (t - 1 / 2) (t + r / 2)) hσ0 hγ
    (hS.comp (f := fun q : ℝ × ℝ => (q.2 - 1 / 2, q.2 + q.1 / 2)) (by fun_prop)) hγ1
    (fun r _ t => by
      rw [← secant_add_one hγ hγ1, sub_add_eq_add_sub, add_right_comm]) hγl hlt hdn
    (fun _ _ _ => secant_ne_zero hγ hγi hγ0 _ _) (fun r hr => by
      rw [sub_self]
      exact secant_snd_neg hγ (by linarith [hr.1])
        ((hle _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans_lt
          (hgt 0 ⟨le_rfl, by norm_num⟩)))
  -- the target curve, a circle around the core
  let δ : ℝ → ℝ × ℝ := fun t => (2 * Real.pi * t, l * Real.cos (Real.pi * t))
  have hδd : ∀ t,
      HasDerivAt δ (2 * Real.pi, -(l * Real.pi * Real.sin (Real.pi * t))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    refine (h2.prodMk (h1.cos.const_mul l)).congr_deriv (Prod.ext rfl ?_)
    simp only
    ring
  have hshift : ∀ t, (γ (t + 1 - 1 / 2)).2 = -(γ (t - 1 / 2)).2 := fun t => by
    rw [show t + 1 - 1 / 2 = t - 1 / 2 + 1 by ring, hγ1]
  have hpos : 0 < (γ 0).2 := by
    have h1 := hlt 0 ⟨le_rfl, by norm_num⟩
    have h2 := hγ1 0
    rw [zero_add] at h2
    rw [sub_zero, h2] at h1
    linarith
  have se := isBandPath_turn hN hglide himm hinj hl
    (h := fun r t => (2 * Real.pi, (1 - r) * (-2 * (γ (t - 1 / 2)).2) +
      r * -(l * Real.pi * Real.sin (Real.pi * t)))) hσ0 hγ
    (by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (γ (q.2 - 1 / 2)).2 :=
        contDiff_snd.comp (hγ.comp (by fun_prop))
      fun_prop) hγ1
    (fun r _ t => by
      simp only [hshift, mul_add, mul_one, Real.sin_add_pi]
      ext
      · rfl
      · simp only
        ring) hγl hlt hdn
    (fun _ _ _ h0 => by
      have := congrArg Prod.fst h0
      simp at this) (fun r hr => by
      have h1 : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      simp only [h1, sub_self, mul_one]
      have h2 := mul_pos hl hpi
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · have := mul_nonneg (sub_nonneg.2 hr.2) hpos.le
        have := mul_pos h0 h2
        linarith)
  -- the curve moves to the circle
  have sf := isBandPath_lift hN hglide himm hinj hl (γ := fun r t => (1 - r) • γ t + r • δ t)
    (ν := fun _ t => σ • tilt (Real.cos (Real.pi * t) ^ 2)
      (2 * Real.pi, -(l * Real.pi * Real.sin (Real.pi * t))))
    (by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.2 := hγ.comp contDiff_snd
      fun_prop) (by
      unfold tilt
      fun_prop)
    (fun r _ t => by
      simp only [hγ1, δ, mul_add, mul_one, Real.cos_add_pi]
      ext
      · simp
        ring
      · simp
        ring)
    (fun r _ t => by
      simp only [tilt, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
      ext
      · simp
      · simp)
    (fun r hr t => by
      have h1 : |l * Real.cos (Real.pi * t)| ≤ l := by
        rw [abs_mul, abs_of_pos hl]
        exact mul_le_of_le_one_right hl.le (Real.abs_cos_le_one _)
      calc |((1 - r) • γ t + r • δ t).2| =
            |(1 - r) * (γ t).2 + r * (l * Real.cos (Real.pi * t))| := rfl
        _ ≤ |(1 - r) * (γ t).2| + |r * (l * Real.cos (Real.pi * t))| := abs_add_le _ _
        _ = (1 - r) * |(γ t).2| + r * |l * Real.cos (Real.pi * t)| := by
          rw [abs_mul, abs_mul r, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1]
        _ ≤ (1 - r) * l + r * l := add_le_add
          (mul_le_mul_of_nonneg_left (hγl t) (sub_nonneg.2 hr.2))
          (mul_le_mul_of_nonneg_left h1 hr.1)
        _ = l := by ring)
    (fun r hr t ht => by
      have h1 : 0 < Real.cos (Real.pi * t) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have h2 : Real.cos (Real.pi * (1 - t)) = -Real.cos (Real.pi * t) := by
        rw [mul_sub, mul_one, Real.cos_pi_sub]
      have h3 := hlt t ht
      have h4 := mul_pos hl h1
      show (1 - r) * (γ (1 - t)).2 + r * (l * Real.cos (Real.pi * (1 - t))) <
        (1 - r) * (γ t).2 + r * (l * Real.cos (Real.pi * t))
      rw [h2]
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · have := mul_nonneg (sub_nonneg.2 hr.2) (sub_pos.2 h3).le
        have := mul_pos h0 h4
        linarith)
    (fun r hr t ht ht2 => smul_ne_zero hσ0 (tilt_ne_zero (pow_ne_zero 2 (cos_ne_zero_of_ne ht ht2))
      fun h0 => by
        have := congrArg Prod.fst h0
        simp at this))
    (fun r hr => by
      have h1 : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have h2 : Real.cos (Real.pi * (1 / 2)) = 0 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      have h3 := (((hγ.differentiable (by simp) (1 / 2)).hasDerivAt.const_smul (1 - r)).add
        ((hδd (1 / 2)).const_smul r)).deriv
      rw [show (fun t => (1 - r) • γ t + r • δ t) = (1 - r) • γ + r • δ from rfl, h3, area_smul,
        area_tilt, h1, h2]
      refine mul_ne_zero hσ0 ?_
      have h4 := mul_pos hl hpi
      have h5 : (1 - r) * (deriv γ (1 / 2)).2 + r * -(l * Real.pi * 1) < 0 := by
        rcases hr.1.eq_or_lt with h0 | h0
        · rw [← h0]
          linarith
        · have := mul_nonneg (sub_nonneg.2 hr.2) (neg_pos.2 hdn).le
          have := mul_pos h0 h4
          linarith
      have h6 : -(l * Real.pi * 1) < 0 := by linarith
      have h7 := mul_pos_of_neg_of_neg h5 h6
      simpa using h7.ne')
  -- the field turns to the direction across the band
  have sg := isBandPath_lift hN hglide himm hinj hl (γ := fun _ => δ)
    (ν := fun r t => σ • ((1 - r) * (l * Real.pi * Real.sin (Real.pi * t)),
      (1 - r) * (Real.cos (Real.pi * t) ^ 2 * (2 * Real.pi)) + r))
    (by fun_prop) (by fun_prop)
    (fun _ _ t => by
      simp only [δ, mul_add, mul_one, Real.cos_add_pi]
      ext
      · rfl
      · simp)
    (fun r _ t => by
      simp only [mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
      ext
      · simp
      · simp)
    (fun _ _ t => by
      show |l * Real.cos (Real.pi * t)| ≤ l
      rw [abs_mul, abs_of_pos hl]
      exact mul_le_of_le_one_right hl.le (Real.abs_cos_le_one _))
    (fun _ _ t ht => by
      have h1 : 0 < Real.cos (Real.pi * t) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have h2 := mul_pos hl h1
      show l * Real.cos (Real.pi * (1 - t)) < l * Real.cos (Real.pi * t)
      rw [mul_sub, mul_one, Real.cos_pi_sub]
      linarith)
    (fun r hr t ht ht2 => smul_ne_zero hσ0 fun h0 => by
      have h1 := congrArg Prod.snd h0
      have h2 := sq_pos_of_ne_zero (cos_ne_zero_of_ne ht ht2)
      have h3 : (1 - r) * (Real.cos (Real.pi * t) ^ 2 * (2 * Real.pi)) + r = 0 := h1
      have h4 : 0 < Real.cos (Real.pi * t) ^ 2 * (2 * Real.pi) := by positivity
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0] at h3
        linarith
      · have := mul_nonneg (sub_nonneg.2 hr.2) h4.le
        linarith)
    (fun r hr => by
      have h1 : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have h2 : Real.cos (Real.pi * (1 / 2)) = 0 := by
        rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      rw [(hδd (1 / 2)).deriv, area_smul, h1, h2]
      refine mul_ne_zero hσ0 (ne_of_gt ?_)
      simp only [area]
      have h4 := mul_pos hl hpi
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        have := mul_pos h4 h4
        linarith
      · have := mul_nonneg (sub_nonneg.2 hr.2) (mul_pos h4 h4).le
        have := mul_pos hpi h0
        linarith)
  -- the circle shrinks to the core
  have sh := isBandPath_tube hN hglide himm hinj
    (γ := fun r t => (2 * Real.pi * t, (1 - r) * (l * Real.cos (Real.pi * t))))
    (ν := fun _ _ => (0, σ)) (h := fun r t => (1 - r) * (l * Real.sin (Real.pi * t)))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun r _ t => by
      simp only [mul_add, mul_one, Real.cos_add_pi]
      ext
      · rfl
      · simp only
        ring)
    (fun r _ t => by simp)
    (fun r _ t => by
      simp only [mul_add, mul_one, Real.sin_add_pi]
      ring)
    (fun r hr t => by
      show |(1 - r) * (l * Real.cos (Real.pi * t))| ≤ l
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_pos hl]
      exact (mul_le_of_le_one_left (by positivity) (by linarith [hr.1])).trans
        (mul_le_of_le_one_right hl.le (Real.abs_cos_le_one _)))
    (fun r hr t => by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_pos hl]
      exact (mul_le_of_le_one_left (by positivity) (by linarith [hr.1])).trans
        (mul_le_of_le_one_right hl.le (Real.abs_sin_le_one _)))
    (fun r _ t t' htt' => mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) htt'))
    (fun r hr t ht => .inr (by
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
        simpa using (hasDerivAt_id t).const_mul Real.pi
      have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      rw [(h2.prodMk ((h1.cos.const_mul l).const_mul (1 - r))).deriv]
      simpa [area] using hσ0))
  refine ((((((((sa.trans_of_eq sb fun t => ?_).trans_of_eq sc fun t => ?_).trans_of_eq sd
    fun t => ?_).trans_of_eq se fun t => ?_).trans_of_eq sf fun t => ?_).trans_of_eq sg
    fun t => ?_).trans_of_eq sh fun t => ?_)).congr (fun t => ?_) fun t => ?_
  · simp
  · simp
  · simp
  · have h := secant_once hγ hγ1 (t - 1 / 2)
    rw [show t - 1 / 2 + 1 = t + 1 / 2 by ring] at h
    rw [h]
    simp
  · simp
  · simp [tilt]
  · simp [δ]
  · simp
  · simp

end Tube

end Published2.Links.BandLink
