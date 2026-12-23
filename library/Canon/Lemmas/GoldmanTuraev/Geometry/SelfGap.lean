/-
The signed crossings of a piece of a curve with itself.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.DividedDifference
import Canon.Lemmas.GoldmanTuraev.Geometry.GapCrossings
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Crossings of a piece with itself

The chords of a piece of a curve between rays form a map of a triangle of parameters.  On its
three sides it turns as the velocity and as the chords to the two ends, so the signed crossings of
the piece with itself are the turning of its velocity, corrected by the order of its two ends.

## Main results

* `GoldmanTuraev.RayCurve.chord_eventually_eq`: chords are multiples of differences.
* `GoldmanTuraev.RayCurve.two_pi_mul_neg_sum_self`: the crossings of a piece with itself.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

open Gap

variable {n : ℕ} {R : Rays n}

namespace RayCurve

variable (X : RayCurve R)

/-- Between coinciding parameters the chord is a positive continuous multiple of the difference. -/
theorem chord_eventually_eq {v : ℝ × ℝ} (h : v.2 - v.1 ∈ Ioo 0 (2 * π)) :
    0 < chordFactor v ∧ ContinuousAt chordFactor v ∧
      ∀ᶠ w in 𝓝 v, chord X.vel w = chordFactor w • (X.pos w.2 - X.pos w.1) := by
  refine ⟨chordFactor_pos h, continuousAt_chordFactor h, ?_⟩
  filter_upwards [(continuous_snd.sub continuous_fst).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds h)] with w hw
  exact chord_eq_smul X.hasDerivAt X.continuous_vel X.periodic (hw : _ ∈ Ioo _ _).1.ne'
    (hw : _ ∈ Ioo _ _).2.ne

/-- A velocity on a ray is not straight up. -/
theorem not_isUp_vel {t : ℝ} {l : Letter n}
    (hv : 0 < (if l.2 then 1 else -1) * X.vel t 0) :
    ¬IsUp (X.vel t) ∧ ¬IsUp (-X.vel t) ∧
      (SignType.sign (X.vel t 0) : ℤ) = if l.2 then 1 else -1 := by
  obtain ⟨k, b⟩ := l
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul] at hv ⊢
  · exact ⟨fun h => by linarith [h.1], fun h => by have := h.1; simp at this; linarith,
      by rw [sign_neg (by linarith)]; rfl⟩
  · exact ⟨fun h => by linarith [h.1], fun h => by have := h.1; simp at this; linarith,
      by rw [sign_pos hv]; rfl⟩

/-- **Crossings of a piece with itself.** -/
theorem two_pi_mul_neg_sum_self {p₀ p₁ : ℝ} {l₀ l₁ : Letter n} (hp : p₀ < p₁)
    (hp' : p₁ ≤ p₀ + 2 * π) (hX₀ : R.CrossesAt X.pos p₀ l₀) (hX₁ : R.CrossesAt X.pos p₁ l₁)
    (hv₀ : 0 < (if l₀.2 then 1 else -1) * X.vel p₀ 0)
    (hv₁ : 0 < (if l₁.2 then 1 else -1) * X.vel p₁ 0)
    (hgap : ∀ s ∈ Ioo p₀ p₁, X.pos s ∈ R.slit)
    (hne : p₁ < p₀ + 2 * π → X.pos p₀ ≠ X.pos p₁) (Z : Finset (ℝ × ℝ))
    (hZ : ∀ v, v ∈ Z ↔ (v.1 ∈ Ioo p₀ p₁ ∧ v.2 ∈ Ioo p₀ p₁ ∧ v.1 < v.2) ∧
      X.pos v.1 = X.pos v.2)
    (hdet : ∀ v ∈ Z, planeDet (X.vel v.1) (X.vel v.2) ≠ 0)
    {φ : ℝ → ℝ} (hφ : IsAngleOn φ X.vel (Icc p₀ p₁)) :
    2 * π * -((∑ z ∈ Z, (SignType.sign (planeDet (X.vel z.1) (X.vel z.2)) : ℤ) : ℤ) : ℝ) =
      (φ p₁ - φ p₀) - (sideAngle true (X.vel p₁) - sideAngle true (X.vel p₀)) +
        π * (((if l₁.2 then 1 else -1) +
          endSign (Gap.exit l₀, X.pos p₀ 1) (Gap.entry l₁, X.pos p₁ 1) : ℤ) : ℝ) := by
  classical
  set V := X.vel with hVdef
  set G := chord V with hGdef
  have hG : Continuous G := continuous_chord X.continuous_vel
  have hdiag : ∀ s, G (s, s) = V s := chord_self X.hasDerivAt X.continuous_vel X.periodic
  obtain ⟨hup₀, -, -⟩ := X.not_isUp_vel hv₀
  obtain ⟨hup₁, hup₁', hsgn₁⟩ := X.not_isUp_vel hv₁
  have hgood : ∀ s t, p₀ ≤ s → s < t → t ≤ p₁ → t - s < 2 * π → 0 < chordFactor (s, t) ∧
      G (s, t) = chordFactor (s, t) • (X.pos t - X.pos s) := fun s t _ h2 _ h4 =>
    have h := X.chord_eventually_eq (v := (s, t)) ⟨sub_pos.2 h2, h4⟩
    ⟨h.1, h.2.2.self_of_nhds⟩
  have hray₀ : X.pos p₀ ∉ R.slit := fun h => (h l₀.1 hX₀.1).not_gt hX₀.2.1
  have hray₁ : X.pos p₁ ∉ R.slit := fun h => (h l₁.1 hX₁.1).not_gt hX₁.2.1
  have hzero : ∀ s t, p₀ ≤ s → s ≤ t → t ≤ p₁ → (G (s, t) = 0 ↔ (s, t) ∈ Z) := by
    intro s t h1 h2 h3
    constructor
    · intro h
      rcases h2.eq_or_lt with rfl | h2
      · exact absurd ((hdiag s).symm.trans h) (X.vel_ne_zero s)
      rcases (show t - s ≤ 2 * π by linarith).eq_or_lt with h4 | h4
      · obtain rfl : t = s + 2 * π := by linarith
        rw [hGdef, chord_add_period X.hasDerivAt X.continuous_vel X.periodic] at h
        exact absurd (neg_eq_zero.1 h) (X.vel_ne_zero _)
      obtain ⟨hc, e⟩ := hgood s t h1 h2 h3 h4
      rw [e, smul_eq_zero, or_iff_right hc.ne', sub_eq_zero] at h
      rcases h1.eq_or_lt with rfl | h1
      · rcases h3.eq_or_lt with rfl | h3
        · exact absurd h.symm (hne (by linarith))
        · exact absurd (h ▸ hgap t ⟨h2, h3⟩) hray₀
      rcases h3.eq_or_lt with rfl | h3
      · exact absurd (h.symm ▸ hgap s ⟨h1, h2⟩) hray₁
      exact (hZ _).2 ⟨⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩, h2⟩, h.symm⟩
    · intro hz
      obtain ⟨⟨h1', h2', h3'⟩, he⟩ := (hZ _).1 hz
      rw [(hgood s t h1 h3' h3 (by linarith [h1'.1, h2'.2])).2, he, sub_self, smul_zero]
  -- the square mapped to the triangle
  let T : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, w.1 + w.2 * (p₁ - w.1))
  have hT : Continuous T := by fun_prop
  have hTmem : ∀ w ∈ Icc p₀ p₁ ×ˢ Icc (0 : ℝ) 1, p₀ ≤ (T w).1 ∧ (T w).1 ≤ (T w).2 ∧ (T w).2 ≤ p₁ :=
    fun w ⟨h1, h2⟩ => ⟨h1.1, le_add_of_nonneg_right (mul_nonneg h2.1 (by linarith [h1.2])), by
      show w.1 + w.2 * (p₁ - w.1) ≤ p₁
      nlinarith [h1.2, h2.2]⟩
  let back : ℝ × ℝ → ℝ × ℝ := fun v => (v.1, (v.2 - v.1) / (p₁ - v.1))
  have hback : ∀ v ∈ Z, T (back v) = v := fun v hv => by
    have h := ((hZ v).1 hv).1.1.2
    simp [T, back, div_mul_cancel₀ _ (sub_pos.2 h).ne']
  have hback' : ∀ v ∈ Z, back v ∈ Ioo p₀ p₁ ×ˢ Ioo (0 : ℝ) 1 := fun v hv => by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hZ v).1 hv
    refine ⟨h1, div_pos (by linarith) (by linarith [h1.2]), ?_⟩
    rw [div_lt_one (by linarith [h1.2])]
    linarith [h2.2]
  let D' : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun v =>
    chordFactor v • ((ContinuousLinearMap.toSpanSingleton ℝ (V v.2)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) - (ContinuousLinearMap.toSpanSingleton ℝ (V v.1)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let T' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun w =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ +
      (w.2 • (-ContinuousLinearMap.fst ℝ ℝ ℝ) + (p₁ - w.1) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hT' : ∀ w, HasFDerivAt T (T' w) w := fun w =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.add
      (hasFDerivAt_snd.mul (hasFDerivAt_fst.const_sub p₁)))
  let H' : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun w => (D' (T w)).comp (T' w)
  have hder : ∀ w ∈ Z.image back, HasFDerivAt (fun w => G (T w)) (H' w) w := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨⟨h1, h2, h3⟩, he⟩ := (hZ v).1 hv
    obtain ⟨-, hc, hev⟩ := X.chord_eventually_eq (v := v)
      ⟨sub_pos.2 h3, by linarith [h1.1, h2.2]⟩
    refine HasFDerivAt.comp (back v) (g := G) ?_ (hT' _)
    rw [hback v hv]
    exact (hasFDerivAt_smul_of_eq_zero hc (hasFDerivAt_pos_sub X X v)
      (sub_eq_zero.2 he.symm)).congr_of_eventuallyEq hev
  have hsign : ∀ v ∈ Z, (SignType.sign (planeDet (H' (back v) (1, 0)) (H' (back v) (0, 1))) : ℤ) =
      -(SignType.sign (planeDet (V v.1) (V v.2)) : ℤ) := by
    intro v hv
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hZ v).1 hv
    have hc := chordFactor_pos (p := v) ⟨sub_pos.2 h3, by linarith [h1.1, h2.2]⟩
    simp only [H', ContinuousLinearMap.comp_apply, hback v hv]
    rw [planeDet_map, sign_mul, sign_planeDet_smul_sub X X v hc.ne']
    simp [T', back, sign_pos (sub_pos.2 h1.2)]
    rfl
  have hdet' : ∀ w ∈ Z.image back, planeDet (H' w (1, 0)) (H' w (0, 1)) ≠ 0 := by
    intro w hw h0
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have h := hsign v hv
    rw [h0, sign_zero] at h
    refine hdet v hv (sign_eq_zero_iff.1 ?_)
    revert h
    generalize SignType.sign (planeDet (V v.1) (V v.2)) = a
    revert a
    decide
  have hzero' : ∀ w ∈ Icc p₀ p₁ ×ˢ Icc (0 : ℝ) 1, G (T w) = 0 ↔ w ∈ Z.image back := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hTmem w hw
    rw [show T w = ((T w).1, (T w).2) from rfl, hzero _ _ h1 h2 h3, Finset.mem_image]
    constructor
    · intro hv
      refine ⟨_, hv, ?_⟩
      have hlt : w.1 < p₁ := ((hZ _).1 hv).1.1.2
      simp [back, T, mul_div_assoc, div_self (sub_pos.2 hlt).ne']
    · rintro ⟨v, hv, rfl⟩
      rwa [hback v hv]
  -- the four sides
  have hb : IsAngleOn φ (fun s => G (T (s, 0))) (Icc p₀ p₁) := by simpa [T, hdiag] using hφ
  have hr : IsAngleOn (fun _ => φ p₁) (fun u => G (T (p₁, u))) (Icc 0 1) :=
    ⟨continuousOn_const, fun u _ => by simpa [T, hdiag] using hφ.2 p₁ (right_mem_Icc.2 hp.le)⟩
  have hne' : ∀ s t, p₀ ≤ s → s ≤ t → t ≤ p₁ → (s = p₀ ∨ t = p₁) → G (s, t) ≠ 0 := by
    intro s t h1 h2 h3 h4 h0
    obtain ⟨⟨h5, h6, -⟩, -⟩ := (hZ _).1 ((hzero s t h1 h2 h3).1 h0)
    rcases h4 with h4 | h4
    exacts [h5.1.ne' h4, h6.2.ne h4]
  have hfar : IsUp (-G (p₀, p₁)) ∨ IsUp (G (p₀, p₁)) → p₁ < p₀ + 2 * π := by
    refine fun h => hp'.lt_of_ne fun e => ?_
    rw [hGdef, e, chord_add_period X.hasDerivAt X.continuous_vel X.periodic, ← e, neg_neg] at h
    exact h.elim hup₁ hup₁'
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := exists_isAngleOn_sideAngle hp (f := fun s => -G (s, p₁))
    (hG.comp (continuous_id.prodMk continuous_const)).neg.continuousOn
    (fun s hs => neg_ne_zero.2 (hne' s p₁ hs.1 hs.2 le_rfl (Or.inr rfl)))
    (fun s hs h => by
      obtain ⟨hc, e⟩ := hgood s p₁ hs.1.le hs.2 le_rfl (by linarith [hs.1])
      rw [e, ← smul_neg, neg_sub, isUp_smul_iff hc] at h
      exact not_isUp_sub (hgap s hs) hX₁.1 hX₁.2.1 h)
    l₀.2 true
    (fun h => by
      have hlt := hfar (Or.inl h)
      obtain ⟨hc, e⟩ := hgood p₀ p₁ le_rfl hp le_rfl (by linarith)
      rw [e, ← smul_neg, neg_sub, isUp_smul_iff hc] at h
      have hev : ∀ᶠ s in 𝓝[>] p₀, s < p₁ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)
      filter_upwards [eventually_onSide_right hX₀, hev, self_mem_nhdsWithin]
        with s hs hs1 (hs0 : p₀ < s)
      obtain ⟨hc', e'⟩ := hgood s p₁ hs0.le hs1 le_rfl (by linarith)
      rw [e', ← smul_neg, neg_sub]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, onSide_smul_iff hc']
      have h0 := h.1
      simp only [PiLp.sub_apply, hX₀.1] at h0
      rwa [← sub_eq_zero.1 h0])
    (fun h => absurd h (by rwa [hdiag]))
  obtain ⟨ψ, hψ, hψ₀, hψ₁⟩ := exists_isAngleOn_sideAngle hp (f := fun t => G (p₀, t))
    (hG.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht => hne' p₀ t le_rfl ht.1 ht.2 (Or.inl rfl))
    (fun t ht h => by
      obtain ⟨hc, e⟩ := hgood p₀ t le_rfl ht.1 ht.2.le (by linarith [ht.2])
      rw [e, isUp_smul_iff hc] at h
      exact not_isUp_sub (hgap t ht) hX₀.1 hX₀.2.1 h)
    true (!l₁.2)
    (fun h => absurd h (by rwa [hdiag]))
    (fun h => by
      have hlt := hfar (Or.inr h)
      obtain ⟨hc, e⟩ := hgood p₀ p₁ le_rfl hp le_rfl (by linarith)
      rw [e, isUp_smul_iff hc] at h
      have hev : ∀ᶠ t in 𝓝[<] p₁, p₀ < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)
      filter_upwards [eventually_onSide_left hX₁, hev, self_mem_nhdsWithin]
        with t ht ht0 (ht1 : t < p₁)
      obtain ⟨hc', e'⟩ := hgood p₀ t le_rfl ht0 ht1.le (by linarith)
      rw [e']
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, onSide_smul_iff hc']
      have h0 := h.1
      simp only [PiLp.sub_apply, hX₁.1] at h0
      rwa [← sub_eq_zero.1 h0])
  have ht : IsAngleOn (fun s => θ s + π) (fun s => G (T (s, 1))) (Icc p₀ p₁) := by
    simpa [T] using hθ.add_pi
  have hl : IsAngleOn (fun u => ψ (p₀ + u * (p₁ - p₀))) (fun u => G (T (p₀, u))) (Icc 0 1) :=
    hψ.comp (g := fun u => p₀ + u * (p₁ - p₀)) (by fun_prop) fun u hu =>
      (hTmem (p₀, u) ⟨left_mem_Icc.2 hp.le, hu⟩).2
  have main := boundary_angle_eq_sum_sign hp.le zero_le_one (hG.comp hT).continuousOn
    (Z.image back) (G' := H')
    (fun w hw => by obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw; exact hback' v hv)
    hzero' hder hdet' hb ht hl hr
  have hinj : InjOn back Z := fun a ha b hb h => by rw [← hback a ha, h, hback b hb]
  rw [Finset.sum_image hinj, Finset.sum_congr rfl hsign, Finset.sum_neg_distrib] at main
  push_cast at main ⊢
  rw [← main]
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, hψ₀, hψ₁, hθ₀, hθ₁, hdiag, sub_self]
  -- the two ends
  have hflip : sideAngle true (-V p₁) =
      sideAngle true (V p₁) - π * ((if l₁.2 then 1 else -1 : ℤ) : ℝ) := by
    have h := endsAngle_of_ne true true (w := V p₁) fun e => by simp [e] at hv₁
    rw [hsgn₁] at h
    rw [← h, endsAngle]
    ring
  have hends : endsAngle l₀.2 (!l₁.2) (-G (p₀, p₁)) =
      π * endSign (Gap.exit l₀, X.pos p₀ 1) (Gap.entry l₁, X.pos p₁ 1) := by
    rcases hp'.eq_or_lt with e | hlt
    · have h0 : X.pos p₀ = X.pos p₁ := by rw [e, X.periodic]
      have hk : l₀.1 = l₁.1 := R.strictMono.injective
        ((hX₀.1.symm.trans (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0)).trans hX₁.1)
      have hvel : V p₀ = V p₁ := by rw [e, hVdef, X.periodic_vel]
      have hne1 : V p₁ 0 ≠ 0 := fun e' => by simp [e'] at hv₁
      rw [hGdef, e, chord_add_period X.hasDerivAt X.continuous_vel X.periodic, ← e, neg_neg,
        endsAngle_of_ne _ _ hne1, hsgn₁]
      congr 1
      norm_cast
      have hb : l₀.2 = l₁.2 := by
        rw [hvel] at hv₀
        cases h₀ : l₀.2 <;> cases h₁ : l₁.2 <;> simp [h₀, h₁] at hv₀ hv₁ ⊢ <;> linarith
      obtain ⟨k, b⟩ := l₁
      obtain ⟨k', b'⟩ := l₀
      simp only at hk hb
      subst hk hb
      cases b' <;> simp [endSign, Gap.exit, Gap.entry]
    · obtain ⟨hc, e⟩ := hgood p₀ p₁ le_rfl hp le_rfl (by linarith)
      rw [e, ← smul_neg, neg_sub, endsAngle_smul _ _ hc, entry_eq_exit,
        endsAngle_sub l₀.1 l₁.1 l₀.2 (!l₁.2) hX₀.1 hX₁.1 (hne hlt)]
  rw [endsAngle, neg_neg] at hends
  push_cast at hflip ⊢
  linear_combination hends - hflip

end RayCurve

end GoldmanTuraev

end
