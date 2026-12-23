/-
The ring near its boundary.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece

/-!
# The ring near its boundary

Near the boundary of the ring the holes are the same, whether the surfaces cross or are joined in
one of the two ways.  There the ring without the holes is connected.

## Main results

* `FurtherProofs.PropertyP.ringHole_eq_zero_iff`: the holes near the boundary.
* `FurtherProofs.PropertyP.isPreconnected_ringShell`
* `FurtherProofs.PropertyP.HoledCylinder.IsRing.exists_root`: the degree of the first label along
  the ring is that of the other holes.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

theorem ringBump_eq_zero {q : ℂ × ℂ} (hq : 2 ≤ ringHeight q) : ringBump q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    unfold ringHeight at hq
    linarith)

/-- Near the boundary of the ring the three holes are the same. -/
theorem ringHole_eq_zero_iff {F : RingHole} (hF : F = crossingRing ∨ F = smoothRing ∨ F = foldRing)
    {q : ℂ × ℂ} (hq : 2 ≤ ringHeight q) :
    F q = 0 ↔ q.2 ^ 2 + (Real.log ‖q.1‖ : ℂ) ^ 2 = 0 := by
  have h0 := ringBump_eq_zero hq
  rcases hF with rfl | rfl | rfl
  · show crossingHole q = 0 ↔ _
    rw [crossingHole, h0]
    simp
  · show smoothHole q = 0 ↔ _
    rw [smoothHole, h0]
    simp
  · show foldHole q = 0 ↔ _
    obtain ⟨z, w⟩ := q
    rw [ringHeight, Complex.sq_norm, Complex.normSq_apply] at hq
    rw [foldHole, h0, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.ext_iff, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat] at hq ⊢
    set L := Real.log ‖z‖
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : w.re = 0 := (mul_eq_zero.1 (show L * w.re = 0 by linarith)).resolve_left fun h => by
        rw [h] at h1 hq
        linarith
      rw [h3] at h1 ⊢
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h3 : w.re = 0 := (mul_eq_zero.1 (show w.im * w.re = 0 by linarith)).resolve_left
        fun h => by
          rw [h] at h1 hq
          linarith
      rw [h3] at h1 ⊢
      constructor <;> linarith

private theorem re_eq_zero_of_sq_add_sq {w : ℂ} {L : ℝ} (h : w ^ 2 + (L : ℂ) ^ 2 = 0) :
    w.re = 0 := by
  have h1 : (w - L * Complex.I) * (w + L * Complex.I) = 0 := by
    linear_combination h - (L : ℂ) ^ 2 * Complex.I_sq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · simpa using congrArg Complex.re h2
  · simpa using congrArg Complex.re h2

/-- **The ring without the holes is connected near its boundary.** -/
theorem isPreconnected_ringShell {F : RingHole}
    (hF : F = crossingRing ∨ F = smoothRing ∨ F = foldRing) {a : ℝ} (ha : 2 ≤ a) :
    IsPreconnected {q | q ∈ ring 3 ∧ a < ringHeight q ∧ F q ≠ 0} := by
  set S := {q | q ∈ ring 3 ∧ a < ringHeight q ∧ F q ≠ 0}
  have hS : IsOpen S := by
    convert F.part.isOpen.inter (contDiffOn_ringHeight.continuousOn.isOpen_inter_preimage
      (isOpen_ne_fun continuous_fst continuous_const) (isOpen_Ioi (a := a))) using 1
    ext q
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.1.1, h.2.1⟩, fun h => ⟨h.1.1, h.2.2, h.1.2⟩⟩
  -- the two halves of the ring
  have key (ε : ℝ) (hε : ε ^ 2 = 1) : IsPreconnected (S ∩ {q | 0 ≤ ε * q.2.re}) := by
    let D : Set (ℝ × (ℝ × ℂ) × ℝ) := {x | 0 < ε * x.2.1.2.re ∧ x.2.2 ∈ Ioo a 9}
    let h (p : ℝ × ℂ) : ℝ := p.1 ^ 2 + ‖p.2‖ ^ 2
    let φ (x : ℝ × (ℝ × ℂ) × ℝ) : ℂ × ℂ :=
      (Complex.exp ((√(x.2.2 / h x.2.1) * x.2.1.1 : ℝ) + x.1 * Complex.I),
        (√(x.2.2 / h x.2.1) : ℝ) • x.2.1.2)
    have hD : Convex ℝ D := ((convex_Ioi (0 : ℝ)).is_linear_preimage
      (f := fun x : ℝ × (ℝ × ℂ) × ℝ => ε * x.2.1.2.re)
        ⟨fun x y => mul_add _ _ _, fun c x => by simp; ring⟩).inter
          ((convex_Ioo a 9).is_linear_preimage (f := fun x : ℝ × (ℝ × ℂ) × ℝ => x.2.2)
            ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    have hh {p : ℝ × ℂ} (hp : 0 < ε * p.2.re) : 0 < h p := by
      have h1 : p.2 ≠ 0 := fun h1 => by simp [h1] at hp
      positivity
    have hφ : ContinuousOn φ D := by
      have h1 : ContinuousOn (fun x : ℝ × (ℝ × ℂ) × ℝ => √(x.2.2 / h x.2.1)) D :=
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (hh hx.1).ne').sqrt
      exact ((Complex.continuous_ofReal.comp_continuousOn (h1.mul (by fun_prop))).add
        (by fun_prop)).cexp.prodMk (h1.smul (by fun_prop))
    have h1 : φ '' D = S ∩ {q | 0 < ε * q.2.re} := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h1 := hh hx.1
        have h2 : 0 < x.2.2 := by linarith [hx.2.1]
        have h3 : ringHeight (φ x) = x.2.2 := by
          rw [ringHeight, Complex.norm_exp, Real.log_exp, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
          rw [mul_pow, ← mul_add, Real.sq_sqrt (by positivity)]
          exact div_mul_cancel₀ _ h1.ne'
        have h4 : 0 < ε * (φ x).2.re := by
          show 0 < ε * ((√(x.2.2 / h x.2.1) : ℝ) • x.2.1.2).re
          rw [Complex.smul_re, smul_eq_mul, mul_left_comm]
          exact mul_pos (by positivity) hx.1
        refine ⟨⟨⟨Complex.exp_ne_zero _, ?_⟩, h3.symm ▸ hx.2.1, fun h5 => ?_⟩, h4⟩
        · show ringHeight (φ x) < _
          rw [h3]
          linarith [hx.2.2]
        · rw [ringHole_eq_zero_iff hF (by linarith [hx.2.1])] at h5
          rw [re_eq_zero_of_sq_add_sq h5, mul_zero] at h4
          exact h4.false
      · rintro ⟨hq, hq'⟩
        refine ⟨(q.1.arg, (Real.log ‖q.1‖, q.2), ringHeight q), ⟨hq', hq.2.1, ?_⟩, ?_⟩
        · have h1 := hq.1.2
          norm_num at h1
          exact h1
        · have h1 : ringHeight q / h (Real.log ‖q.1‖, q.2) = 1 :=
            div_self (hh (p := (_, q.2)) hq').ne'
          refine Prod.ext ?_ ?_
          · show Complex.exp ((√(ringHeight q / h (Real.log ‖q.1‖, q.2)) * Real.log ‖q.1‖ : ℝ) +
              q.1.arg * Complex.I) = q.1
            rw [h1, Real.sqrt_one, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
              Real.exp_log (norm_pos_iff.2 hq.1.1), Complex.norm_mul_exp_arg_mul_I]
          · show (√(ringHeight q / h (Real.log ‖q.1‖, q.2)) : ℝ) • q.2 = q.2
            rw [h1, Real.sqrt_one, one_smul]
    refine (hD.isPreconnected.image φ hφ).subset_closure ?_ ?_
    · rw [h1]
      exact fun q hq => ⟨hq.1, le_of_lt (α := ℝ) hq.2⟩
    · rw [h1]
      intro q hq
      have h2 : Filter.Tendsto (fun δ : ℝ => (q.1, q.2 + (δ * ε : ℝ))) (𝓝 0) (𝓝 q) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine mem_closure_of_tendsto (h2.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [(h2.mono_left nhdsWithin_le_nhds).eventually (hS.mem_nhds hq.1),
        self_mem_nhdsWithin] with δ h3 h4
      refine ⟨h3, ?_⟩
      have h5 : 0 ≤ ε * q.2.re := hq.2
      have h6 : 0 < δ := h4
      show 0 < ε * (q.2 + (δ * ε : ℝ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      nlinarith
  have h1 : S = S ∩ {q | 0 ≤ 1 * q.2.re} ∪ S ∩ {q | 0 ≤ (-1) * q.2.re} := by
    rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
    intro q _
    rcases le_total 0 q.2.re with h | h
    · exact .inl (show 0 ≤ 1 * q.2.re by linarith)
    · exact .inr (show 0 ≤ (-1) * q.2.re by linarith)
  rcases le_or_gt 9 a with h2 | h2
  · convert isPreconnected_empty
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have h3 := hq.1.2
    have h4 : a < Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := hq.2.1
    linarith
  rw [h1]
  refine IsPreconnected.union' ?_ (key 1 (by norm_num)) (key (-1) (by norm_num))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 2 = (a + 9) / 2 := ⟨_, Real.sq_sqrt (by linarith)⟩
  have h3 : ringHeight (1, r * Complex.I) = (a + 9) / 2 := by simp [ringHeight, hr]
  have h4 : (1, r * Complex.I) ∈ S := by
    refine ⟨⟨one_ne_zero, ?_⟩, by linarith, fun h4 => ?_⟩
    · show ringHeight _ < _
      linarith
    · rw [ringHole_eq_zero_iff hF (by linarith)] at h4
      have h5 : r = 0 := by simpa [mul_pow] using h4
      rw [h5] at hr
      linarith
  exact ⟨_, ⟨h4, by simp⟩, h4, by simp⟩

/-- On a circle near the boundary all three functions are the same constant. -/
private theorem ringHole_apply {F : RingHole}
    (hF : F = crossingRing ∨ F = smoothRing ∨ F = foldRing) {z : ℂ} (hz : ‖z‖ = 1) :
    F (z, 5 / 2) = 25 / 4 := by
  have h0 : ringBump (z, 5 / 2) = 0 := ringBump_eq_zero (by norm_num [ringHeight, hz])
  rcases hF with rfl | rfl | rfl
  · show crossingHole _ = _
    norm_num [crossingHole, h0, hz]
  · show smoothHole _ = _
    norm_num [smoothHole, h0, hz]
  · show foldHole _ = _
    norm_num [foldHole, h0, hz]

/-- **The first label along the ring**: if the holes of two cylinders are the same near the boundary
of a ring, then the degrees of their coverings along the ring agree modulo two. -/
theorem HoledCylinder.IsRing.exists_root {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {F G : ℝ × C → ℂ}
    {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
    {hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region} {f g : RingHole}
    (hf : f = crossingRing ∨ f = smoothRing ∨ f = foldRing)
    (hg : g = crossingRing ∨ g = smoothRing ∨ g = foldRing) (h : (C.withHole F hF).IsRing κ f)
    (h' : (C.withHole G hG).IsRing κ g)
    (he : (C.withHole F hF).IsEqualOff G (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}))
    {r : ℂ × ℂ → ℂ} {m : ℕ} (hr : ContinuousOn r (ring 3 ∩ {q | g q ≠ 0}))
    (hrm : ∀ q ∈ ring 3, g q ≠ 0 → C.left (κ q).2 * G (κ q) = r q ^ 2 * (q.1 ^ m * g q)) :
    ∃ s : ℂ × ℂ → ℂ, ContinuousOn s (ring 3 ∩ {q | f q ≠ 0}) ∧
      ∀ q ∈ ring 3, f q ≠ 0 → C.left (κ q).2 * F (κ q) = s q ^ 2 * (q.1 ^ m * f q) := by
  obtain ⟨s, m', hs, hsm⟩ := h.exists_left
  obtain ⟨ρ, hρ, hρF⟩ := he.exists_root
  let q (t : ℝ) : ℂ × ℂ := (Complex.exp (t * Complex.I), 5 / 2)
  have hq : Continuous q := by fun_prop
  have hq1 (t : ℝ) : ‖(q t).1‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hqh (t : ℝ) : ringHeight (q t) = 25 / 4 := by
    rw [ringHeight, hq1]
    norm_num [q]
  have hqr (t : ℝ) : q t ∈ ring 3 := ⟨Complex.exp_ne_zero _, (hqh t).trans_lt (by norm_num)⟩
  have hqf (t : ℝ) : f (q t) = 25 / 4 := ringHole_apply hf (hq1 t)
  have hqg (t : ℝ) : g (q t) = 25 / 4 := ringHole_apply hg (hq1 t)
  have hqp (t : ℝ) : κ (q t) ∈ (C.withHole F hF).part ∧
      κ (q t) ∉ κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2} := by
    refine ⟨⟨h.mapsTo (hqr t), fun h1 => ?_⟩, ?_⟩
    · rw [h.hole_eq_zero (hqr t), hqf] at h1
      norm_num at h1
    · rintro ⟨p, ⟨hp, hp'⟩, hpq⟩
      rw [h.injOn ⟨hp, hp'.trans_lt (by norm_num)⟩ (hqr t) hpq, hqh] at hp'
      norm_num at hp'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (m : ℤ) - m' = 2 * n := by
    have h1 (t : ℝ) : (ρ (κ (q t)) * s (q t)) ^ 2 * (q t).1 ^ m' = r (q t) ^ 2 * (q t).1 ^ m := by
      have h1 : C.left (κ (q t)).2 * F (κ (q t)) = _ := hsm _ (hqr t) (by
        rw [hqf]
        norm_num)
      have h2 := hrm _ (hqr t) (by
        rw [hqg]
        norm_num)
      have h3 : G (κ (q t)) = ρ (κ (q t)) ^ 2 * F (κ (q t)) := hρF _ (hqp t)
      rw [hqf] at h1
      rw [hqg, h3] at h2
      linear_combination (4 / 25) * (h2 - ρ (κ (q t)) ^ 2 * h1)
    have h2 (t : ℝ) : r (q t) ≠ 0 := fun h2 => by
      have h3 := hrm _ (hqr t) (by
        rw [hqg]
        norm_num)
      rw [h2, zero_pow two_ne_zero, zero_mul] at h3
      have h4 := (h'.hole_eq_zero (hqr t)).1 ((mul_eq_zero.1 h3).resolve_left (C.left_ne_zero _))
      rw [hqg] at h4
      norm_num at h4
    let v (t : ℝ) : ℂ := ρ (κ (q t)) * s (q t) / r (q t)
    let w (t : ℝ) : ℂ := Complex.exp ((m - m') / 2 * t * Complex.I)
    have h3 := isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := v) (g := w) (.div (.mul
      (hρ.comp (h.contMDiffOn.continuousOn.comp hq.continuousOn fun t _ => hqr t) fun t _ => hqp t)
      (hs.comp hq.continuousOn fun t _ => ⟨hqr t, by
        rw [mem_ofPred, hqf]
        norm_num⟩)) (hr.comp hq.continuousOn fun t _ => ⟨hqr t, by
        rw [mem_ofPred, hqg]
        norm_num⟩) fun t _ => h2 t) (by fun_prop) (fun t _ => ?_) fun _ => Complex.exp_ne_zero _
    · have h4 : q (2 * Real.pi) = q 0 := by simp [q]
      have h5 : v (2 * Real.pi) = v 0 := by simp only [v, h4]
      have h6 : w (2 * Real.pi) = w 0 := by
        rcases h3 with h3 | h3
        · rw [← h3 (mem_univ _), h5, h3 (mem_univ _)]
        · have h6 := (h3 (mem_univ (2 * Real.pi))).symm.trans (h5.trans (h3 (mem_univ 0)))
          exact neg_injective h6
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h6.trans (by simp [w]))
      refine ⟨n, ?_⟩
      have h7 : (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
      have h8 : (m - m' : ℂ) = 2 * n := mul_right_cancel₀ h7 (by
        push_cast at hn
        linear_combination hn)
      exact_mod_cast h8
    · have h4 : w t ^ 2 * (q t).1 ^ m' = (q t).1 ^ m := by
        simp only [w, q, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      refine mul_right_cancel₀ (pow_ne_zero m' (hqr t).1) ?_
      show (ρ (κ (q t)) * s (q t) / r (q t)) ^ 2 * _ = w t ^ 2 * _
      rw [h4, div_pow, div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 (h2 t))]
  have h1 : ∀ z : ℂ, z ≠ 0 → z ^ m' = (z ^ (-n)) ^ 2 * z ^ m := fun z hz => by
    rw [← zpow_natCast z m', ← zpow_natCast z m, ← zpow_natCast (z ^ (-n)) 2, ← zpow_mul,
      ← zpow_add₀ hz]
    congr 1
    push_cast
    linarith
  refine ⟨fun q => s q * q.1 ^ (-n), hs.mul ?_, fun q hq hfq => ?_⟩
  · exact continuousOn_fst.zpow₀ _ fun q hq => .inl hq.1.1
  · refine (hsm q hq hfq).trans ?_
    rw [h1 _ hq.1]
    ring

end FurtherProofs.PropertyP
