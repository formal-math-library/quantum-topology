/-
Links of Euclidean 3-space with few maxima of the height, and their Morse positions.
-/
import Canon.Knot.Morse
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Few maxima and Morse position

A link of `ℝ³` on which the height has finitely many maxima is isotopic to a Morse link with no more
of them.  Between two consecutive maxima the height falls and rises again, so a function that does
the same, with non-degenerate critical points, may be added to it in any small multiple.

## Main results

* `NondegenerateCritical.exists_forall_add_mul_nondegenerate`: the function to be added.
* `Knot.Link.exists_isotopicB_isMorse_encard_le`: the Morse link.
-/

open Real Set
open scoped ContDiff Manifold

namespace NondegenerateCritical

variable {h : ℝ → ℝ}

/-- Between two parameters without local maxima in between, a continuous function stays below the
larger of the two end values. -/
theorem lt_max_of_forall_not_isLocalMax (hh : Continuous h) {r s u : ℝ} (hrs : r < s) (hsu : s < u)
    (hno : ∀ x ∈ Ioo r u, ¬ IsLocalMax h x) : h s < max (h r) (h u) := by
  by_contra hle
  rw [not_lt, max_le_iff] at hle
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hrs.trans hsu).le)
    hh.continuousOn
  obtain ⟨y, hy, hym⟩ : ∃ y ∈ Ioo r u, ∀ z ∈ Icc r u, h z ≤ h y := by
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · exact ⟨s, ⟨hrs, hsu⟩, fun z hz => (hmax hz).trans hle.1⟩
    rcases eq_or_lt_of_le hx.2 with rfl | h2
    · exact ⟨s, ⟨hrs, hsu⟩, fun z hz => (hmax hz).trans hle.2⟩
    · exact ⟨x, ⟨h1, h2⟩, fun z hz => hmax hz⟩
  exact hno y hy (Filter.eventually_of_mem (Icc_mem_nhds hy.1 hy.2) hym)

/-- Between two consecutive local maxima a continuous function falls to a minimum and rises
again. -/
theorem exists_antitoneOn_monotoneOn (hh : Continuous h) {a c : ℝ} (hac : a < c)
    (ha : IsLocalMax h a) (hc : IsLocalMax h c) (hno : ∀ x ∈ Ioo a c, ¬ IsLocalMax h x) :
    ∃ b ∈ Ioo a c, AntitoneOn h (Icc a b) ∧ MonotoneOn h (Icc b c) := by
  obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hac.le)
    (hh.continuousOn (s := Icc a c))
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨u, hu, hau⟩ := (Filter.Eventually.and (ha.filter_mono nhdsWithin_le_nhds)
      (Ioo_mem_nhdsGT hac)).exists
    have hs := lt_max_of_forall_not_isLocalMax hh (left_lt_add_div_two.2 hau.1)
      (add_div_two_lt_right.2 hau.1) fun x hx => hno x ⟨hx.1, hx.2.trans hau.2⟩
    rw [max_eq_left hu] at hs
    exact absurd (hmin ⟨(left_lt_add_div_two.2 hau.1).le,
      ((add_div_two_lt_right.2 hau.1).trans hau.2).le⟩) (not_le.2 hs)
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨u, hu, hau⟩ := (Filter.Eventually.and (hc.filter_mono nhdsWithin_le_nhds)
      (Ioo_mem_nhdsLT hac)).exists
    have hs := lt_max_of_forall_not_isLocalMax hh (left_lt_add_div_two.2 hau.2)
      (add_div_two_lt_right.2 hau.2) fun x hx => hno x ⟨hau.1.trans hx.1, hx.2⟩
    rw [max_eq_right hu] at hs
    exact absurd (hmin ⟨(hau.1.trans (left_lt_add_div_two.2 hau.2)).le,
      (add_div_two_lt_right.2 hau.2).le⟩) (not_le.2 hs)
  have hb' : b ∈ Ioo a c := ⟨lt_of_le_of_ne hb.1 hab, lt_of_le_of_ne hb.2 hbc⟩
  refine ⟨b, hb', fun s hs t ht hst => ?_, fun s hs t ht hst => ?_⟩
  · rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · exact hmin ⟨hs.1, hs.2.trans hb.2⟩
    have h1 := lt_max_of_forall_not_isLocalMax hh hst htb fun x hx =>
      hno x ⟨hs.1.trans_lt hx.1, hx.2.trans hb'.2⟩
    rcases lt_max_iff.1 h1 with h2 | h2
    · exact h2.le
    · exact absurd (hmin ⟨ht.1, ht.2.trans hb.2⟩) (not_le.2 h2)
  · rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    rcases eq_or_lt_of_le hs.1 with rfl | hbs
    · exact hmin ⟨hb.1.trans ht.1, ht.2⟩
    have h1 := lt_max_of_forall_not_isLocalMax hh hbs hst fun x hx =>
      hno x ⟨hb'.1.trans hx.1, hx.2.trans_le ht.2⟩
    rcases lt_max_iff.1 h1 with h2 | h2
    · exact absurd (hmin ⟨hb.1.trans hs.1, hs.2⟩) (not_le.2 h2)
    · exact h2.le

/-- A smooth periodic function with both signs has integral zero after multiplication with a
positive smooth periodic function. -/
theorem exists_pos_integral_mul_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) {s t : ℝ} (hs : 0 < f s) (ht : f t < 0) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ Function.Periodic w T ∧ (∀ x, 0 < w x) ∧
      ∫ x in (0 : ℝ)..T, f x * w x = 0 := by
  have hρ : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Periodic g T → ∀ x, 0 < g x →
      0 < ∫ x in (0 : ℝ)..T, g x * expNegInvGlue (g x) := fun g hg hgp x hx => by
    obtain ⟨y, hy, hxy⟩ := hgp.exists_mem_Ico₀ hT x
    have hc : Continuous fun x => expNegInvGlue (g x) :=
      expNegInvGlue.contDiff (n := 0).continuous.comp hg.continuous
    refine intervalIntegral.integral_pos hT (hg.continuous.mul hc).continuousOn
      (fun z _ => ?_) ⟨y, ⟨hy.1, hy.2.le⟩, ?_⟩
    · rcases le_total (g z) 0 with h0 | h0
      · simp [expNegInvGlue.zero_of_nonpos h0]
      · exact mul_nonneg h0 (expNegInvGlue.nonneg _)
    · rw [← hxy]
      exact mul_pos hx (expNegInvGlue.pos_of_pos hx)
  -- the case of a nonpositive integral
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Periodic g T → (∃ x, 0 < g x) →
      ∫ x in (0 : ℝ)..T, g x ≤ 0 → ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ Function.Periodic w T ∧
        (∀ x, 0 < w x) ∧ ∫ x in (0 : ℝ)..T, g x * w x = 0 := by
    rintro g hg hgp ⟨x, hx⟩ hI
    have hK := hρ g hg hgp x hx
    set K := ∫ x in (0 : ℝ)..T, g x * expNegInvGlue (g x) with hKdef
    have hc : ContDiff ℝ ∞ fun x => expNegInvGlue (g x) := expNegInvGlue.contDiff.comp hg
    refine ⟨fun x => 1 + -(∫ x in (0 : ℝ)..T, g x) / K * expNegInvGlue (g x),
      contDiff_const.add (contDiff_const.mul hc), fun x => by simp only [hgp x],
      fun x => add_pos_of_pos_of_nonneg one_pos (mul_nonneg
        (div_nonneg (neg_nonneg.2 hI) hK.le) (expNegInvGlue.nonneg _)), ?_⟩
    have e : ∀ x, g x * (1 + -(∫ x in (0 : ℝ)..T, g x) / K * expNegInvGlue (g x)) =
        g x + -(∫ x in (0 : ℝ)..T, g x) / K * (g x * expNegInvGlue (g x)) := fun x => by ring
    have hi : IntervalIntegrable (fun x => -(∫ x in (0 : ℝ)..T, g x) / K *
        (g x * expNegInvGlue (g x))) MeasureTheory.volume 0 T :=
      (continuous_const.mul (hg.continuous.mul hc.continuous)).intervalIntegrable _ _
    simp_rw [e]
    rw [intervalIntegral.integral_add (hg.continuous.intervalIntegrable _ _) hi,
      intervalIntegral.integral_const_mul, ← hKdef, div_mul_cancel₀ _ hK.ne', add_neg_cancel]
  rcases le_total (∫ x in (0 : ℝ)..T, f x) 0 with hI | hI
  · exact key f hf hp ⟨s, hs⟩ hI
  · obtain ⟨w, hw, hwp, hw0, hi⟩ := key (fun x => -f x) hf.neg (fun x => by simp only [hp x])
      ⟨t, neg_pos.2 ht⟩ (by rw [intervalIntegral.integral_neg]; exact neg_nonpos.2 hI)
    refine ⟨w, hw, hwp, hw0, ?_⟩
    simp only [neg_mul, intervalIntegral.integral_neg, neg_eq_zero] at hi
    exact hi

/-- Local maxima of a periodic function are periodic. -/
theorem isLocalMax_add_iff {T : ℝ} (hp : Function.Periodic h T) (t : ℝ) :
    IsLocalMax h (t + T) ↔ IsLocalMax h t := by
  rw [IsLocalMax, IsMaxFilter, ← map_add_right_nhds, Filter.eventually_map]
  simp only [hp _]
  rfl

/-- After a local maximum of a periodic function with finitely many local maxima per period comes a
next one. -/
theorem exists_next_isLocalMax {T : ℝ} (hT : 0 < T) (hp : Function.Periodic h T)
    (hfin : {t ∈ Ico 0 T | IsLocalMax h t}.Finite) {a : ℝ} (ha : a ∈ Ico 0 T)
    (hmax : IsLocalMax h a) :
    ∃ c ∈ Ioc a (a + T), IsLocalMax h c ∧ ∀ x ∈ Ioo a c, ¬ IsLocalMax h x := by
  have hS : {t ∈ Ioc a (a + T) | IsLocalMax h t}.Finite := by
    refine (hfin.union (hfin.image (· + T))).subset fun t ht => ?_
    rcases lt_or_ge t T with h1 | h1
    · exact Or.inl ⟨⟨ha.1.trans ht.1.1.le, h1⟩, ht.2⟩
    · refine Or.inr ⟨t - T, ⟨⟨sub_nonneg.2 h1, by linarith [ht.1.2, ha.2]⟩, ?_⟩, sub_add_cancel _ _⟩
      rw [← isLocalMax_add_iff hp, sub_add_cancel]
      exact ht.2
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image _ id hS
    ⟨a + T, ⟨lt_add_of_pos_right a hT, le_rfl⟩, (isLocalMax_add_iff hp a).2 hmax⟩
  exact ⟨c, hc.1, hc.2, fun x hx hx' => absurd (hmin x ⟨⟨hx.1, hx.2.le.trans hc.1.2⟩, hx'⟩)
    (not_le.2 hx.2)⟩

/-- A function of period `2π` that is negative on the arc from `a` to `b` and positive on the rest
of the circle. -/
noncomputable def arcSign (a b t : ℝ) : ℝ := sin ((t - a) / 2) * sin ((t - b) / 2)

/-- The function `arcSign a b` has period `2π`. -/
theorem periodic_arcSign (a b : ℝ) : Function.Periodic (arcSign a b) (2 * π) := fun t => by
  have e : ∀ x, sin ((t + 2 * π - x) / 2) = -sin ((t - x) / 2) := fun x => by
    rw [← sin_add_pi]
    ring_nf
  rw [arcSign, arcSign, e, e, neg_mul_neg]

/-- The function `arcSign a b` is smooth. -/
theorem contDiff_arcSign (a b : ℝ) : ContDiff ℝ ∞ (arcSign a b) :=
  (contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)).mul
    (contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2))

/-- The derivative of `arcSign a b`. -/
theorem hasDerivAt_arcSign (a b t : ℝ) :
    HasDerivAt (arcSign a b) (cos ((t - a) / 2) * (1 / 2) * sin ((t - b) / 2) +
      sin ((t - a) / 2) * (cos ((t - b) / 2) * (1 / 2))) t :=
  (((hasDerivAt_id t).sub_const a).div_const 2).sin.mul
    (((hasDerivAt_id t).sub_const b).div_const 2).sin

/-- The function `arcSign a b` is negative between `a` and `b`. -/
theorem arcSign_neg {a b t : ℝ} (h1 : a < t) (h2 : t < b) (h3 : b < a + 2 * π) :
    arcSign a b t < 0 :=
  mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- The function `arcSign a b` is positive after `b`. -/
theorem arcSign_pos {a b t : ℝ} (h1 : a < b) (h2 : b < t) (h3 : t < a + 2 * π) :
    0 < arcSign a b t :=
  mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- The function `arcSign a b` is positive before `a`. -/
theorem arcSign_pos' {a b t : ℝ} (h1 : a < b) (h2 : t < a) (h3 : b < t + 2 * π) :
    0 < arcSign a b t :=
  mul_pos_of_neg_of_neg (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
    (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- A smooth function of period `2π` with finitely many local maxima per period gets only
non-degenerate critical points, and no other local maxima, by adding any positive multiple of one
smooth function. -/
theorem exists_forall_add_mul_nondegenerate (hh : ContDiff ℝ ∞ h)
    (hp : Function.Periodic h (2 * π)) (hfin : {t ∈ Ico 0 (2 * π) | IsLocalMax h t}.Finite) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * π) ∧ ∀ ε > 0,
      (∀ t, deriv (fun t => h t + ε * φ t) t = 0 →
        deriv (deriv fun t => h t + ε * φ t) t ≠ 0) ∧
      ∀ t, IsLocalMax (fun t => h t + ε * φ t) t → IsLocalMax h t := by
  have hT : (0 : ℝ) < 2 * π := two_pi_pos
  have h1 : ∀ a, ∃ b c, a ∈ {t ∈ Ico 0 (2 * π) | IsLocalMax h t} → a < b ∧ b < c ∧
      c ≤ a + 2 * π ∧ IsLocalMax h c ∧ (∀ x ∈ Ioo a c, ¬ IsLocalMax h x) ∧
      AntitoneOn h (Icc a b) ∧ MonotoneOn h (Icc b c) := fun a => by
    by_cases ha : a ∈ {t ∈ Ico 0 (2 * π) | IsLocalMax h t}
    · obtain ⟨c, hc, hcm, hno⟩ := exists_next_isLocalMax hT hp hfin ha.1 ha.2
      obtain ⟨b, hb, hb1, hb2⟩ := exists_antitoneOn_monotoneOn hh.continuous hc.1 ha.2 hcm hno
      exact ⟨b, c, fun _ => ⟨hb.1, hb.2, hc.2, hcm, hno, hb1, hb2⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' ha⟩
  choose b c hbc using h1
  let M := hfin.toFinset
  have hM : ∀ a ∈ M, a ∈ {t ∈ Ico 0 (2 * π) | IsLocalMax h t} := fun a ha =>
    hfin.mem_toFinset.1 ha
  let ψ : ℝ → ℝ := fun t => ∏ a ∈ M, arcSign a (b a) t
  have hψ : ContDiff ℝ ∞ ψ := contDiff_prod fun a _ => contDiff_arcSign a (b a)
  have hψp : Function.Periodic ψ (2 * π) := fun t =>
    Finset.prod_congr rfl fun a _ => periodic_arcSign a (b a) t
  -- the other factors are positive between two consecutive local maxima
  have hrest : ∀ a ∈ M, ∀ u ∈ Ico a (c a), 0 < ∏ x ∈ M.erase a, arcSign x (b x) u := by
    intro a ha u hu
    refine Finset.prod_pos fun x hx => ?_
    obtain ⟨hxa, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨⟨a0, a1⟩, a2⟩ := hM a ha
    obtain ⟨⟨x0, x1⟩, x2⟩ := hM x hx
    obtain ⟨p1, p2, p3, p4, p5, -, -⟩ := hbc a (hM a ha)
    obtain ⟨q1, q2, q3, q4, q5, -, -⟩ := hbc x (hM x hx)
    rcases lt_or_gt_of_ne hxa with h2 | h2
    · have h3 : c x ≤ a := not_lt.1 fun h' => q5 a ⟨h2, h'⟩ a2
      have h4 : c a ≤ x + 2 * π := not_lt.1 fun h' =>
        p5 (x + 2 * π) ⟨by linarith, h'⟩ ((isLocalMax_add_iff hp x).2 x2)
      exact arcSign_pos q1 (by linarith [hu.1]) (by linarith [hu.2])
    · have h3 : c a ≤ x := not_lt.1 fun h' => p5 x ⟨h2, h'⟩ x2
      have h4 : c x ≤ a + 2 * π := not_lt.1 fun h' =>
        q5 (a + 2 * π) ⟨by linarith, h'⟩ ((isLocalMax_add_iff hp a).2 a2)
      exact arcSign_pos' q1 (by linarith [hu.2]) (by linarith [hu.1])
  have hψ_eq : ∀ a ∈ M, ∀ u, ψ u = arcSign a (b a) u * ∏ x ∈ M.erase a, arcSign x (b x) u :=
    fun a ha u => (Finset.mul_prod_erase M _ ha).symm
  -- every parameter lies between two consecutive local maxima, up to periods
  have hcover : ∀ t, ∃ a ∈ M, ∃ n : ℤ, t - n * (2 * π) ∈ Ico a (c a) := by
    intro t
    obtain ⟨m, hm, hmm⟩ := exists_forall_le_of_periodic hh.continuous hT hp 0
    rw [zero_add] at hm
    have hne : M.Nonempty := ⟨m, hfin.mem_toFinset.2 ⟨hm, Filter.Eventually.of_forall hmm⟩⟩
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
    rw [zero_add, zsmul_eq_mul] at hn
    by_cases hlow : (M.filter (· ≤ t - n * (2 * π))).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ id hlow
      obtain ⟨haM, hat⟩ := Finset.mem_filter.1 ha
      obtain ⟨p1, p2, -, p4, -⟩ := hbc a (hM a haM)
      refine ⟨a, haM, n, hat, not_le.1 fun h' => ?_⟩
      exact absurd (hmax (c a) (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2
        ⟨⟨(hM a haM).1.1.trans (p1.trans p2).le, h'.trans_lt hn.2⟩, p4⟩, h'⟩))
        (not_le.2 (p1.trans p2))
    · obtain ⟨a, haM, hmax⟩ := Finset.exists_max_image M id hne
      obtain ⟨p1, p2, -, p4, -⟩ := hbc a (hM a haM)
      have e : t - ((n - 1 : ℤ) : ℝ) * (2 * π) = t - n * (2 * π) + 2 * π := by push_cast; ring
      refine ⟨a, haM, n - 1, ?_⟩
      rw [e]
      refine ⟨by linarith [(hM a haM).1.2, hn.1], not_le.1 fun h' => ?_⟩
      rcases lt_or_ge (c a) (2 * π) with h2 | h2
      · exact absurd (hmax (c a) (hfin.mem_toFinset.2
          ⟨⟨(hM a haM).1.1.trans (p1.trans p2).le, h2⟩, p4⟩)) (not_le.2 (p1.trans p2))
      · refine hlow ⟨c a - 2 * π, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2
          ⟨⟨sub_nonneg.2 h2, by linarith [hn.2]⟩, ?_⟩, by linarith⟩⟩
        rw [← isLocalMax_add_iff hp, sub_add_cancel]
        exact p4
  have hneg : ∀ a ∈ M, ∀ u ∈ Ioo a (b a), ψ u < 0 := fun a ha u hu => by
    obtain ⟨p1, p2, p3, -⟩ := hbc a (hM a ha)
    rw [hψ_eq a ha]
    exact mul_neg_of_neg_of_pos (arcSign_neg hu.1 hu.2 (by linarith))
      (hrest a ha u ⟨hu.1.le, hu.2.trans p2⟩)
  have hpos : ∀ a ∈ M, ∀ u ∈ Ioo (b a) (c a), 0 < ψ u := fun a ha u hu => by
    obtain ⟨p1, p2, p3, -⟩ := hbc a (hM a ha)
    rw [hψ_eq a ha]
    exact mul_pos (arcSign_pos p1 hu.1 (by linarith [hu.2]))
      (hrest a ha u ⟨(p1.trans hu.1).le, hu.2⟩)
  obtain ⟨a₀, ha₀, -⟩ := hcover 0
  obtain ⟨p1, p2, -⟩ := hbc a₀ (hM a₀ ha₀)
  obtain ⟨w, hw, hwp, hw0, hint⟩ := exists_pos_integral_mul_eq_zero hψ hT hψp
    (hpos a₀ ha₀ _ ⟨left_lt_add_div_two.2 p2, add_div_two_lt_right.2 p2⟩)
    (hneg a₀ ha₀ _ ⟨left_lt_add_div_two.2 p1, add_div_two_lt_right.2 p1⟩)
  have hψw : ContDiff ℝ ∞ fun x => ψ x * w x := hψ.mul hw
  have hφ' : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, ψ x * w x) (ψ t * w t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hψw.continuous.intervalIntegrable _ _)
      (hψw.continuous.stronglyMeasurableAtFilter _ _) hψw.continuous.continuousAt
  set φ : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, ψ x * w x with hφdef
  have hφd : deriv φ = fun t => ψ t * w t := funext fun t => (hφ' t).deriv
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hφ' t).differentiableAt, hφd ▸ hψw⟩
  have hφp : Function.Periodic φ (2 * π) := fun t => by
    have hpw : Function.Periodic (fun x => ψ x * w x) (2 * π) := fun x => by
      simp only [hψp x, hwp x]
    rw [hφdef]
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      (hψw.continuous.intervalIntegrable _ _) (hψw.continuous.intervalIntegrable _ _),
      hpw.intervalIntegral_add_eq t 0, zero_add, hint, add_zero]
  refine ⟨φ, hφ, hφp, fun ε hε => ?_⟩
  have hH : ContDiff ℝ ∞ fun t => h t + ε * φ t := hh.add (contDiff_const.mul hφ)
  set H : ℝ → ℝ := fun t => h t + ε * φ t with hHdef
  have hHp : Function.Periodic H (2 * π) := fun t => by simp only [hHdef, hp t, hφp t]
  have hd : deriv H = fun t => deriv h t + ε * (ψ t * w t) := funext fun t =>
    ((hh.differentiable (by simp) t).hasDerivAt.add ((hφ' t).const_mul ε)).deriv
  have hdd : ∀ t, deriv (deriv H) t = deriv (deriv h) t + ε * deriv (fun x => ψ x * w x) t :=
    fun t => by
      rw [hd]
      exact ((differentiable_deriv (hh.of_le ENat.LEInfty.out) t).hasDerivAt.add
        ((hψw.differentiable (by simp) t).hasDerivAt.const_mul ε)).deriv
  -- the second derivative at a zero of `ψ`
  have hz : ∀ a ∈ M, ∀ u, arcSign a (b a) u = 0 → deriv (fun x => ψ x * w x) u =
      deriv (arcSign a (b a)) u * ((∏ x ∈ M.erase a, arcSign x (b x) u) * w u) := by
    intro a ha u h0
    have e : (fun x => ψ x * w x) = fun x => arcSign a (b a) x *
        ((∏ y ∈ M.erase a, arcSign y (b y) x) * w x) := funext fun x => by
      rw [hψ_eq a ha, mul_assoc]
    have hr : ContDiff ℝ ∞ fun x => (∏ y ∈ M.erase a, arcSign y (b y) x) * w x :=
      (contDiff_prod fun y _ => contDiff_arcSign y (b y)).mul hw
    rw [e, deriv_fun_mul ((contDiff_arcSign a (b a)).differentiable (by simp) u)
      (hr.differentiable (by simp) u), h0, zero_mul, add_zero]
  have key : ∀ t, (IsLocalMax h t ∧ deriv (deriv H) t < 0) ∨ deriv H t ≠ 0 ∨
      0 < deriv (deriv H) t := by
    intro t
    obtain ⟨a, ha, n, hu⟩ := hcover t
    have e1 : deriv H t = deriv H (t - n * (2 * π)) := ((periodic_deriv hHp).sub_int_mul_eq n).symm
    have e2 : deriv (deriv H) t = deriv (deriv H) (t - n * (2 * π)) :=
      ((periodic_deriv (periodic_deriv hHp)).sub_int_mul_eq n).symm
    have e3 : IsLocalMax h t ↔ IsLocalMax h (t - n * (2 * π)) := by
      rw [← isLocalMax_add_iff (hp.int_mul n) (t - n * (2 * π)), sub_add_cancel]
    rw [e1, e2, e3]
    generalize t - n * (2 * π) = u at hu
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hbc a (hM a ha)
    have hr := mul_pos (hrest a ha u hu) (hw0 u)
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · refine Or.inl ⟨(hM a ha).2, ?_⟩
      rw [hdd, hz a ha a (by simp [arcSign]), (hasDerivAt_arcSign a (b a) a).deriv]
      have h2 := deriv_deriv_nonpos_of_isLocalMax (hh.of_le ENat.LEInfty.out) (hM a ha).2
      have h3 : sin ((a - b a) / 2) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      simp only [sub_self, zero_div, cos_zero, sin_zero, zero_mul, add_zero, one_mul]
      exact add_neg_of_nonpos_of_neg h2 (mul_neg_of_pos_of_neg hε
        (mul_neg_of_neg_of_pos (by linarith) hr))
    rcases lt_trichotomy u (b a) with h2 | rfl | h2
    · refine Or.inr (Or.inl (ne_of_lt ?_))
      have h3 := q6.derivWithin_nonpos (x := u)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds h1 h2)] at h3
      rw [hd]
      exact add_neg_of_nonpos_of_neg h3 (mul_neg_of_pos_of_neg hε
        (mul_neg_of_neg_of_pos (hneg a ha u ⟨h1, h2⟩) (hw0 u)))
    · refine Or.inr (Or.inr ?_)
      rw [hdd, hz a ha (b a) (by simp [arcSign]), (hasDerivAt_arcSign a (b a) (b a)).deriv]
      have h2 := deriv_deriv_nonneg_of_isLocalMin (hh.of_le ENat.LEInfty.out)
        (isLocalMin_of_anti_mono q1 q2 (q6.mono Ioc_subset_Icc_self) (q7.mono Ico_subset_Icc_self))
      have h3 : 0 < sin ((b a - a) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      simp only [sub_self, zero_div, cos_zero, sin_zero, mul_zero, zero_add, one_mul]
      exact add_pos_of_nonneg_of_pos h2 (mul_pos hε (mul_pos (by linarith) hr))
    · refine Or.inr (Or.inl (ne_of_gt ?_))
      have h3 := q7.derivWithin_nonneg (x := u)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds h2 hu.2)] at h3
      rw [hd]
      exact add_pos_of_nonneg_of_pos h3 (mul_pos hε (mul_pos (hpos a ha u ⟨h2, hu.2⟩) (hw0 u)))
  refine ⟨fun t h0 => ?_, fun t ht => ?_⟩
  · rcases key t with h1 | h1 | h1
    · exact h1.2.ne
    · exact absurd h0 h1
    · exact h1.ne'
  · rcases key t with h1 | h1 | h1
    · exact h1.1
    · exact absurd ht.deriv_eq_zero h1
    · exact absurd (deriv_deriv_nonpos_of_isLocalMax (hH.of_le ENat.LEInfty.out) ht)
        (not_le.2 h1)

end NondegenerateCritical

namespace Knot.Link

open Perturbation

variable {n : ℕ}

/-- A link in `ℝ³` with finitely many maxima of the height is isotopic to a Morse link with at most
as many. -/
theorem exists_isotopicB_isMorse_encard_le
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hfin : {p | ∃ i t, L i t = p ∧ IsLocalMax (L.height i) t}.Finite) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧
      {p | ∃ i t, L' i t = p ∧ IsLocalMax (L'.height i) t}.encard ≤
        {p | ∃ i t, L i t = p ∧ IsLocalMax (L.height i) t}.encard := by
  have hT : (0 : ℝ) < 2 * π := two_pi_pos
  have hh : ∀ i, ContDiff ℝ ∞ (L.height i) := fun i => contDiff_euclidean.1 (L.contDiff i) 2
  have hp : ∀ i, Function.Periodic (L.height i) (2 * π) := fun i t =>
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (L.periodic i t)
  have hmax : ∀ i, {t ∈ Ico 0 (2 * π) | IsLocalMax (L.height i) t}.Finite := fun i =>
    Set.Finite.of_finite_image (hfin.subset (image_subset_iff.2 fun t ht => ⟨i, t, rfl, ht.2⟩))
      fun s hs t ht hst => by
        obtain ⟨-, k, hk⟩ := L.injective hst
        have hk0 : k = 0 := by
          have h1 : |(k : ℝ) * (2 * π)| < 2 * π := by
            rw [← hk, abs_lt]
            constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
          rw [abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT] at h1
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        rw [hk0, Int.cast_zero, zero_mul] at hk
        exact sub_eq_zero.1 hk
  choose φ hφ hφp hφm using fun i =>
    NondegenerateCritical.exists_forall_add_mul_nondegenerate (hh i) (hp i) (hmax i)
  have hb : ∀ i, ∃ B, ∀ t, |φ i t| ≤ B ∧ |deriv (φ i) t| ≤ B := fun i => by
    obtain ⟨s, -, hs⟩ := NondegenerateCritical.exists_forall_le_of_periodic
      (hφ i).continuous.abs hT (fun t => by simp only [hφp i t]) 0
    obtain ⟨r, -, hr⟩ := NondegenerateCritical.exists_forall_le_of_periodic
      ((hφ i).continuous_deriv (by simp)).abs hT
      (fun t => by simp only [periodic_deriv (hφp i) t]) 0
    exact ⟨_, fun t => ⟨(hs t).trans (le_max_left _ _), (hr t).trans (le_max_right _ _)⟩⟩
  choose B hB using hb
  have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hB i 0).1
  obtain ⟨ε, hε, hpert⟩ := L.exists_pos_forall_isotopic_add
  have hs : 0 < 1 + ∑ i, B i :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hB0 i)
  have hδ : 0 < ε / (1 + ∑ i, B i) := div_pos hε hs
  set δ := ε / (1 + ∑ i, B i) with hδdef
  have hle : ∀ i x, |x| ≤ B i → |δ * x| ≤ ε := fun i x hx => by
    rw [abs_mul, abs_of_pos hδ, hδdef, div_mul_eq_mul_div, div_le_iff₀ hs]
    refine mul_le_mul_of_nonneg_left (hx.trans ?_) hε.le
    exact (Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨L', hL', hiso⟩ := hpert (fun i t => (δ * φ i t) • e)
    (fun i => (contDiff_const.mul (hφ i)).smul contDiff_const)
    (fun i t => by simp only [hφp i t])
    (fun i t => by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hle i _ (hB i t).1)
    (fun i t => by
      rw [((((hφ i).differentiable (by simp) t).hasDerivAt.const_mul δ).smul_const e).deriv,
        norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hle i _ (hB i t).2)
  have hheight : ∀ i, L'.height i = fun t => L.height i t + δ * φ i t := fun i => funext fun t => by
    show L' i t 2 = L i t 2 + δ * φ i t
    rw [hL' i t]
    simp [e]
  refine ⟨L', hiso, fun i t => ?_, ?_⟩
  · rw [hheight]
    exact (hφm i δ hδ).1 t
  · classical
    refine (Set.encard_le_encard fun p hp' => ?_).trans (Set.encard_image_le (fun p =>
      if h : ∃ x : Fin n × ℝ, L x.1 x.2 = p then L' h.choose.1 h.choose.2 else p) _)
    obtain ⟨i, t, rfl, ht⟩ := hp'
    rw [hheight] at ht
    refine ⟨L i t, ⟨i, t, rfl, (hφm i δ hδ).2 t ht⟩, ?_⟩
    have hx : ∃ x : Fin n × ℝ, L x.1 x.2 = L i t := ⟨(i, t), rfl⟩
    obtain ⟨h1, k, hk⟩ := L.injective hx.choose_spec
    simp only
    rw [dif_pos hx, h1, ← (L'.periodic i).int_mul k t, ← hk, add_sub_cancel]

end Knot.Link
