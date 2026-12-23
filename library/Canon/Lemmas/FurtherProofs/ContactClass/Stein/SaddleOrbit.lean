/-
Orbits near the critical points of a Lefschetz function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Saddle

/-!
# Orbits near the critical points

An orbit of a Lefschetz flow passes the bidisc about a critical point at most once, along a curve
on which the one coordinate is stretched and the other one shrinks.  An orbit of the domain comes
either from the zero fibre or from a critical point.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.eq_of_apply_saddlePoint_eq`: two points of a bidisc
  on one orbit.
* `FurtherProofs.ContactClass.LefschetzFlow.exists_norm_lt_or_exists_eq_saddlePoint`: where the
  orbits come from.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} (f : LefschetzFlow ρ c F C) {p : V} {x y x' y' : ℂ} {t : ℝ}

/-- The function `F` in a bidisc. -/
theorem apply_saddlePoint_eq (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) :
    F (saddlePoint (f.chart p) x y) = Real.exp (‖x‖ ^ 2 - ‖y‖ ^ 2) *
      (F p * Complex.exp ((2 * (conj x * y).re : ℝ) * Complex.I)) := by
  have h := f.mem_target p hp x y hx hy
  rw [f.apply_eq_exp p hp _ (saddlePoint_mem_source h), ContactClass.apply_saddlePoint h,
    saddle_mul, Complex.exp_add, Complex.ofReal_exp]
  ring

/-- The norm of `F` in a bidisc. -/
theorem norm_apply_saddlePoint (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) :
    ‖F (saddlePoint (f.chart p) x y)‖ = Real.exp (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖F p‖ := by
  rw [f.apply_saddlePoint_eq hp hx hy, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- The coordinates of a point of a bidisc are unique. -/
theorem saddlePoint_injective (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size)
    (hx' : ‖x'‖ < f.size) (hy' : ‖y'‖ < f.size)
    (h : saddlePoint (f.chart p) x y = saddlePoint (f.chart p) x' y') : x = x' ∧ y = y' := by
  have h1 := saddleCoord_saddlePoint (f.mem_target p hp x y hx hy)
  rw [h, saddleCoord_saddlePoint (f.mem_target p hp x' y' hx' hy')] at h1
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

omit [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] in
/-- A coordinate that is stretched beyond the radius of a disc is before the larger one of the
two, still within the disc. -/
theorem exists_exp_mul_norm {R : ℝ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) (h : R ≤ Real.exp t * ‖x‖) :
    ∃ s, 0 < s ∧ s < t ∧ Real.exp s * ‖x‖ < R ∧ Real.exp (-s) * ‖y‖ < Real.exp s * ‖x‖ := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have hx0 : 0 < ‖x‖ := pos_of_mul_pos_right (hR.trans_le h) (Real.exp_nonneg t)
  obtain ⟨r, hr, hrR⟩ := exists_between (max_lt hx hy)
  have hxr : ‖x‖ < r := (le_max_left _ _).trans_lt hr
  have hr0 : 0 < r := hx0.trans hxr
  have he : Real.exp (Real.log (r / ‖x‖)) * ‖x‖ = r := by
    rw [Real.exp_log (div_pos hr0 hx0), div_mul_cancel₀ _ hx0.ne']
  have hs : 0 < Real.log (r / ‖x‖) := Real.log_pos ((one_lt_div hx0).2 hxr)
  refine ⟨Real.log (r / ‖x‖), hs, ?_, he.trans_lt hrR, ?_⟩
  · rw [Real.log_lt_iff_lt_exp (div_pos hr0 hx0), div_lt_iff₀ hx0]
    exact hrR.trans_le h
  · rw [he]
    refine lt_of_le_of_lt ?_ ((le_max_right _ _).trans_lt hr)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs.le))

/-- Two points of a bidisc on one orbit are joined by the orbit within the bidisc. -/
theorem eq_of_apply_saddlePoint_eq (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C)
    (hp : p ∈ C) (hx : ‖x‖ < f.size) (hy : ‖y‖ < f.size) (hx' : ‖x'‖ < f.size)
    (hy' : ‖y'‖ < f.size) (h : f t (saddlePoint (f.chart p) x y) = saddlePoint (f.chart p) x' y') :
    x' = Real.exp t * x ∧ y' = Real.exp (-t) * y := by
  wlog ht : 0 ≤ t generalizing t x y x' y'
  · obtain ⟨h1, h2⟩ := this hx' hy' hx hy (t := -t) (by
      rw [← h, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero])
      (neg_nonneg.2 (not_le.1 ht).le)
    rw [h1, h2, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.exp_add, ← Real.exp_add]
    simp
  have hn : ∀ (s : ℝ) (z : ℂ), ‖(Real.exp s : ℂ) * z‖ = Real.exp s * ‖z‖ := fun s z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg s)]
  have hle : ∀ {s : ℝ} (z : ℂ), 0 ≤ s → Real.exp (-s) * ‖z‖ ≤ ‖z‖ := fun z hs =>
    mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
  have hcancel : ∀ (s : ℝ) (z : ℂ), (Real.exp s : ℂ) * (Real.exp (-s) * z) = z := fun s z => by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  -- the orbit of the first point forwards and the orbit of the second point backwards
  have hfwd : ∀ s, 0 ≤ s → Real.exp s * ‖x‖ < f.size →
      f s (saddlePoint (f.chart p) x y) =
        saddlePoint (f.chart p) (Real.exp s * x) (Real.exp (-s) * y) := fun s hs h1 =>
    f.apply_saddlePoint p hp x y s hx hy h1 ((hle y hs).trans_lt hy)
  have hbwd : ∀ s, 0 ≤ s → Real.exp s * ‖y'‖ < f.size →
      f (-s) (saddlePoint (f.chart p) x' y') =
        saddlePoint (f.chart p) (Real.exp (-s) * x') (Real.exp s * y') := fun s hs h1 => by
    have := f.apply_saddlePoint p hp x' y' (-s) hx' hy' ((hle x' hs).trans_lt hx')
      (by rwa [neg_neg])
    rwa [neg_neg] at this
  -- a common point of the two pieces
  have key : ∀ s s', 0 ≤ s → 0 ≤ s' → s + s' = t → Real.exp s * ‖x‖ < f.size →
      Real.exp s' * ‖y'‖ < f.size → x' = Real.exp t * x ∧ y' = Real.exp (-t) * y := by
    intro s s' hs hs' hst h1 h2
    obtain ⟨h3, h4⟩ := f.saddlePoint_injective hp (by rwa [hn])
      (by rw [hn]; exact (hle y hs).trans_lt hy) (by rw [hn]; exact (hle x' hs').trans_lt hx')
      (by rwa [hn]) (show saddlePoint (f.chart p) (Real.exp s * x) (Real.exp (-s) * y) =
        saddlePoint (f.chart p) (Real.exp (-s') * x') (Real.exp s' * y') by
          rw [← hfwd s hs h1, ← hbwd s' hs' h2, ← h, ← f.isRadialFlow.map_add, ← hst]
          congr 1
          ring)
    constructor
    · rw [← hcancel s' x', ← h3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_comm s',
        hst]
    · have h5 := hcancel (-s') y'
      rw [neg_neg] at h5
      rw [← h5, ← h4, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← hst]
      congr 3
      ring
  rcases lt_or_ge (Real.exp t * ‖x‖) f.size with h1 | h1
  · exact key t 0 ht le_rfl (add_zero t) h1 (by simpa using hy')
  rcases lt_or_ge (Real.exp t * ‖y'‖) f.size with h2 | h2
  · exact key 0 t le_rfl ht (zero_add t) (by simpa using hx) h2
  obtain ⟨s, hs, hst, hsx, hsy⟩ := exists_exp_mul_norm hx hy h1
  obtain ⟨s', hs', hst', hsy', hsx'⟩ := exists_exp_mul_norm hy' hx' h2
  rcases lt_or_ge (t - s') s with h3 | h3
  · refine key (t - s') s' (sub_nonneg.2 hst'.le) hs'.le (sub_add_cancel t s') ?_ hsy'
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3.le) (norm_nonneg x)).trans_lt hsx
  -- otherwise the norm of `F` would fall along the orbit
  exfalso
  have hp0 : 0 < ‖F p‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have hy1 : ‖(Real.exp (-s) : ℂ) * y‖ < f.size := by
    rw [hn]
    exact (hle y hs.le).trans_lt hy
  have hx1 : ‖(Real.exp (-s') : ℂ) * x'‖ < f.size := by
    rw [hn]
    exact (hle x' hs'.le).trans_lt hx'
  have h4 : ‖F p‖ < ‖F (f s (saddlePoint (f.chart p) x y))‖ := by
    rw [hfwd s hs.le hsx, f.norm_apply_saddlePoint hp (by rwa [hn]) hy1, hn, hn]
    refine lt_mul_of_one_lt_left hp0 (Real.one_lt_exp_iff.2 (sub_pos.2 ?_))
    exact pow_lt_pow_left₀ hsy (by positivity) two_ne_zero
  have h5 : ‖F (f (-s') (saddlePoint (f.chart p) x' y'))‖ < ‖F p‖ := by
    rw [hbwd s' hs'.le hsy', f.norm_apply_saddlePoint hp hx1 (by rwa [hn]), hn, hn]
    refine mul_lt_of_lt_one_left hp0 (Real.exp_lt_one_iff.2 (sub_neg.2 ?_))
    exact pow_lt_pow_left₀ hsx' (by positivity) two_ne_zero
  have h6 := f.isRadialFlow.norm_apply_le hρ (f.isRadialFlow.apply_le hρ
    (f.level_saddlePoint_lt p hp x' y' hx' hy').le (neg_nonpos.2 hs'.le))
    (t := s - (t - s')) (sub_nonpos.2 h3)
  rw [← f.isRadialFlow.map_add, ← h, ← f.isRadialFlow.map_add,
    show s - (t - s') + -s' + t = s by ring, h] at h6
  exact (h4.trans_le h6).not_gt h5

/-- **Where the orbits come from.**  An orbit of the domain comes either from the zero fibre or from
a critical point. -/
theorem exists_norm_lt_or_exists_eq_saddlePoint (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) {q : V} (hq : ρ q ≤ c) (hqC : q ∉ C) :
    (∃ s ≤ 0, ‖F (f s q)‖ < f.depth) ∨ ∃ p ∈ C, ∃ s ≤ 0, ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < f.size ∧
      f s q = saddlePoint (f.chart p) a 0 := by
  by_cases hex : ∃ s ≤ 0, ‖F (f s q)‖ < f.depth
  · exact Or.inl hex
  push Not at hex
  obtain ⟨p, hp, hlim, -⟩ := f.isRadialFlow.exists_tendsto_atBot hρ.2.1 hρ.1.continuous hF hq
    f.depth_pos hex
  refine Or.inr ⟨p, hp, ?_⟩
  obtain ⟨hps, hp0⟩ := f.mem_source p hp
  have hR := half_pos f.size_pos
  have hRs := half_lt_self f.size_pos
  -- the orbit stays in a smaller bidisc from some time on backwards
  have hev : ∀ᶠ z in 𝓝 p, z ∈ (f.chart p).source ∧ ‖saddleCoord (f.chart p) z‖ < f.size / 2 := by
    refine (eventually_mem_set.2 ((f.chart p).open_source.mem_nhds hps)).and ?_
    refine (contMDiffAt_saddleCoord (f.chart_mem p hp) hps).continuousAt.norm.eventually
      (gt_mem_nhds ?_)
    simpa [saddleCoord, hp0] using hR
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((hlim.eventually hev).and (eventually_le_atBot 0))
  have hn : ∀ t ≤ T, ‖(saddleCoord (f.chart p) (f t q)).1‖ < f.size / 2 ∧
      ‖(saddleCoord (f.chart p) (f t q)).2‖ < f.size / 2 := fun t ht =>
    ⟨(norm_fst_le _).trans_lt (hT t ht).1.2, (norm_snd_le _).trans_lt (hT t ht).1.2⟩
  have hTq := (saddlePoint_saddleCoord (hT T le_rfl).1.1).symm
  obtain ⟨ha, hb⟩ := hn T le_rfl
  generalize saddleCoord (f.chart p) (f T q) = z at hTq ha hb
  obtain ⟨a, b⟩ := z
  have hb0 : b = 0 := by
    by_contra hb0
    have hb1 : 0 < ‖b‖ := norm_pos_iff.2 hb0
    set s := Real.log (f.size / 2 / ‖b‖) with hs
    have he : Real.exp s * ‖b‖ = f.size / 2 := by
      rw [hs, Real.exp_log (div_pos hR hb1), div_mul_cancel₀ _ hb1.ne']
    have hs0 : 0 < s := Real.log_pos ((one_lt_div hb1).2 hb)
    have ha' : Real.exp (-s) * ‖a‖ < f.size :=
      (mul_le_of_le_one_left (norm_nonneg a) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs0.le))).trans_lt
        (ha.trans hRs)
    have h1 := f.apply_saddlePoint p hp a b (-s) (ha.trans hRs) (hb.trans hRs) ha' (by
      rw [neg_neg, he]
      exact hRs)
    have h2 := (hn (-s + T) (by linarith)).2
    rw [f.isRadialFlow.map_add, hTq, h1, saddleCoord_saddlePoint (f.mem_target p hp _ _ (by
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), neg_neg, he]
      exact hRs)), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), neg_neg,
      he] at h2
    exact h2.false
  subst hb0
  refine ⟨T, (hT T le_rfl).2, a, fun ha0 => hqC ?_, ha.trans hRs, hTq⟩
  have hTp : f T q = p := by
    have h1 := (f.chart p).left_inv hps
    rw [hp0] at h1
    rw [hTq, ha0, saddlePoint]
    simpa [← Prod.zero_eq_mk] using h1
  have h2 := f.isRadialFlow.fixed p (hF.lt p hp).le (Or.inl hp) (-T)
  rw [← hTp, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero] at h2
  rw [h2, hTp]
  exact hp

end FurtherProofs.ContactClass.LefschetzFlow
