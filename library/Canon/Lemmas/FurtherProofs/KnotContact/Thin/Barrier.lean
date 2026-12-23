/-
A barrier for the argument of a holomorphic function along the boundary of a half plane.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.Topology.RectangleArgumentPrinciple
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The barrier

Along the boundary of the half plane the argument of a holomorphic function may turn back and forth.
If the function has absolute value one wherever it is positive, its argument passes the multiples of
`2π` in one direction only.  This is the argument principle on a square: above the boundary there is
no real value from one on, by the maximum principle.

## Main results

* `Complex.exists_nat_boundaryIncrement`: the argument principle on a rectangle.
* `KnotContact.floor_le_floor_of_barrier`: the argument passes the multiples of `2π` upwards.
* `KnotContact.exists_nat_argument_change`: the zeros in the half plane are counted on the boundary.
-/

open Set Filter Topology Real

namespace Complex

/-- **The argument principle** for a function that is holomorphic inside a rectangle. -/
theorem exists_nat_boundaryIncrement {F : ℂ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hF : ContinuousOn F (Icc a b ×ℂ Icc c d)) (hd : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo c d))
    (h0 : ∀ q ∈ rectBoundary a b c d, F (ofPair q) ≠ 0) :
    ∃ N : ℕ, boundaryIncrement (fun q => F (ofPair q)) a b c d = N * (2 * π * I) ∧
      (N = 0 → ∀ z ∈ Ioo a b ×ℂ Ioo c d, F z ≠ 0) := by
  have hU : IsOpen (Ioo a b ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hR : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  have hUR : Ioo a b ×ℂ Ioo c d ⊆ Icc a b ×ℂ Icc c d := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hp : ∀ z : ℂ, ofPair (z.re, z.im) = z := re_add_im
  -- the zeros lie inside
  have hz : ∀ z ∈ Icc a b ×ℂ Icc c d, F z = 0 → z ∈ Ioo a b ×ℂ Ioo c d := by
    intro z hz h1
    have h3 : (z.re, z.im) ∉ rectBoundary a b c d := fun h3 => h0 _ h3 (by rw [hp, h1])
    simp only [rectBoundary, mem_ofPred_eq, not_and, not_or] at h3
    obtain ⟨h4, h5, h6, h7⟩ := h3 ⟨hz.1, hz.2⟩
    exact ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm h4), lt_of_le_of_ne hz.1.2 h5⟩,
      ⟨lt_of_le_of_ne hz.2.1 (Ne.symm h6), lt_of_le_of_ne hz.2.2 h7⟩⟩
  -- they are isolated
  have han := hd.analyticOnNhd hU
  have hne : ∀ z ∈ Ioo a b ×ℂ Ioo c d, ¬∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    intro z hz h1
    have h2 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (((convex_Ioo a b).linear_preimage reLm).inter
        ((convex_Ioo c d).linear_preimage imLm)).isPreconnected hz h1
    have h3 := h2.of_subset_closure hF continuousOn_const hUR (by
      rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne])
    exact h0 (a, c) ⟨⟨left_mem_Icc.2 hab.le, left_mem_Icc.2 hcd.le⟩, Or.inl rfl⟩
      (h3 ⟨by simpa using hab.le, by simpa using hcd.le⟩)
  have hK : IsCompact (Icc a b ×ℂ Icc c d ∩ F ⁻¹' {0}) :=
    hR.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hR.isClosed isClosed_singleton)
      inter_subset_left
  have hfin : (Icc a b ×ℂ Icc c d ∩ F ⁻¹' {0}).Finite := by
    by_contra h1
    obtain ⟨z, hzR, h2⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h1 hK Subset.rfl
    exact hne z (hz z hzR.1 hzR.2) ((accPt_iff_frequently_nhdsNE.1 h2).mono fun w hw => hw.2)
  -- their orders
  have hord : ∀ p ∈ hfin.toFinset, ∃ n : ℕ, 0 < n ∧ ∃ κ : ℂ, ∃ θ < (1 : ℝ),
      ∀ᶠ z in 𝓝[≠] p, ‖κ * (F z * ((z - p) ^ (n : ℤ))⁻¹) - 1‖ ≤ θ := by
    intro p hp
    obtain ⟨hpR, hp0⟩ := hfin.mem_toFinset.1 hp
    have hpU := hz p hpR hp0
    obtain ⟨n, h, hh, hh0, he⟩ := (han p hpU).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h1 =>
      hne p hpU (h1.filter_mono nhdsWithin_le_nhds).frequently
    refine ⟨n, Nat.pos_of_ne_zero fun h1 => hh0 ?_, (h p)⁻¹, 1 / 2, one_half_lt_one, ?_⟩
    · simpa [h1, show F p = 0 from hp0, eq_comm] using he.self_of_nhds
    · have h2 : Tendsto (fun z => (h p)⁻¹ * h z) (𝓝 p) (𝓝 1) := by
        simpa [inv_mul_cancel₀ hh0] using hh.continuousAt.tendsto.const_mul (h p)⁻¹
      filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.tendsto_nhds.1 h2 _ one_half_pos)] with z hz hzp hz1
      have h3 : z - p ≠ 0 := sub_ne_zero.2 hzp
      rw [dist_eq_norm] at hz1
      rw [hz, smul_eq_mul, zpow_natCast, mul_comm (_ ^ n), mul_inv_cancel_right₀ (pow_ne_zero n h3)]
      exact hz1.le
  choose! n hn κ θ hθ hlog using hord
  refine ⟨∑ p ∈ hfin.toFinset, n p, ?_, fun h1 z hzU h2 => ?_⟩
  · rw [boundaryIncrement_eq_sum_index hab.le hcd.le hfin.toFinset (fun p => n p)
      (fun p hp => ?_) (hF.mono sdiff_subset) (fun z hz h1 => hz.2 ?_)
      fun p hp => ⟨κ p, θ p, hθ p hp, hlog p hp⟩]
    · push_cast
      rfl
    · obtain ⟨hpR, hp0⟩ := hfin.mem_toFinset.1 hp
      exact hz p hpR hp0
    · exact hfin.mem_toFinset.2 ⟨hz.1, h1⟩
  · have h3 : z ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hUR hzU, h2⟩
    exact (hn z h3).ne' (Finset.sum_eq_zero_iff.1 h1 z h3)

/-- The growth round a rectangle on the real line, when the function stays in a slit plane on the
other three sides. -/
theorem boundaryIncrement_eq_of_mem_slitPlane {F : ℂ → ℂ} {u : ℂ} {a b d : ℝ} (hab : a ≤ b)
    (hd : 0 ≤ d) (hF : ContinuousOn F (Icc a b ×ℂ Icc 0 d)) (hu : u ≠ 0)
    (h : ∀ z ∈ Icc a b ×ℂ Icc 0 d, z.re = a ∨ z.re = b ∨ z.im = d → u * F z ∈ slitPlane) :
    boundaryIncrement (fun q => F (ofPair q)) a b 0 d =
      logIncrement (fun x => F x) a b + (log (u * F a) - log (u * F b)) := by
  have h1 {p q : ℝ} (hpq : p ≤ q) (γ : ℝ → ℂ) (hγ : Continuous γ)
      (h2 : ∀ x ∈ Icc p q, γ x ∈ Icc a b ×ℂ Icc 0 d)
      (h3 : ∀ x, (γ x).re = a ∨ (γ x).re = b ∨ (γ x).im = d) :
      logIncrement (fun x => F (γ x)) p q = log (u * F (γ q)) - log (u * F (γ p)) := by
    rw [logIncrement_eq (L := fun x => log (u * F (γ x)) - log u) hpq]
    · ring
    · exact ((continuousOn_const.mul (hF.comp hγ.continuousOn h2)).clog fun x hx =>
        h _ (h2 x hx) (h3 x)).sub continuousOn_const
    · intro x hx
      rw [Complex.exp_sub, exp_log (slitPlane_ne_zero (h _ (h2 x hx) (h3 x))), exp_log hu,
        mul_div_cancel_left₀ _ hu]
  have h2 := h1 hd (fun t => ofPair (b, t)) (by fun_prop)
    (fun x hx => mem_reProdIm.2 (by simpa [hab] using hx)) fun x => by simp
  have h3 := h1 hd (fun t => ofPair (a, t)) (by fun_prop)
    (fun x hx => mem_reProdIm.2 (by simpa [hab] using hx)) fun x => by simp
  have h4 := h1 hab (fun x => ofPair (x, d)) (by fun_prop)
    (fun x hx => mem_reProdIm.2 (by simpa [hd] using hx)) fun x => by simp
  rw [boundaryIncrement, h2, h3, h4]
  simp only [ofPair, ofReal_zero, zero_mul, add_zero]
  ring

/-- A continuous argument gives the growth of the logarithm. -/
theorem logIncrement_eq_of_argument {f : ℝ → ℂ} {ψ : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (h0 : ∀ x ∈ Icc s t, f x ≠ 0) (hψ : ContinuousOn ψ (Icc s t))
    (h : ∀ x ∈ Icc s t, f x = ‖f x‖ * exp (ψ x * I)) :
    logIncrement f s t =
      (Real.log ‖f t‖ + ψ t * I) - (Real.log ‖f s‖ + ψ s * I) := by
  refine logIncrement_eq (L := fun x => Real.log ‖f x‖ + ψ x * I) hst ?_ fun x hx => ?_
  · exact (continuous_ofReal.comp_continuousOn (hf.norm.log fun x hx => norm_ne_zero_iff.2
      (h0 x hx))).add ((continuous_ofReal.comp_continuousOn hψ).mul continuousOn_const)
  · rw [Complex.exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 x hx)), ← h x hx]

/-- The logarithm of the negative of a number that is not positive, from any of its arguments. -/
theorem log_neg_of_argument {z : ℂ} {ψ : ℝ} (h0 : z ≠ 0) (h : z = ‖z‖ * exp (ψ * I))
    (hψ : ∀ m : ℤ, ψ ≠ 2 * π * m) :
    log (-z) = Real.log ‖z‖ + (ψ - π - 2 * π * ⌊ψ / (2 * π)⌋ : ℝ) * I := by
  have h1 : 2 * π * ⌊ψ / (2 * π)⌋ < ψ := by
    refine lt_of_le_of_ne ?_ (hψ _).symm
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact Int.floor_le _
  have h2 : ψ < 2 * π * ⌊ψ / (2 * π)⌋ + 2 * π := by
    have h3 := Int.lt_floor_add_one (ψ / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  have h3 : -z = exp (Real.log ‖z‖ + (ψ - π - 2 * π * ⌊ψ / (2 * π)⌋ : ℝ) * I) := by
    have h4 : (Real.log ‖z‖ + (ψ - π - 2 * π * ⌊ψ / (2 * π)⌋ : ℝ) * I : ℂ) =
        Real.log ‖z‖ + ψ * I - π * I - ⌊ψ / (2 * π)⌋ * (2 * π * I) := by
      push_cast
      ring
    rw [h4, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_sub, exp_pi_mul_I,
      Complex.exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 h0), ← h, div_neg, div_one]
  have h5 : (Real.log ‖z‖ + (ψ - π - 2 * π * ⌊ψ / (2 * π)⌋ : ℝ) * I : ℂ).im =
      ψ - π - 2 * π * ⌊ψ / (2 * π)⌋ := by
    rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  rw [h3, Complex.log_exp (by rw [h5]; linarith) (by rw [h5]; linarith)]

/-- The logarithms of `-z` and `P - z` differ by a principal one. -/
theorem log_neg_sub_ofReal {z : ℂ} {P : ℝ} (hP : 0 < P) (hz : -z ∈ slitPlane)
    (h : 1 - P / z ∈ slitPlane) : log (-1 * (z - P)) = log (-z) + log (1 - P / z) := by
  have hneg : ∀ w ∈ slitPlane, w.im ≤ 0 → arg w ≤ 0 := by
    intro w hw h1
    rcases h1.lt_or_eq with h1 | h1
    · exact (arg_neg_iff.2 h1).le
    · exact (arg_eq_zero_iff.2 ⟨(hw.resolve_right (not_not.2 h1)).le, h1⟩).le
  have hz0 : z ≠ 0 := neg_ne_zero.1 (slitPlane_ne_zero hz)
  have h1 : (1 - P / z).im = P * (z.im / normSq z) := by
    rw [div_eq_mul_inv, sub_im, one_im, im_ofReal_mul, inv_im]
    ring
  have h2 : -1 * (z - P) = -z * (1 - P / z) := by
    field_simp
  rw [h2, log_mul (neg_ne_zero.2 hz0) (slitPlane_ne_zero h)]
  rcases le_total 0 z.im with h3 | h3
  · have h4 := hneg _ hz (by simpa using h3)
    have h5 : 0 ≤ arg (1 - P / z) := arg_nonneg_iff.2 (by
      rw [h1]
      exact mul_nonneg hP.le (div_nonneg h3 (normSq_nonneg z)))
    exact ⟨by linarith [neg_pi_lt_arg (-z)], by linarith [arg_le_pi (1 - P / z)]⟩
  · have h4 : 0 ≤ arg (-z) := arg_nonneg_iff.2 (by simpa using h3)
    have h5 := hneg _ h (by
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos hP.le
        (div_nonpos_of_nonpos_of_nonneg h3 (normSq_nonneg z)))
    exact ⟨by linarith [neg_pi_lt_arg (1 - P / z)], by linarith [arg_le_pi (-z)]⟩

end Complex

namespace KnotContact

open Complex

/-- **The barrier.**  If `‖g‖ = 1` at the boundary points where `g` is positive, the argument `ψ` of
`g` passes the multiples of `2π` upwards. -/
theorem floor_le_floor_of_barrier {g : ℂ → ℂ} {ψ : ℝ → ℝ} {l : ℂ}
    (hg : ContinuousOn g upperHalf) (hd : DifferentiableOn ℂ g {z | 0 < z.im})
    (hl : Tendsto g (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l)) (h0 : ∀ t : ℝ, g t ≠ 0)
    (hψ : Continuous ψ) (h : ∀ t : ℝ, g t = ‖g t‖ * Complex.exp (ψ t * Complex.I))
    (hb : ∀ (t : ℝ) (m : ℤ), ψ t = 2 * π * m → ‖g t‖ = 1) (hbl : l = ‖l‖ → ‖l‖ ≤ 1)
    {s t : ℝ} (hst : s ≤ t) (hs : ∀ m : ℤ, ψ s ≠ 2 * π * m) (ht : ∀ m : ℤ, ψ t ≠ 2 * π * m) :
    ⌊ψ s / (2 * π)⌋ ≤ ⌊ψ t / (2 * π)⌋ := by
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  -- at real points a positive value is one and gives a multiple of `2π`
  have hpos : ∀ (x r : ℝ), 0 < r → g x = r → (∃ m : ℤ, ψ x = 2 * π * m) ∧ r = 1 := by
    intro x r hr hx
    have h1 : ‖g x‖ = r := by rw [hx, norm_real, Real.norm_of_nonneg hr.le]
    have h2 := h x
    rw [h1, hx, left_eq_mul₀ (by exact_mod_cast hr.ne'), Complex.exp_eq_one_iff] at h2
    obtain ⟨m, hm⟩ := h2
    have h3 : ψ x = 2 * π * m := by
      have h4 := congrArg im hm
      simp at h4
      linarith
    exact ⟨⟨m, h3⟩, h1 ▸ hb x m h3⟩
  -- inside there are no values from one on
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hUc : IsPreconnected {z : ℂ | 0 < z.im} :=
    ((convex_Ioi 0).linear_preimage imLm).isPreconnected
  have hin : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, 1 ≤ r → g z ≠ r := by
    intro z hz r hr hzr
    rcases (hd.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨w, hw⟩ | hopen
    · have h1 : EqOn g (fun _ => w) upperHalf :=
        EqOn.of_subset_closure (s := {z : ℂ | 0 < z.im}) hw hg continuousOn_const
          (fun z (hz : 0 < z.im) => hz.le) (closure_setOfPred_lt_im 0).ge
      obtain ⟨⟨m, hm⟩, -⟩ := hpos s r (by linarith)
        ((h1 (by simp [upperHalf])).trans ((hw z hz).symm.trans hzr))
      exact hs m hm
    · -- a value is no largest one
      have h1 : ∀ z : ℂ, 0 < z.im → ∀ r : ℝ, g z = r →
          ∃ z' : ℂ, 0 < z'.im ∧ ∃ r' > r, g z' = (r' : ℝ) := by
        intro z hz r hr
        have h2 : ∀ᶠ x : ℝ in 𝓝[>] r, (x : ℂ) ∈ g '' {z | 0 < z.im} :=
          nhdsWithin_le_nhds (continuous_ofReal.continuousAt ((hopen _ Subset.rfl hU).mem_nhds
            ⟨z, hz, hr⟩))
        obtain ⟨x, ⟨z', hz', h3⟩, h4⟩ := (h2.and self_mem_nhdsWithin).exists
        exact ⟨z', hz', x, h4, h3⟩
      obtain ⟨z', hz', r', hr', hzr'⟩ := h1 z hz r hzr
      have hQ : IsClosed ((↑) '' Ici r' : Set ℂ) :=
        isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
      have hK : IsCompact (upperHalf ∩ g ⁻¹' ((↑) '' Ici r')) := by
        have h2 : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upperHalf, g z ∉ ((↑) '' Ici r' : Set ℂ) := by
          refine hl.eventually (hQ.isOpen_compl.mem_nhds ?_)
          rintro ⟨r, hr, rfl⟩
          have h3 : ‖(r : ℂ)‖ = r := by
            rw [norm_real, Real.norm_of_nonneg (by linarith [mem_Ici.1 hr])]
          have h4 := hbl (by rw [h3])
          rw [h3] at h4
          linarith [mem_Ici.1 hr]
        obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact (mem_inf_principal.1 h2) 0
        refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
          (hg.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_im) hQ)
            fun z hz => ?_
        by_contra h3
        exact hR h3 hz.1 hz.2
      obtain ⟨y, ⟨hy, r₁, hr₁, hyr⟩, hmax⟩ := hK.exists_isMaxOn
        ⟨z', hz'.le, r', self_mem_Ici, hzr'.symm⟩ (hg.norm.mono inter_subset_left)
      have hr₁ : r' ≤ r₁ := hr₁
      have hy0 : 0 < y.im := by
        refine lt_of_le_of_ne hy fun h2 => ?_
        have h3 : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (by simpa using h2)
        linarith [(hpos y.re r₁ (by linarith) (by rw [h3, hyr])).2]
      obtain ⟨y', hy', r₂, hr₂, hyr'⟩ := h1 y hy0 r₁ hyr.symm
      have h2 : ‖g y'‖ ≤ ‖g y‖ := hmax ⟨hy'.le, r₂, hr₁.trans hr₂.le, hyr'.symm⟩
      rw [hyr', ← hyr, norm_real, norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith)] at h2
      linarith
  -- on the other three sides of a square on `[s, t]` there are no values from some `P < 1` on
  obtain ⟨P, hP0, hP1, hP⟩ : ∃ P : ℝ, 0 < P ∧ P < 1 ∧ ∀ z ∈ Icc s t ×ℂ Icc 0 1,
      z.re = s ∨ z.re = t ∨ z.im = 1 → ∀ r : ℝ, P ≤ r → g z ≠ r := by
    have hT : IsCompact (Icc s t ×ℂ Icc 0 1 ∩ {z | z.re = s ∨ z.re = t ∨ z.im = 1}) :=
      (isCompact_Icc.reProdIm isCompact_Icc).inter_right
        ((isClosed_eq continuous_re continuous_const).union
          ((isClosed_eq continuous_re continuous_const).union
            (isClosed_eq continuous_im continuous_const)))
    have h1 : Disjoint (g '' (Icc s t ×ℂ Icc 0 1 ∩ {z | z.re = s ∨ z.re = t ∨ z.im = 1}))
        ((↑) '' Ici (1 : ℝ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩ ⟨r, hr, hzr⟩
      rcases hz.2.1.eq_or_lt with h2 | h2
      · have h3 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h2)
        obtain ⟨⟨m, hm⟩, -⟩ := hpos z.re r (one_pos.trans_le hr) (by rw [h3, hzr])
        rcases hz1 with h4 | h4 | h4
        · exact hs m (h4 ▸ hm)
        · exact ht m (h4 ▸ hm)
        · linarith
      · exact hin z h2 r hr hzr.symm
    obtain ⟨δ, hδ, hdis⟩ := h1.exists_thickenings
      (hT.image_of_continuousOn (hg.mono fun z hz => hz.1.2.1))
        (isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici)
    refine ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith),
      fun z hz hz1 r hr hzr => Set.disjoint_left.1 hdis
        (Metric.self_subset_thickening hδ _ ⟨z, ⟨hz, hz1⟩, rfl⟩)
          (Metric.mem_thickening_iff.2 ⟨_, ⟨max r 1, le_max_right r 1, rfl⟩, ?_⟩)⟩
    rw [hzr, isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    have h2 := (max_le_iff.1 hr).2
    constructor
    · linarith [max_lt (show r < r + δ by linarith) (show 1 < r + δ by linarith)]
    · linarith [le_max_left r 1]
  have hbot : ∀ x : ℝ, 1 - P / g x ∈ slitPlane := by
    intro x
    rw [mem_slitPlane_iff]
    by_contra! h1
    have h2 : ((P / g x).re : ℂ) = P / g x := Complex.ext rfl (by simpa [eq_comm] using h1.2)
    have h3 : 1 ≤ (P / g x).re := by simpa using h1.1
    have h4 : g x = (P / (P / g x).re : ℝ) := by
      rw [ofReal_div, h2, div_div_cancel₀ (by exact_mod_cast hP0.ne')]
    have h5 := (hpos x _ (div_pos hP0 (one_pos.trans_le h3)) h4).2
    rw [div_eq_one_iff_eq (one_pos.trans_le h3).ne'] at h5
    linarith
  -- the logarithm of `P - g` at `s` and `t`
  have hlog : ∀ x : ℝ, (∀ m : ℤ, ψ x ≠ 2 * π * m) → log (-1 * (g x - P)) =
      Real.log ‖g x‖ + (ψ x - π - 2 * π * ⌊ψ x / (2 * π)⌋ : ℝ) * I + log (1 - P / g x) := by
    intro x hx
    rw [log_neg_sub_ofReal hP0 ?_ (hbot x), log_neg_of_argument (h0 x) (h x) hx]
    rw [mem_slitPlane_iff]
    by_contra! h1
    have h2 : ((g x).re : ℂ) = g x := Complex.ext rfl (by simpa [eq_comm] using h1.2)
    have h3 : 0 < (g x).re := by
      refine lt_of_le_of_ne (by simpa using h1.1) fun h3 => h0 x ?_
      rw [← h2, ← h3, ofReal_zero]
    obtain ⟨⟨m, hm⟩, -⟩ := hpos x _ h3 h2.symm
    exact hx m hm
  have hsub : Icc s t ×ℂ Icc 0 1 ⊆ upperHalf := fun z hz => hz.2.1
  have hside : ∀ z ∈ Icc s t ×ℂ Icc 0 1, z.re = s ∨ z.re = t ∨ z.im = 1 →
      -1 * (g z - P) ∈ slitPlane := by
    intro z hz hz1
    rw [mem_slitPlane_iff]
    by_contra! h1
    refine hP z hz hz1 (g z).re ?_ (Complex.ext rfl (by simpa using h1.2))
    simpa using h1.1
  have hF : ContinuousOn (fun z => g z - P) (Icc s t ×ℂ Icc 0 1) :=
    (hg.mono hsub).sub continuousOn_const
  obtain ⟨N, hN, -⟩ := exists_nat_boundaryIncrement (F := fun z => g z - P) hst one_pos hF
    ((hd.mono fun z hz => hz.2.1).sub_const _) (by
      rintro ⟨x, y⟩ ⟨hq, h2⟩ h3
      by_cases h4 : y = 0
      · have h5 : g x = P := by simpa [ofPair, h4, sub_eq_zero] using h3
        exact hP1.ne (hpos x P hP0 h5).2
      · exact slitPlane_ne_zero (hside (ofPair (x, y)) (mem_reProdIm.2 ⟨by simpa using hq.1,
          by simpa using hq.2⟩) (by simpa [h4] using h2)) (by rw [h3, mul_zero]))
  have hreal : ContinuousOn (fun x : ℝ => g x) (Icc s t) :=
    hg.comp continuous_ofReal.continuousOn fun x _ => by simp [upperHalf]
  have h1 : logIncrement (fun x => g x - P) s t = _ :=
    (congrArg (logIncrement · s t) (funext fun x => by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (h0 x)])).trans
    (logIncrement_mul_of_mem_slitPlane (f := fun x => g x) (u := fun x => 1 - P / g x) hst.le hreal
      (fun x _ => h0 x) (continuousOn_const.sub (continuousOn_const.div hreal fun x _ => h0 x))
        fun x _ => hbot x)
  rw [boundaryIncrement_eq_of_mem_slitPlane hst.le zero_le_one hF (neg_ne_zero.2 one_ne_zero) hside,
    hlog s hs, hlog t ht, h1, logIncrement_eq_of_argument (f := fun x => g x) hst.le hreal
      (fun x _ => h0 x) hψ.continuousOn fun x _ => h x] at hN
  have h2 : ((⌊ψ t / (2 * π)⌋ - ⌊ψ s / (2 * π)⌋ : ℤ) : ℂ) = N := by
    refine mul_right_cancel₀ two_pi_I_ne_zero ?_
    rw [← hN]
    push_cast
    ring
  have h3 : ⌊ψ t / (2 * π)⌋ - ⌊ψ s / (2 * π)⌋ = N := by exact_mod_cast h2
  omega

/-- The number of zeros in the half plane is read off the boundary. -/
theorem exists_nat_argument_change {f : ℂ → ℂ} {ψ : ℝ → ℝ} {l : ℂ} {a b : ℝ}
    (hf : ContinuousOn f upperHalf) (hd : DifferentiableOn ℂ f {z | 0 < z.im})
    (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l)) (hl0 : l ≠ 0) (h0 : ∀ t : ℝ, f t ≠ 0)
    (hψ : Continuous ψ) (h : ∀ t : ℝ, f t = ‖f t‖ * Complex.exp (ψ t * Complex.I))
    (ha : Tendsto ψ atBot (𝓝 a)) (hb : Tendsto ψ atTop (𝓝 b)) :
    ∃ N : ℕ, b - a = 2 * π * N ∧ (N = 0 → ∀ z : ℂ, 0 < z.im → f z ≠ 0) := by
  -- far out the function is near its limit
  have hl1 : Tendsto (fun z => l⁻¹ * f z) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 1) := by
    simpa [hl0] using hl.const_mul l⁻¹
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ z ∈ upperHalf, R₀ < ‖z‖ → l⁻¹ * f z ∈ slitPlane := by
    have h1 := hl1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    obtain ⟨R₀, hR₀⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
      (mem_inf_principal.1 h1) 0
    exact ⟨R₀, fun z hz h2 => hR₀ (by simpa using h2) hz⟩
  have key : ∀ R > max R₀ 0, ∃ N : ℕ,
      N * (2 * π) = ψ R - ψ (-R) + (arg (l⁻¹ * f ↑(-R)) - arg (l⁻¹ * f R)) ∧
        (N = 0 → ∀ z ∈ Ioo (-R) R ×ℂ Ioo 0 R, f z ≠ 0) := by
    intro R hR
    obtain ⟨hR1, hR2⟩ := max_lt_iff.1 hR
    have hsub : Icc (-R) R ×ℂ Icc 0 R ⊆ upperHalf := fun z hz => hz.2.1
    have h1 : ∀ z ∈ Icc (-R) R ×ℂ Icc 0 R, z.re = -R ∨ z.re = R ∨ z.im = R →
        l⁻¹ * f z ∈ slitPlane := fun z hz h1 => by
      refine hR₀ z (hsub hz) (hR1.trans_le ?_)
      rcases h1 with h1 | h1 | h1
      · simpa [h1, abs_of_pos hR2] using abs_re_le_norm z
      · simpa [h1, abs_of_pos hR2] using abs_re_le_norm z
      · simpa [h1, abs_of_pos hR2] using abs_im_le_norm z
    have h2 : ∀ q ∈ rectBoundary (-R) R 0 R, f (ofPair q) ≠ 0 := by
      rintro ⟨x, y⟩ ⟨hq, h2⟩ h3
      by_cases h4 : y = 0
      · exact h0 x (by simpa [ofPair, h4] using h3)
      · refine slitPlane_ne_zero (h1 (ofPair (x, y)) (mem_reProdIm.2
          ⟨by simpa using hq.1, by simpa using hq.2⟩) ?_) (by rw [h3, mul_zero])
        simpa [h4] using h2
    obtain ⟨N, hN, hN0⟩ := exists_nat_boundaryIncrement (neg_lt_self hR2) hR2 (hf.mono hsub)
      (hd.mono fun z hz => hz.2.1) h2
    refine ⟨N, ?_, hN0⟩
    rw [boundaryIncrement_eq_of_mem_slitPlane (neg_lt_self hR2).le hR2.le (hf.mono hsub)
      (inv_ne_zero hl0) h1, logIncrement_eq_of_argument (f := fun x => f x) (neg_lt_self hR2).le
        (hf.comp continuous_ofReal.continuousOn fun x _ => by simp [upperHalf]) (fun x _ => h0 x)
        hψ.continuousOn fun x _ => h x] at hN
    simpa [← log_im] using (congrArg im hN).symm
  choose! N hN hN0 using key
  have h1 {F : Filter ℝ} {u : ℝ → ℝ} (hu : Tendsto (fun x => |u x|) F atTop) :
      Tendsto (fun R => arg (l⁻¹ * f (u R))) F (𝓝 0) := by
    have h2 : Tendsto (fun x => (u x : ℂ)) F (cocompact ℂ ⊓ 𝓟 upperHalf) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun x => by simp [upperHalf])⟩
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa using hu
    simpa [Function.comp_def] using
      (continuousAt_arg one_mem_slitPlane).tendsto.comp (hl1.comp h2)
  have h2 : Tendsto (fun R => (N R : ℝ)) atTop (𝓝 ((b - a) / (2 * π))) := by
    have h3 := ((hb.sub (ha.comp tendsto_neg_atTop_atBot)).add
      ((h1 (u := fun R => -R) (by simpa using tendsto_abs_atTop_atTop)).sub
        (h1 (u := fun R => R) tendsto_abs_atTop_atTop))).div_const (2 * π)
    rw [sub_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (max R₀ 0)] with R hR
    rw [Function.comp_apply, ← hN R hR, mul_div_cancel_right₀ _ (by positivity)]
  obtain ⟨N₀, hN₀⟩ := Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto h2
    (.of_forall fun R => mem_range_self (N R))
  rw [← hN₀] at h2
  have h3 := (Nat.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff (f := N)).2 h2
  rw [nhds_discrete, tendsto_pure] at h3
  refine ⟨N₀, ?_, fun h4 z hz => ?_⟩
  · rw [hN₀, mul_div_cancel₀ _ (by positivity)]
  · obtain ⟨R, hR, hR1, hR2⟩ := ((eventually_gt_atTop (max R₀ 0)).and
      (h3.and (eventually_gt_atTop ‖z‖))).exists
    exact hN0 R hR (hR1.trans h4) z ⟨abs_lt.1 ((abs_re_le_norm z).trans_lt hR2), hz,
      (le_abs_self _).trans_lt ((abs_im_le_norm z).trans_lt hR2)⟩

end KnotContact
