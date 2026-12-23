/-
Holomorphic curves through the common zeros of holomorphic functions of two variables.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CommonZeros
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Common zeros of holomorphic functions of two variables contain curves

If common zeros `(w, s)` with `s ≠ 0` accumulate at the origin, there is a holomorphic curve of
common zeros through the origin on which `s` is a power of the parameter.

The proof is by induction on the order `d` in `w` of one of the functions over `s = 0`. After a
translation its zeros over each `s` have sum zero. The smallest slope `p / e` of its Newton polygon
gives new coordinates `s = σ ^ e`, `w = σ ^ p v`, in which the common zeros accumulate at some
`(0, v₀)`; the order at this point is less than `d`, as otherwise all zeros would start with the
same `v₀`, which would then be zero.

## Main results

* `FurtherNotions.VanishingCycles.exists_planeCurve`
-/

open Filter Topology Metric Set

noncomputable section

namespace FurtherNotions.VanishingCycles

/-- A holomorphic function is its restriction to the axis plus a multiple of the last variable. -/
theorem exists_eq_add_snd_mul {q : ℂ × ℂ → ℂ} (hq : AnalyticAt ℂ q 0) :
    ∃ q₁ : ℂ × ℂ → ℂ, AnalyticAt ℂ q₁ 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), q p = q (p.1, 0) + p.2 * q₁ p := by
  obtain ⟨ρ, hρ, hU⟩ := Metric.eventually_nhds_iff_ball.1 hq.eventually_analyticAt
  have hd : DifferentiableOn ℂ q (ball 0 ρ) := fun p hp =>
    (hU p hp).differentiableAt.differentiableWithinAt
  have hU0 : ∀ p ∈ ball (0 : ℂ × ℂ) ρ, (p.1, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ := fun p hp => by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero] at *
    exact max_lt ((norm_fst_le p).trans_lt hp) hρ
  refine ⟨_, StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_ball
    (FurtherTheory.differentiableOn_dslope_snd isOpen_ball hU0 hd) 0 (mem_ball_self hρ),
    Eventually.of_forall fun p => ?_⟩
  have h1 := sub_smul_dslope (fun t => q (p.1, t)) 0 p.2
  simp only [sub_zero, smul_eq_mul] at h1
  rw [h1]
  ring

/-- A function of order `d` in the last variable over `0` is a polynomial of degree less than `d`,
whose coefficients vanish at `0`, plus a unit times the power `d` of this variable. -/
theorem exists_expansion (d : ℕ) : ∀ {q : ℂ × ℂ → ℂ}, AnalyticAt ℂ q 0 →
    analyticOrderAt (fun w => q (0, w)) 0 = d →
    ∃ (c : ℕ → ℂ → ℂ) (r : ℂ × ℂ → ℂ), (∀ k, AnalyticAt ℂ (c k) 0) ∧ (∀ k < d, c k 0 = 0) ∧
      AnalyticAt ℂ r 0 ∧ r 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        q p = ∑ k ∈ Finset.range d, c k p.1 * p.2 ^ k + p.2 ^ d * r p := by
  induction d with
  | zero =>
    intro q hq hd
    have ha : AnalyticAt ℂ (fun w => q (0, w)) 0 :=
      AnalyticAt.comp_of_eq (f := fun w : ℂ => ((0 : ℂ), w)) hq (by fun_prop) rfl
    exact ⟨0, q, fun _ => analyticAt_const, by simp, hq, ha.analyticOrderAt_eq_zero.1 hd,
      by simp⟩
  | succ d ih =>
    intro q hq hd
    have hi : AnalyticAt ℂ (fun w : ℂ => ((0 : ℂ), w)) 0 := by fun_prop
    obtain ⟨q₁, hq₁, h₁⟩ := exists_eq_add_snd_mul hq
    have ha : AnalyticAt ℂ (fun w => q (0, w)) 0 := hq.comp_of_eq hi rfl
    have ha₁ : AnalyticAt ℂ (fun w => q₁ (0, w)) 0 := hq₁.comp_of_eq hi rfl
    have h0 : q 0 = 0 := by
      by_contra hne
      rw [ha.analyticOrderAt_eq_zero.2 hne] at hd
      exact absurd hd.symm (by simp)
    have hord : analyticOrderAt (fun w => q₁ (0, w)) 0 = d := by
      have h2 : (fun w => q (0, w)) =ᶠ[𝓝 0] id * fun w => q₁ (0, w) := by
        filter_upwards [hi.continuousAt.tendsto.eventually h₁] with w hw
        simpa [h0, ← Prod.zero_eq_mk] using hw
      rw [analyticOrderAt_congr h2, analyticOrderAt_mul analyticAt_id ha₁, analyticOrderAt_id,
        add_comm, Nat.cast_succ] at hd
      exact ENat.add_left_injective_of_ne_top ENat.one_ne_top hd
    obtain ⟨c, r, hc, hc0, hr, hr0, hcr⟩ := ih hq₁ hord
    refine ⟨fun k => k.casesOn (fun s => q (s, 0)) c, r, fun k => ?_, fun k hk => ?_, hr, hr0, ?_⟩
    · cases k
      · exact hq.comp_of_eq (by fun_prop) rfl
      · exact hc _
    · cases k
      · exact h0
      · exact hc0 _ (by omega)
    · filter_upwards [h₁, hcr] with p hp hp'
      have h3 : ∑ k ∈ Finset.range (d + 1),
          (k.casesOn (fun s => q (s, 0)) c : ℂ → ℂ) p.1 * p.2 ^ k =
          p.2 * ∑ k ∈ Finset.range d, c k p.1 * p.2 ^ k + q (p.1, 0) := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
        exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => by ring)
      rw [h3, hp, hp']
      ring

/-- Near the origin the zeros over the points near `0` are finitely many, and their sum is
holomorphic. -/
theorem exists_roots {q : ℂ × ℂ → ℂ} (hq : AnalyticAt ℂ q 0) (h0 : q 0 = 0)
    (hne : analyticOrderAt (fun w => q (0, w)) 0 ≠ ⊤) :
    ∃ (m : ℕ) (b : ℂ → Fin m → ℂ), m ≠ 0 ∧ (∀ i, Tendsto (fun s => b s i) (𝓝 0) (𝓝 0)) ∧
      (∀ᶠ s in 𝓝 0, ∀ i, q (s, b s i) = 0) ∧ AnalyticAt ℂ (fun s => ∑ i, b s i) 0 := by
  obtain ⟨ρ, hρ, hU⟩ := Metric.eventually_nhds_iff_ball.1 hq.eventually_analyticAt
  have ha : AnalyticAt ℂ (fun w => q (0, w)) 0 := hq.comp_of_eq (by fun_prop) rfl
  have hiso : ∀ᶠ w in 𝓝[≠] (0 : ℂ), q (0, w) ≠ 0 :=
    ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
      hne (analyticOrderAt_eq_top.2 h)
  obtain ⟨r, hr, hrw⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 hiso).and (ball_mem_nhds (0 : ℂ) hρ))
  have hmem : ∀ w ∈ closedBall (0 : ℂ) r, ((0 : ℂ), w) ∈ ball (0 : ℂ × ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero]
    exact max_lt hρ (mem_ball_zero_iff.1 (hrw hw).2)
  obtain ⟨W, hW, h0W, m, b, hb, hb', -, hprod⟩ := FurtherTheory.exists_zeros_differentiableOn_prod
    (U := ball (0 : ℂ × ℂ) ρ ∩ {p | ‖p.2‖ < r}) (q := q) (y₀ := 0) (r := r / 2)
    (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const))
    (fun p hp => (hU p hp.1).differentiableAt.differentiableWithinAt) (half_pos hr)
    (fun w hw => ⟨hmem w (closedBall_subset_closedBall (half_le_self hr.le) hw),
      (mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self hr)⟩)
    (fun w hw => (hrw (closedBall_subset_closedBall (half_le_self hr.le)
      (sphere_subset_closedBall hw))).1 (ne_of_mem_sphere hw (half_pos hr).ne'))
  have hbr : ∀ s ∈ W, ∀ i, b s i ∈ closedBall (0 : ℂ) r := fun s hs i =>
    mem_closedBall_zero_iff.2 (hb s hs i).2.1.2.le
  have hb0 : ∀ i, b 0 i = 0 := fun i => by
    by_contra h
    exact (hrw (hbr 0 h0W i)).1 h (hb 0 h0W i).2.2
  have hlim : ∀ i, Tendsto (fun s => b s i) (𝓝 0) (𝓝 0) := fun i => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : IsCompact (closedBall (0 : ℂ) r \ ball 0 ε) :=
      (isCompact_closedBall 0 r).diff isOpen_ball
    filter_upwards [hW.mem_nhds h0W, hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
      (P := fun s w => q (s, w) ≠ 0) fun w hw =>
        (hU _ (hmem w hw.1)).continuousAt.eventually_ne ((hrw hw.1).1 fun h => hw.2 (by
          rw [mem_singleton_iff] at h
          simpa [h] using hε))] with s hs hs'
    by_contra hlt
    exact hs' _ ⟨hbr s hs i, hlt⟩ (hb s hs i).2.2
  refine ⟨m, b, ?_, hlim, ?_, ?_⟩
  · rintro rfl
    exact (hb' 0 h0W 0 (mem_closedBall_self (half_pos hr).le) h0).elim fun i _ => i.elim0
  · filter_upwards [hW.mem_nhds h0W] with s hs i using (hb s hs i).2.2
  · have hE : AnalyticAt ℂ (fun s => ∏ i, Complex.exp (b s i)) 0 :=
      (hprod (fun p => Complex.exp p.2) (by fun_prop)).analyticAt (hW.mem_nhds h0W)
    have hsum : Tendsto (fun s => ∑ i, b s i) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => hlim i
    refine (hE.clog (by simp [hb0])).congr ?_
    have him : ∀ᶠ z in 𝓝 (0 : ℂ), z.im ∈ Ioo (-Real.pi) Real.pi :=
      Complex.continuous_im.continuousAt.eventually_mem
        (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
    filter_upwards [hsum.eventually him] with s hs
    rw [← Complex.exp_sum, Complex.log_exp hs.1 hs.2.le]

/-- **The smallest slope** `p / e` **of the Newton polygon**: if `s = σ ^ e`, the coefficient of the
power `k` is divisible by `σ ^ (p (d - k))`, and for some `k` by no higher power of `σ`. -/
theorem exists_slope {d : ℕ} {c : ℕ → ℂ → ℂ} (hc : ∀ k, AnalyticAt ℂ (c k) 0)
    (hc0 : ∀ k < d, c k 0 = 0) (hne : ∃ k < d, ∃ᶠ s in 𝓝 0, c k s ≠ 0) :
    ∃ (e p k₀ : ℕ) (h : ℕ → ℂ → ℂ), e ≠ 0 ∧ p ≠ 0 ∧ k₀ < d ∧ (∀ k, AnalyticAt ℂ (h k) 0) ∧
      h k₀ 0 ≠ 0 ∧ ∀ k < d, ∀ᶠ σ in 𝓝 0, c k (σ ^ e) = σ ^ (p * (d - k)) * h k σ := by
  classical
  set n : ℕ → ℕ := fun k => analyticOrderNatAt (c k) 0
  set S : Finset ℕ := {k ∈ Finset.range d | analyticOrderAt (c k) 0 ≠ ⊤}
  have hS : S.Nonempty := by
    obtain ⟨k, hk, h⟩ := hne
    exact ⟨k, by simpa [S, hk, analyticOrderAt_eq_top] using h⟩
  obtain ⟨k₀, hk₀, hmin⟩ := S.exists_min_image (fun k => (n k : ℚ) / (d - k : ℕ)) hS
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk₀ hmin
  have he : d - k₀ ≠ 0 := by omega
  have hp : n k₀ ≠ 0 := fun h0 => by
    have h1 : analyticOrderAt (c k₀) 0 = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hk₀.2]
      simpa [n] using h0
    exact (hc k₀).analyticOrderAt_eq_zero.1 h1 (hc0 k₀ hk₀.1)
  have key : ∀ k, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (k = k₀ → h 0 ≠ 0) ∧
      (k < d → ∀ᶠ σ in 𝓝 0, c k (σ ^ (d - k₀)) = σ ^ (n k₀ * (d - k)) * h σ) := by
    intro k
    have hpow : Tendsto (fun σ : ℂ => σ ^ (d - k₀)) (𝓝 0) (𝓝 0) :=
      (continuous_pow _).tendsto' _ _ (zero_pow he)
    by_cases hk : k < d ∧ analyticOrderAt (c k) 0 ≠ ⊤
    · obtain ⟨g, hg, hg0, hcg⟩ := (hc k).analyticOrderAt_ne_top.1 hk.2
      have hle : n k₀ * (d - k) ≤ n k * (d - k₀) := by
        have h1 := hmin k hk
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < d - k₀))
          (by exact_mod_cast (by omega : 0 < d - k))] at h1
        exact_mod_cast h1
      refine ⟨fun σ => σ ^ (n k * (d - k₀) - n k₀ * (d - k)) * g (σ ^ (d - k₀)),
        (analyticAt_id.pow _).mul (hg.comp_of_eq (by fun_prop) (zero_pow he)), ?_, fun _ => ?_⟩
      · rintro rfl
        simpa [zero_pow he] using hg0
      · filter_upwards [hpow.eventually hcg] with σ hσ
        rw [hσ, sub_zero, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, ← pow_mul,
          mul_comm (d - k₀)]
    · refine ⟨0, analyticAt_const, ?_, fun hkd => ?_⟩
      · rintro rfl
        exact absurd hk₀ hk
      · have h0 : ∀ᶠ s in 𝓝 0, c k s = 0 := by
          rw [← analyticOrderAt_eq_top]
          by_contra h
          exact hk ⟨hkd, h⟩
        filter_upwards [hpow.eventually h0] with σ hσ
        simp [hσ]
  choose h hh hh0 hch using key
  exact ⟨d - k₀, n k₀, k₀, h, he, hp, hk₀.1, hh, hh0 k₀ rfl, hch⟩

open Polynomial in
/-- The order of a polynomial function of degree `d` at a point is less than `d`, or it is a pure
power. -/
theorem exists_order_or_eq_pow {d : ℕ} (h : ℕ → ℂ) {r : ℂ} (hr : r ≠ 0) (v₀ : ℂ) :
    (∃ m < d, analyticOrderAt
      (fun v => ∑ k ∈ Finset.range d, h k * (v₀ + v) ^ k + (v₀ + v) ^ d * r) 0 = m) ∨
      (∀ v, ∑ k ∈ Finset.range d, h k * v ^ k + v ^ d * r = r * (v - v₀) ^ d) ∧
        (v₀ = 0 → ∀ k < d, h k = 0) := by
  set P : ℂ[X] := ∑ k ∈ Finset.range d, C (h k) * X ^ k + C r * X ^ d with hP
  have hPv : ∀ v, P.eval v = ∑ k ∈ Finset.range d, h k * v ^ k + v ^ d * r := fun v => by
    simp [hP, eval_finsetSum, mul_comm r]
  have hlow : (∑ k ∈ Finset.range d, C (h k) * X ^ k).degree < (d : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun k hk => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  have hdeg : P.degree = d := by
    rw [hP, degree_add_eq_right_of_degree_lt (by rwa [degree_C_mul_X_pow d hr]),
      degree_C_mul_X_pow d hr]
  have hlead : P.leadingCoeff = r := by
    rw [hP, leadingCoeff_add_of_degree_lt (by rwa [degree_C_mul_X_pow d hr]),
      leadingCoeff_C_mul_X_pow]
  have hP0 : P ≠ 0 := fun h0 => hr (by rw [← hlead, h0, leadingCoeff_zero])
  obtain ⟨Q, hQ, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 v₀
  set m := P.rootMultiplicity v₀
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
  have hm : m + Q.natDegree = d := by
    have h1 := congrArg natDegree hQ
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v₀)) hQ0, natDegree_pow, natDegree_X_sub_C,
      mul_one, natDegree_eq_of_degree_eq_some hdeg] at h1
    exact h1.symm
  rcases Nat.eq_zero_or_pos Q.natDegree with h0 | h0
  · right
    have hQr : Q = C r := by
      rw [eq_C_of_natDegree_eq_zero h0]
      have h1 := congrArg leadingCoeff hQ
      rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X_sub_C, one_pow, one_mul, hlead] at h1
      rw [h1, leadingCoeff, h0]
    have hmd : m = d := by omega
    rw [hQr, hmd] at hQ
    refine ⟨fun v => by rw [← hPv, hQ]; simp [mul_comm r], ?_⟩
    rintro rfl k hk
    have h1 := congrArg (fun P => coeff P k) hQ
    simpa [hP, coeff_X_pow, hk.ne, hk] using h1
  · left
    refine ⟨m, by omega, ?_⟩
    have hev : ∀ v, ∑ k ∈ Finset.range d, h k * (v₀ + v) ^ k + (v₀ + v) ^ d * r =
        v ^ m * Q.eval (v₀ + v) := fun v => by
      rw [← hPv, hQ]
      simp
    simp only [hev]
    have hQa : AnalyticAt ℂ (fun v => Q.eval (v₀ + v)) 0 :=
      (AnalyticOnNhd.eval_polynomial Q (v₀ + 0) (mem_univ _)).comp_of_eq (by fun_prop) rfl
    exact ((analyticAt_id.pow m).mul hQa).analyticOrderAt_eq_natCast.2
      ⟨_, hQa, fun h1 => hdvd (dvd_iff_isRoot.2 (by simpa using h1)), by simp⟩

/-- The zeros of a polynomial are bounded in terms of its coefficients. -/
theorem norm_le_of_sum_eq_zero {d : ℕ} {a : ℕ → ℂ} {A c : ℝ} {ρ v : ℂ} (hc : 0 < c)
    (ha : ∑ k ∈ Finset.range d, ‖a k‖ ≤ A) (hρ : c ≤ ‖ρ‖)
    (h : ∑ k ∈ Finset.range d, a k * v ^ k + v ^ d * ρ = 0) : ‖v‖ ≤ 1 + A / c := by
  have hA : 0 ≤ A := (Finset.sum_nonneg fun k _ => norm_nonneg (a k)).trans ha
  by_contra! hlt
  have h1 : 1 < ‖v‖ := (le_add_of_nonneg_right (by positivity)).trans_lt hlt
  cases d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] at h
    rw [h, norm_zero] at hρ
    exact hc.not_ge hρ
  | succ d =>
    have h2 : ‖v‖ ^ (d + 1) * c ≤ A * ‖v‖ ^ d := by
      calc ‖v‖ ^ (d + 1) * c ≤ ‖v ^ (d + 1) * ρ‖ := by
            rw [norm_mul, norm_pow]
            gcongr
        _ = ‖∑ k ∈ Finset.range (d + 1), a k * v ^ k‖ := by
            rw [eq_neg_of_add_eq_zero_right h, norm_neg]
        _ ≤ ∑ k ∈ Finset.range (d + 1), ‖a k‖ * ‖v‖ ^ d := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            rw [norm_mul, norm_pow]
            gcongr
            · exact h1.le
            · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        _ ≤ A * ‖v‖ ^ d := by
            rw [← Finset.sum_mul]
            gcongr
    have h3 : ‖v‖ * c ≤ A := by
      have h4 : 0 < ‖v‖ ^ d := by positivity
      refine le_of_mul_le_mul_right ?_ h4
      calc ‖v‖ * c * ‖v‖ ^ d = ‖v‖ ^ (d + 1) * c := by ring
        _ ≤ _ := h2
    have h5 : ‖v‖ ≤ A / c := (le_div_iff₀ hc).2 h3
    linarith

/-- In the coordinates `s = σ ^ e`, `w = σ ^ p v` of the smallest slope the zeros near the origin
have bounded `v`, and they are the zeros of the equation divided by `σ ^ (p d)`. -/
theorem exists_eventually_rescale {d e p : ℕ} {q r : ℂ × ℂ → ℂ} {c h : ℕ → ℂ → ℂ}
    (hr : AnalyticAt ℂ r 0) (hr0 : r 0 ≠ 0) (hh : ∀ k, AnalyticAt ℂ (h k) 0)
    (hq : ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), q y = ∑ k ∈ Finset.range d, c k y.1 * y.2 ^ k + y.2 ^ d * r y)
    (hch : ∀ k < d, ∀ᶠ σ in 𝓝 0, c k (σ ^ e) = σ ^ (p * (d - k)) * h k σ) :
    ∃ R : ℝ, ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), ∀ σ, σ ≠ 0 → σ ^ e = y.1 → q y = 0 → ‖y.2 / σ ^ p‖ ≤ R ∧
      ∑ k ∈ Finset.range d, h k σ * (y.2 / σ ^ p) ^ k + (y.2 / σ ^ p) ^ d * r y = 0 := by
  set A : ℝ := ∑ k ∈ Finset.range d, ‖h k 0‖ + 1
  have hσ : ∀ᶠ σ in 𝓝 (0 : ℂ), (∀ k < d, c k (σ ^ e) = σ ^ (p * (d - k)) * h k σ) ∧
      ∑ k ∈ Finset.range d, ‖h k σ‖ < A := by
    refine Eventually.and ((Set.finite_lt_nat d).eventually_all.2 hch) ?_
    have hcont : ContinuousAt (fun σ => ∑ k ∈ Finset.range d, ‖h k σ‖) 0 :=
      tendsto_finsetSum _ fun k _ => (hh k).continuousAt.norm
    exact hcont.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hδσ⟩ := Metric.eventually_nhds_iff_ball.1 hσ
  refine ⟨1 + A / (‖r 0‖ / 2), ?_⟩
  have hrn : 0 < ‖r 0‖ / 2 := half_pos (norm_pos_iff.2 hr0)
  filter_upwards [hq, hr.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self
    (norm_pos_iff.2 hr0))), continuous_fst.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖(0 : ℂ × ℂ).1‖ < δ ^ e by simpa using pow_pos hδ e))] with y hy hry hyδ σ hσ0 hσe hqy
  have hσδ : ‖σ‖ < δ := lt_of_pow_lt_pow_left₀ e hδ.le (by rwa [← norm_pow, hσe])
  obtain ⟨h1, h2⟩ := hδσ σ (mem_ball_zero_iff.2 hσδ)
  have hv : y.2 = σ ^ p * (y.2 / σ ^ p) := by field_simp
  set v := y.2 / σ ^ p
  have h3 : ∑ k ∈ Finset.range d, h k σ * v ^ k + v ^ d * r y = 0 := by
    have h4 : σ ^ (p * d) * (∑ k ∈ Finset.range d, h k σ * v ^ k + v ^ d * r y) = 0 := by
      rw [← hqy, hy, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [← hσe, h1 k hk', hv, mul_pow, ← pow_mul]
        have h5 : σ ^ (p * d) = σ ^ (p * (d - k)) * σ ^ (p * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk'.le]
        rw [h5]
        ring
      · rw [hv, mul_pow, ← pow_mul]
        ring
    exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hσ0)
  exact ⟨norm_le_of_sum_eq_zero hrn h2.le hry.le h3, h3⟩

/-- The induction step for common zeros, if the zeros of `q` have sum zero. -/
theorem exists_curve_of_sum_eq_zero {ι : Type*} {d : ℕ}
    (ih : ∀ m < d, ∀ {F : ι → ℂ × ℂ → ℂ} {q : ℂ × ℂ → ℂ}, (∀ i, AnalyticAt ℂ (F i) 0) →
      AnalyticAt ℂ q 0 → analyticOrderAt (fun w => q (0, w)) 0 = m →
      (∃ᶠ y in 𝓝 (0 : ℂ × ℂ), y.1 ≠ 0 ∧ q y = 0 ∧ ∀ i, F i y = 0) →
      ∃ (N : ℕ) (β : ℂ → ℂ), N ≠ 0 ∧ AnalyticAt ℂ β 0 ∧ β 0 = 0 ∧
        ∀ i, ∀ᶠ s in 𝓝 0, F i (s ^ N, β s) = 0)
    {F : ι → ℂ × ℂ → ℂ} {q : ℂ × ℂ → ℂ} (hF : ∀ i, AnalyticAt ℂ (F i) 0) (hq : AnalyticAt ℂ q 0)
    (hd : analyticOrderAt (fun w => q (0, w)) 0 = d)
    (hfr : ∃ᶠ y in 𝓝 (0 : ℂ × ℂ), y.1 ≠ 0 ∧ q y = 0 ∧ ∀ i, F i y = 0) {m : ℕ} (hm : m ≠ 0)
    {b : ℂ → Fin m → ℂ} (hb : ∀ i, Tendsto (fun s => b s i) (𝓝 0) (𝓝 0))
    (hbq : ∀ᶠ s in 𝓝 0, ∀ i, q (s, b s i) = 0) (hsum : ∀ᶠ s in 𝓝 0, ∑ i, b s i = 0) :
    ∃ (N : ℕ) (β : ℂ → ℂ), N ≠ 0 ∧ AnalyticAt ℂ β 0 ∧ β 0 = 0 ∧
      ∀ i, ∀ᶠ s in 𝓝 0, F i (s ^ N, β s) = 0 := by
  obtain ⟨c, r, hc, hc0, hr, hr0, hcr⟩ := exists_expansion d hq hd
  by_cases hall : ∀ k < d, ∀ᶠ s in 𝓝 0, c k s = 0
  · -- all zeros lie on the axis
    refine ⟨1, 0, one_ne_zero, analyticAt_const, rfl, fun i => ?_⟩
    have ha : AnalyticAt ℂ (fun s => F i (s, 0)) 0 := (hF i).comp_of_eq (by fun_prop) rfl
    have hz : ∀ᶠ s in 𝓝 (0 : ℂ), F i (s, 0) = 0 := by
      rw [← ha.frequently_zero_iff_eventually_zero, frequently_nhdsWithin_iff]
      have h1 := hfr.and_eventually (hcr.and ((hr.continuousAt.eventually_ne hr0).and
        ((continuous_fst.tendsto (0 : ℂ × ℂ)).eventually
          ((Set.finite_lt_nat d).eventually_all.2 hall))))
      refine (continuous_fst.tendsto (0 : ℂ × ℂ)).frequently (h1.mono ?_)
      rintro ⟨s, w⟩ ⟨⟨hs, hqy, hFy⟩, hy, hry, hcy⟩
      have h2 : w = 0 := by
        rw [hqy, Finset.sum_eq_zero fun k hk => by
          rw [hcy k (Finset.mem_range.1 hk), zero_mul], zero_add] at hy
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hy.symm).resolve_right hry)
      exact ⟨by simpa [h2] using hFy i, hs⟩
    simpa using hz
  push Not at hall
  obtain ⟨e, p, k₀, h, he, hp, hk₀, hh, hh0, hch⟩ := exists_slope hc hc0 hall
  obtain ⟨R, hR⟩ := exists_eventually_rescale hr hr0 hh hcr hch
  set Φ : ℂ × ℂ → ℂ × ℂ := fun y => (y.1 ^ e, y.1 ^ p * y.2)
  have hΦ0 : ∀ v, Φ (0, v) = 0 := fun v => by simp [Φ, he, hp]
  have hΦ : ∀ y, AnalyticAt ℂ Φ y := fun y =>
    (analyticAt_fst.pow e).prod ((analyticAt_fst.pow p).mul analyticAt_snd)
  have hΦσ : ∀ σ : ℂ, σ ≠ 0 → ∀ y : ℂ × ℂ, σ ^ e = y.1 → Φ (σ, y.2 / σ ^ p) = y := fun σ hσ y hy =>
    Prod.ext hy (by simp only [Φ]; field_simp)
  set Q : ℂ × ℂ → ℂ := fun y => ∑ k ∈ Finset.range d, h k y.1 * y.2 ^ k + y.2 ^ d * r (Φ y)
  have hQ : ∀ v, AnalyticAt ℂ Q (0, v) := fun v => by
    refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun k _ => ?_) ?_
    · exact ((hh k).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow k)
    · exact (analyticAt_snd.pow d).mul (hr.comp_of_eq (hΦ _) (hΦ0 v))
  have hQ0 : ∀ v, Q (0, v) = ∑ k ∈ Finset.range d, h k 0 * v ^ k + v ^ d * r 0 := fun v => by
    simp only [Q, hΦ0]
  -- common zeros accumulate over `0` in the new coordinates
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ∃ᶠ y in 𝓝 ((0 : ℂ), v₀), y.1 ≠ 0 ∧ Q y = 0 ∧ ∀ i, F i (Φ y) = 0 := by
    by_contra! hcon
    have h1 := (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℂ)) (P := fun σ v => ¬ (σ ≠ 0 ∧ Q (σ, v) = 0 ∧ ∀ i, F i (Φ (σ, v)) = 0))
      fun v _ => by simpa using hcon v
    obtain ⟨δ, hδ, hδσ⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨y, ⟨hy1, hqy, hFy⟩, hyR, hyδ⟩ := (hfr.and_eventually (hR.and
      (continuous_fst.continuousAt.norm.eventually (gt_mem_nhds
        (show ‖(0 : ℂ × ℂ).1‖ < δ ^ e by simpa using pow_pos hδ e))))).exists
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq y.1 (Nat.pos_of_ne_zero he)
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      exact hy1 (by rw [← hσ, zero_pow he])
    have hσδ : ‖σ‖ < δ := lt_of_pow_lt_pow_left₀ e hδ.le (by rwa [← norm_pow, hσ])
    obtain ⟨h2, h3⟩ := hyR σ hσ0 hσ hqy
    refine hδσ σ (mem_ball_zero_iff.2 hσδ) _ (mem_closedBall_zero_iff.2 h2) ⟨hσ0, ?_, fun i => ?_⟩
    · simpa only [Q, hΦσ σ hσ0 y hσ] using h3
    · rw [hΦσ σ hσ0 y hσ, hFy]
  rcases exists_order_or_eq_pow (d := d) (fun k => h k 0) hr0 v₀ with
    ⟨m', hm', hord⟩ | ⟨hpow, hzero⟩
  · -- the order drops
    have hT : AnalyticAt ℂ (fun y : ℂ × ℂ => (y.1, v₀ + y.2)) 0 :=
      analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
    obtain ⟨N, β, hN, hβ, -, hβF⟩ := ih m' hm'
      (F := fun i y => F i (Φ (y.1, v₀ + y.2))) (q := fun y => Q (y.1, v₀ + y.2))
      (fun i => (hF i).comp_of_eq ((hΦ _).comp_of_eq hT rfl) (hΦ0 _))
      ((hQ v₀).comp_of_eq hT (by simp)) (by simpa only [hQ0] using hord) (by
        have h1 : Tendsto (fun y : ℂ × ℂ => (y.1, y.2 - v₀)) (𝓝 (0, v₀)) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        exact h1.frequently (hv₀.mono fun y hy => by simpa using hy))
    refine ⟨N * e, fun τ => (τ ^ N) ^ p * (v₀ + β τ), mul_ne_zero hN he, by fun_prop,
      by simp [hN, hp], fun i => ?_⟩
    filter_upwards [hβF i] with τ hτ
    simpa only [Φ, pow_mul] using hτ
  · -- else all zeros have the same leading coefficient, which is zero
    have hv : ∀ i, Tendsto (fun σ => b (σ ^ e) i / σ ^ p) (𝓝[≠] 0) (𝓝 v₀) := fun i => by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hK : IsCompact (closedBall (0 : ℂ) R \ ball v₀ ε) :=
        (isCompact_closedBall 0 R).diff isOpen_ball
      have h1 := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
        (P := fun s w => Q (s, w) ≠ 0) fun w hw => (hQ w).continuousAt.eventually_ne (by
          rw [hQ0, hpow]
          refine mul_ne_zero hr0 (pow_ne_zero _ (sub_ne_zero.2 fun h => hw.2 ?_))
          simpa [h] using hε)
      have hpe : Tendsto (fun σ : ℂ => σ ^ e) (𝓝 0) (𝓝 0) :=
        (continuous_pow e).tendsto' _ _ (zero_pow he)
      have h2 : Tendsto (fun σ => (σ ^ e, b (σ ^ e) i)) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
        hpe.prodMk_nhds ((hb i).comp hpe)
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (h2.eventually hR),
        nhdsWithin_le_nhds (hpe.eventually hbq), self_mem_nhdsWithin] with σ h3 h4 h5 hσ
      obtain ⟨h6, h7⟩ := h4 σ hσ rfl (h5 i)
      by_contra hlt
      refine h3 _ ⟨mem_closedBall_zero_iff.2 h6, hlt⟩ ?_
      simpa only [Q, hΦσ σ hσ (σ ^ e, b (σ ^ e) i) rfl] using h7
    have h1 : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 (∑ _i : Fin m, v₀)) := by
      refine (tendsto_finsetSum Finset.univ fun i _ => hv i).congr' ?_
      have hpe : Tendsto (fun σ : ℂ => σ ^ e) (𝓝 0) (𝓝 0) :=
        (continuous_pow e).tendsto' _ _ (zero_pow he)
      filter_upwards [nhdsWithin_le_nhds (hpe.eventually hsum)] with σ hσ
      rw [← Finset.sum_div, hσ, zero_div]
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    have h3 : v₀ = 0 := by simpa [hm] using h2
    exact absurd (hzero h3 k₀ hk₀) hh0

/-- **One branch through common zeros**, in terms of the order of one of the functions. -/
theorem exists_curve_of_order {ι : Type*} (d : ℕ) : ∀ {F : ι → ℂ × ℂ → ℂ} {q : ℂ × ℂ → ℂ},
    (∀ i, AnalyticAt ℂ (F i) 0) → AnalyticAt ℂ q 0 → analyticOrderAt (fun w => q (0, w)) 0 = d →
    (∃ᶠ y in 𝓝 (0 : ℂ × ℂ), y.1 ≠ 0 ∧ q y = 0 ∧ ∀ i, F i y = 0) →
    ∃ (N : ℕ) (β : ℂ → ℂ), N ≠ 0 ∧ AnalyticAt ℂ β 0 ∧ β 0 = 0 ∧
      ∀ i, ∀ᶠ s in 𝓝 0, F i (s ^ N, β s) = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F q hF hq hd hfr
  have h0 : q 0 = 0 := by
    by_contra hne
    exact hfr ((hq.continuousAt.eventually_ne hne).mono fun y hy h => hy h.2.1)
  have ha : AnalyticAt ℂ (fun w => q (0, w)) 0 := hq.comp_of_eq (by fun_prop) rfl
  obtain ⟨m, b, hm, hb, hbq, hsum⟩ := exists_roots hq h0 (by simp [hd])
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  set a : ℂ → ℂ := fun s => (∑ i, b s i) / m
  have haa : AnalyticAt ℂ a 0 := hsum.div analyticAt_const hm'
  have hb0 : ∀ i, b 0 i = 0 := fun i =>
    tendsto_nhds_unique (tendsto_pure_nhds _ _) ((hb i).mono_left (pure_le_nhds 0))
  have ha0 : a 0 = 0 := by simp [a, hb0]
  have hT : AnalyticAt ℂ (fun y : ℂ × ℂ => (y.1, y.2 + a y.1)) 0 :=
    analyticAt_fst.prod (analyticAt_snd.add (haa.comp_of_eq analyticAt_fst rfl))
  have hT0 : ((0 : ℂ × ℂ).1, (0 : ℂ × ℂ).2 + a (0 : ℂ × ℂ).1) = 0 := by simp [ha0]
  obtain ⟨N, β, hN, hβ, hβ0, hβF⟩ := exists_curve_of_sum_eq_zero ih
    (F := fun i y => F i (y.1, y.2 + a y.1)) (q := fun y => q (y.1, y.2 + a y.1))
    (fun i => (hF i).comp_of_eq hT hT0) (hq.comp_of_eq hT hT0) (by simpa [ha0] using hd) (by
      have h1 : Tendsto (fun y : ℂ × ℂ => (y.1, y.2 - a y.1)) (𝓝 0) (𝓝 0) := by
        have h2 : ContinuousAt (fun y : ℂ × ℂ => (y.1, y.2 - a y.1)) 0 :=
          (analyticAt_fst.prod (analyticAt_snd.sub
            (haa.comp_of_eq analyticAt_fst rfl))).continuousAt
        simpa [ContinuousAt, ha0, ← Prod.zero_eq_mk] using h2
      exact h1.frequently (hfr.mono fun y hy => by simpa using hy)) hm
    (b := fun s i => b s i - a s)
    (fun i => by simpa [ha0] using (hb i).sub haa.continuousAt.tendsto)
    (by simpa using hbq) (Eventually.of_forall fun s => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [a]
      field_simp
      ring)
  exact ⟨N, fun τ => β τ + a (τ ^ N), hN, hβ.add (haa.comp_of_eq (by fun_prop) (zero_pow hN)),
    by simp [hβ0, hN, ha0], hβF⟩

/-- A holomorphic function on a disc which is not zero has finite order at the centre. -/
theorem analyticOrderAt_ne_top_of_ne_zero {f : ℂ → ℂ} {ρ : ℝ} (hf : DifferentiableOn ℂ f (ball 0 ρ))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (hfw : f w ≠ 0) : analyticOrderAt f 0 ≠ ⊤ := fun htop =>
  hfw ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self (pos_of_mem_ball hw))
    (analyticOrderAt_eq_top.1 htop) hw)

/-- **One branch through common zeros.** If common zeros of holomorphic functions of two variables,
not on the axis where the last coordinate vanishes, accumulate at the origin, a holomorphic curve
of common zeros goes through the origin, on which this coordinate is a power of the parameter. -/
theorem exists_planeCurve {ι : Type*} {F : ι → ℂ × ℂ → ℂ} (hF : ∀ i, AnalyticAt ℂ (F i) 0)
    (h : ∃ᶠ p in 𝓝 (0 : ℂ × ℂ), p.2 ≠ 0 ∧ ∀ i, F i p = 0) :
    ∃ (N : ℕ) (β : ℂ → ℂ), N ≠ 0 ∧ AnalyticAt ℂ β 0 ∧ β 0 = 0 ∧
      ∀ i, ∀ᶠ s in 𝓝 0, F i (β s, s ^ N) = 0 := by
  have hsw : AnalyticAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) 0 := analyticAt_snd.prod analyticAt_fst
  have hG : ∀ i, AnalyticAt ℂ (fun y : ℂ × ℂ => F i y.swap) 0 := fun i =>
    (hF i).comp_of_eq hsw rfl
  by_cases hall : ∀ i, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), F i p = 0
  · refine ⟨1, 0, one_ne_zero, analyticAt_const, rfl, fun i => ?_⟩
    have h1 : Tendsto (fun s : ℂ => ((0 : ℂ), s ^ 1)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h1.eventually (hall i)
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  obtain ⟨ρ, hρ, hU⟩ := Metric.eventually_nhds_iff_ball.1 (hF i₀).eventually_analyticAt
  have hd : DifferentiableOn ℂ (F i₀) (ball 0 ρ) := fun p hp =>
    (hU p hp).differentiableAt.differentiableWithinAt
  obtain ⟨p₁, hp₁F, hp₁⟩ := (hi₀.and_eventually (ball_mem_nhds 0 hρ)).exists
  have hmem : ∀ {w s : ℂ}, (w, s) ∈ ball (0 : ℂ × ℂ) ρ ↔ w ∈ ball (0 : ℂ) ρ ∧ s ∈ ball (0 : ℂ) ρ :=
    fun {w s} => by simp only [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
  have hp₁' : p₁.1 ∈ ball (0 : ℂ) ρ ∧ p₁.2 ∈ ball (0 : ℂ) ρ := hmem.1 hp₁
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_ne_top_of_ne_zero
    (f := fun s => F i₀ (p₁.1, s)) (hd.comp (by fun_prop) fun s hs => hmem.2 ⟨hp₁'.1, hs⟩) hp₁'.2
    hp₁F)
  obtain ⟨k, q, hq, ⟨x, hx, hqx⟩, hqk⟩ := FurtherTheory.exists_eq_pow_snd_mul isOpen_ball
    (fun p hp => hmem.2 ⟨(hmem.1 hp).1, mem_ball_self hρ⟩)
    (hmem.2 ⟨hp₁'.1, mem_ball_self hρ⟩) n hd hn.symm
  obtain ⟨d, hd'⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_ne_top_of_ne_zero
    (f := fun w => q (w, 0)) (hq.comp (by fun_prop) fun w hw => hmem.2 ⟨hw, mem_ball_self hρ⟩)
    (hmem.1 hx).1 hqx)
  have hqa : AnalyticAt ℂ q 0 := StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn
    isOpen_ball hq 0 (mem_ball_self hρ)
  refine exists_curve_of_order d hG (hqa.comp_of_eq hsw rfl) hd'.symm ?_
  have h1 : Tendsto (Prod.swap : ℂ × ℂ → ℂ × ℂ) (𝓝 0) (𝓝 0) := continuous_swap.tendsto' _ _ rfl
  refine h1.frequently ((h.and_eventually (ball_mem_nhds 0 hρ)).mono ?_)
  rintro p ⟨⟨hp2, hpF⟩, hp⟩
  have h2 := hqk p hp
  rw [hpF i₀] at h2
  exact ⟨hp2, (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero k hp2), hpF⟩

end FurtherNotions.VanishingCycles
