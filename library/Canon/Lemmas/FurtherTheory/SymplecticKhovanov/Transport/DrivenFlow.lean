/-
Smooth flows of fields of linear growth over a parameter that moves with constant speed.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Analysis.FlowOrbit
import Mathlib.Analysis.ODE.Gronwall

/-!
# Flows of linear growth

A field `X (b, y)` on a normed space depends on a parameter `b`, which moves with constant
velocity `e`; time and genuine parameters are both coordinates of `b`.  If the field grows at most
linearly in `y`, locally uniformly in `b`, then it has a flow for all times, and this flow is
smooth in all variables.

## Main result

* `SeidelSmith.Transport.exists_drivenFlow`: the flow.
-/

open Set Filter Metric Topology
open scoped ContDiff NNReal

namespace SeidelSmith.Transport

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve whose speed is at most a multiple of one plus its norm grows at most exponentially. -/
theorem norm_le_of_speed {u u' : ℝ → E} {C T : ℝ} (hC : 0 ≤ C)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hs : ∀ t, |t| ≤ T → ‖u' t‖ ≤ C * (1 + ‖u t‖)) {t : ℝ}
    (ht : |t| ≤ T) : ‖u t‖ ≤ (1 + ‖u 0‖) * Real.exp (C * T) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have key : ∀ v v' : ℝ → E, (∀ s, HasDerivAt v (v' s) s) →
      (∀ s, |s| ≤ T → ‖v' s‖ ≤ C * (1 + ‖v s‖)) → ∀ s ∈ Icc 0 T,
      ‖v s‖ ≤ (1 + ‖v 0‖) * Real.exp (C * T) := fun v v' hv hv' s hs => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := v) (f' := v') (δ := ‖v 0‖) (K := C)
      (ε := C) (a := 0) (b := T) (fun r _ => (hv r).continuousAt.continuousWithinAt)
      (fun r _ => (hv r).hasDerivWithinAt) le_rfl
      (fun r hr => (hv' r (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)).trans_eq (by ring)) s hs
    rw [sub_zero] at h
    refine h.trans ?_
    have h1 : Real.exp (C * s) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hC)
    have h2 : 1 ≤ Real.exp (C * T) := Real.one_le_exp (by positivity)
    rcases eq_or_ne C 0 with h0 | h0
    · simp [h0, gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 h0, div_self h0]
      nlinarith [norm_nonneg (v 0)]
  rcases le_total 0 t with h | h
  · exact key u u' hu hs t ⟨h, (le_abs_self t).trans ht⟩
  · have h1 := key (fun s => u (-s)) (fun s => -u' (-s))
      (fun s => by simpa [Function.comp_def] using (hu (-s)).scomp s (hasDerivAt_neg s))
      (fun s hs' => by simpa using hs (-s) (by rwa [abs_neg])) (-t)
      ⟨by linarith, (neg_le_abs t).trans ht⟩
    simpa using h1

/-- **Flows of linear growth.**  A smooth field `X (b, y)` that grows at most linearly in `y` has,
while the parameter moves with the constant velocity `e`, a flow for all times that is smooth in all
variables. -/
theorem exists_drivenFlow [FiniteDimensional ℝ E] (e : B) {X : B × E → E} (hX : ContDiff ℝ ∞ X)
    {c : B → ℝ} (hc : Continuous c) (hb : ∀ b y, ‖X (b, y)‖ ≤ c b * (1 + ‖y‖)) :
    ∃ Θ : ℝ → B → E → E, ContDiff ℝ ∞ (fun p : ℝ × B × E => Θ p.1 p.2.1 p.2.2) ∧
      (∀ b y, Θ 0 b y = y) ∧
      (∀ t b y, HasDerivAt (fun s => Θ s b y) (X (b + t • e, Θ t b y)) t) ∧
      ∀ s t b y, Θ (s + t) b y = Θ s (b + t • e) (Θ t b y) := by
  have hPB : ProperSpace B := FiniteDimensional.proper ℝ B
  have hc0 : ∀ b, 0 ≤ c b := fun b => by
    simpa using (norm_nonneg _).trans (hb b 0)
  -- the field and its truncations
  let V : B × E → B × E := fun z => (e, X z)
  have hV : ContDiff ℝ ∞ V := contDiff_const.prodMk hX
  let ψ : ∀ n : ℕ, ContDiffBump (0 : B × E) := fun n =>
    ⟨n + 1, n + 2, by positivity, by linarith⟩
  have hψ1 : ∀ (n : ℕ) z, ‖z‖ ≤ n → ψ n z = 1 := fun n z hz =>
    (ψ n).one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact hz.trans (by simp [ψ]))
  let Vn : ℕ → B × E → B × E := fun n z => (e, ψ n z • X z)
  have hVn : ∀ n, ContDiff ℝ ∞ (Vn n) := fun n => contDiff_const.prodMk ((ψ n).contDiff.smul hX)
  have hflow : ∀ n, ∃ Φ : ℝ → B × E → B × E, ContDiff ℝ ∞ (fun p : ℝ × (B × E) => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ ∀ t x, HasDerivAt (fun s => Φ s x) (Vn n (Φ t x)) t := by
    intro n
    have hs : HasCompactSupport fun z => ((0 : B), ψ n z • X z) :=
      (ψ n).hasCompactSupport.mono fun z hz => by
        rw [Function.mem_support] at hz ⊢
        intro h0
        exact hz (by simp [h0])
    obtain ⟨K, C, hK, hC⟩ := SmoothFlow.exists_lipschitzWith_bound
      ((contDiff_const.prodMk ((ψ n).contDiff.smul hX)).of_le (by simp)) hs
    have e1 : ∀ z, Vn n z = (e, 0) + ((0 : B), ψ n z • X z) := fun z => by simp [Vn]
    obtain ⟨Φ, h1, h2, h3, -⟩ := SmoothFlow.exists_contDiff_flow_of_bounded (hVn n)
      (K := K) (C := ‖((e, 0) : B × E)‖₊ + C)
      (LipschitzWith.of_dist_le_mul fun x y => by
        rw [e1, e1, dist_add_left]
        exact hK.dist_le_mul x y)
      (fun z => by
        rw [e1]
        push_cast
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hC z)))
    exact ⟨Φ, h1, h2, h3⟩
  choose Φ hΦs hΦ0 hΦ using hflow
  have hfst : ∀ n t z, (Φ n t z).1 = z.1 + t • e := fun n t z => by
    have hd : ∀ s, HasDerivAt (fun s => (Φ n s z).1 - s • e) 0 s := fun s => by
      refine (((hΦ n s z).hasFDerivAt.fst).hasDerivAt.sub
        ((hasDerivAt_id s).smul_const e)).congr_deriv ?_
      simp [Vn]
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp only [hΦ0, zero_smul, sub_zero] at h
    exact sub_eq_iff_eq_add.1 h
  -- all truncated flows have the same bounds
  have hbound : ∀ T r : ℝ, ∃ ρ : ℝ, ∀ n t z, |t| ≤ T → ‖z‖ ≤ r → ‖Φ n t z‖ ≤ ρ := by
    intro T r
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : B) (r + T * ‖e‖)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨r + T * ‖e‖ + (1 + r) * Real.exp (|C| * T), fun n t z ht hz => ?_⟩
    have hT : 0 ≤ T := (abs_nonneg t).trans ht
    have hr : 0 ≤ r := (norm_nonneg z).trans hz
    have hb1 : ∀ s, |s| ≤ T → ‖z.1 + s • e‖ ≤ r + T * ‖e‖ := fun s hs => by
      refine (norm_add_le _ _).trans (add_le_add ((norm_fst_le z).trans hz) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg e)
    have h2 := norm_le_of_speed (u := fun s => (Φ n s z).2)
      (u' := fun s => ψ n (Φ n s z) • X (Φ n s z)) (C := |C|) (T := T) (abs_nonneg C)
      (fun s => ((hΦ n s z).hasFDerivAt.snd).hasDerivAt.congr_deriv (by simp [Vn]))
      (fun s hs => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ψ n).nonneg]
        have h3 : ‖X (Φ n s z)‖ ≤ |C| * (1 + ‖(Φ n s z).2‖) := by
          refine (hb (Φ n s z).1 (Φ n s z).2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          rw [hfst]
          have h4 := hC (z.1 + s • e) (mem_closedBall_zero_iff.2 (hb1 s hs))
          rw [Real.norm_eq_abs, abs_of_nonneg (hc0 _)] at h4
          exact h4.trans (le_abs_self C)
        exact (mul_le_of_le_one_left (norm_nonneg _) (ψ n).le_one).trans h3) ht
    simp only [hΦ0] at h2
    have h5 : ‖(Φ n t z).2‖ ≤ (1 + r) * Real.exp (|C| * T) := h2.trans
      (mul_le_mul_of_nonneg_right (add_le_add_right ((norm_snd_le z).trans hz) 1)
        (Real.exp_pos _).le)
    have h8 : ‖(Φ n t z).1‖ ≤ r + T * ‖e‖ := by
      rw [hfst]
      exact hb1 t ht
    rw [Prod.norm_def]
    exact max_le (h8.trans (le_add_of_nonneg_right (by positivity)))
      (h5.trans (le_add_of_nonneg_left (by positivity)))
  choose ρ hρ using hbound
  let N : ℝ → ℝ → ℕ := fun T r => ⌈ρ T r⌉₊
  have hin : ∀ {n : ℕ} {T r t : ℝ} {z : B × E} (m : ℕ), N T r ≤ n → |t| ≤ T → ‖z‖ ≤ r →
      Vn n (Φ m t z) = V (Φ m t z) := fun {n T r t z} m hn ht hz => by
    have h1 : ‖Φ m t z‖ ≤ n := (hρ T r m t z ht hz).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    simp [Vn, V, hψ1 n _ h1]
  have hagree : ∀ {n : ℕ} {T r t : ℝ} {z : B × E}, N T r ≤ n → |t| ≤ T → ‖z‖ ≤ r →
      Φ n t z = Φ (N T r) t z := fun {n T r t z} hn ht hz => by
    have hT : 0 ≤ T := (abs_nonneg t).trans ht
    refine FlowOrbit.eqOn_of_hasDerivWithinAt (F := Vn n) ((hVn n).of_le (by simp))
      (f := fun s => Φ n s z) (g := fun s => Φ (N T r) s z) (a := -T) (b := T) (c := 0)
      ⟨by linarith, hT⟩ (fun s _ => (hΦ n s z).hasDerivWithinAt) (fun s hs => ?_) (by simp [hΦ0])
      (abs_le.1 ht)
    have hs' := abs_le.2 hs
    rw [hin (N T r) hn hs' hz, ← hin (N T r) le_rfl hs' hz]
    exact (hΦ (N T r) s z).hasDerivWithinAt
  let Θ : ℝ → B × E → B × E := fun t z => Φ (N |t| ‖z‖) t z
  have hΘ : ∀ {T r t : ℝ} {z : B × E}, |t| ≤ T → ‖z‖ ≤ r → Θ t z = Φ (N T r) t z :=
    fun {T r t z} ht hz => by
    rw [← hagree (le_max_left (N T r) (N |t| ‖z‖)) ht hz,
      hagree (le_max_right (N T r) (N |t| ‖z‖)) le_rfl le_rfl]
  have hΘs : ContDiff ℝ ∞ fun p : ℝ × (B × E) => Θ p.1 p.2 := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, z₀⟩
    refine (hΦs (N (|t₀| + 1) (‖z₀‖ + 1))).contDiffAt.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ p : ℝ × (B × E) in 𝓝 (t₀, z₀), |p.1| < |t₀| + 1 :=
      (continuous_fst.abs.tendsto (t₀, z₀)).eventually_lt_const (lt_add_one _)
    have h2 : ∀ᶠ p : ℝ × (B × E) in 𝓝 (t₀, z₀), ‖p.2‖ < ‖z₀‖ + 1 :=
      (continuous_snd.norm.tendsto (t₀, z₀)).eventually_lt_const (lt_add_one _)
    filter_upwards [h1, h2] with p hp hp'
    exact hΘ hp.le hp'.le
  have hΘd : ∀ t z, HasDerivAt (fun s => Θ s z) (V (Θ t z)) t := fun t z => by
    have h1 : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 :=
      (continuous_abs.tendsto t).eventually_lt_const (lt_add_one _)
    have ht : |t| ≤ |t| + 1 := (lt_add_one _).le
    rw [hΘ ht le_rfl, ← hin _ le_rfl ht le_rfl]
    refine (hΦ _ t z).congr_of_eventuallyEq ?_
    filter_upwards [h1] with s hs
    exact hΘ hs.le le_rfl
  have hΘ0 : ∀ z, Θ 0 z = z := fun z => hΦ0 _ z
  have hΘ1 : ∀ t b y, Θ t (b, y) = (b + t • e, (Θ t (b, y)).2) := fun t b y =>
    Prod.ext (hfst _ t (b, y)) rfl
  refine ⟨fun t b y => (Θ t (b, y)).2, contDiff_snd.comp hΘs, fun b y => by simp [hΘ0],
    fun t b y => ?_, fun s t b y => ?_⟩
  · have h := ((hΘd t (b, y)).hasFDerivAt.snd).hasDerivAt
    rw [← hΘ1]
    exact h.congr_deriv (by simp [V])
  · have h : (fun s => Θ (s + t) (b, y)) = fun s => Θ s (Θ t (b, y)) :=
      FlowOrbit.eq_of_hasDerivAt (F := V) (hV.of_le (by simp))
        (fun s => (hΘd (s + t) (b, y)).comp_add_const s t) (fun s => hΘd s _) (c := 0)
        (by simp [hΘ0])
    have h1 : Θ (s + t) (b, y) = Θ s (Θ t (b, y)) := congrFun h s
    rw [hΘ1 t b y] at h1
    exact congrArg Prod.snd h1

end SeidelSmith.Transport
