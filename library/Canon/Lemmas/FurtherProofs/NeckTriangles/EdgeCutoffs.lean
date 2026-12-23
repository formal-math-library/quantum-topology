/-
Cut-offs on the strip that vanish near finitely many points and at the ends.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch

/-!
# Cut-offs on the strip

Functions on the strip of finite Dirichlet integral are cut off near finitely many points and for
large times by functions whose gradients have bounded square integral and whose variations along
the edges are bounded by a universal constant, if on each edge there is at most one of the points.

## Main definitions

* `FurtherProofs.NeckTriangles.IsCutoff`: such cut-offs.

## Main results

* `FurtherProofs.NeckTriangles.exists_isCutoff`: there are some.
* `FurtherProofs.NeckTriangles.IsCutoff.tendsto_lintegral`: the gradients of the cut-offs
  contribute nothing against a square-integrable function.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Pinch

/-- **Cut-offs** off the points of `E`, with variation at most `V` along the edges. -/
structure IsCutoff (E : Set (ℝ × ℝ)) (V : ℝ≥0) (ρ : ℕ → ℝ × ℝ → ℝ) : Prop where
  /-- They are continuously differentiable. -/
  contDiff : ∀ n, ContDiff ℝ 1 (ρ n)
  /-- Their values are between zero and one. -/
  mem_Icc : ∀ n q, ρ n q ∈ Icc (0 : ℝ) 1
  /-- They vanish near the points. -/
  eq_zero : ∀ n, ∀ e ∈ E, ρ n =ᶠ[𝓝 e] 0
  /-- About every other point they are at last one. -/
  eq_one : ∀ q ∉ E, ∀ᶠ n in atTop, ρ n =ᶠ[𝓝 q] 1
  /-- The square integrals of the gradients are bounded. -/
  energy_le : ∃ K : ℝ≥0, ∀ n, ∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ ^ 2 ≤ K
  /-- The variations along the edges are bounded. -/
  edge_le : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ᶠ n in atTop, ∫⁻ t, ‖fderiv ℝ (ρ n) (a, t)‖ₑ ≤ V

/-- The gradient of a cut-off is measurable. -/
theorem measurable_enorm_fderiv {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) :
    Measurable fun q => ‖fderiv ℝ ρ q‖ₑ :=
  (hρ.continuous_fderiv one_ne_zero).enorm.measurable

/-- The product of two cut-offs. -/
theorem IsCutoff.mul {E E' : Set (ℝ × ℝ)} {V V' : ℝ≥0} {ρ σ : ℕ → ℝ × ℝ → ℝ}
    (h : IsCutoff E V ρ) (h' : IsCutoff E' V' σ) :
    IsCutoff (E ∪ E') (V + V') fun n q => ρ n q * σ n q := by
  have hle : ∀ n q, ‖fderiv ℝ (fun q => ρ n q * σ n q) q‖ₑ ≤
      ‖fderiv ℝ (ρ n) q‖ₑ + ‖fderiv ℝ (σ n) q‖ₑ := by
    intro n q
    have h1 := ((h.contDiff n).differentiable one_ne_zero q).hasFDerivAt
    have h2 := ((h'.contDiff n).differentiable one_ne_zero q).hasFDerivAt
    have hm : ∀ x ∈ Icc (0 : ℝ) 1, ‖x‖ₑ ≤ 1 := fun x hx => by
      rw [Real.enorm_eq_ofReal hx.1]
      exact ENNReal.ofReal_le_one.2 hx.2
    rw [(h1.fun_mul h2).fderiv]
    refine (enorm_add_le (ρ n q • fderiv ℝ (σ n) q) (σ n q • fderiv ℝ (ρ n) q)).trans ?_
    rw [enorm_smul, enorm_smul, add_comm]
    exact add_le_add (mul_le_of_le_one_left' (hm _ (h'.mem_Icc n q)))
      (mul_le_of_le_one_left' (hm _ (h.mem_Icc n q)))
  refine ⟨fun n => (h.contDiff n).mul (h'.contDiff n), fun n q => ?_, fun n e he => ?_,
    fun q hq => ?_, ?_, fun a ha => ?_⟩
  · exact ⟨mul_nonneg (h.mem_Icc n q).1 (h'.mem_Icc n q).1,
      mul_le_one₀ (h.mem_Icc n q).2 (h'.mem_Icc n q).1 (h'.mem_Icc n q).2⟩
  · rcases he with he | he
    · filter_upwards [h.eq_zero n e he] with q hq
      simp [hq]
    · filter_upwards [h'.eq_zero n e he] with q hq
      simp [hq]
  · filter_upwards [h.eq_one q fun h => hq (Or.inl h), h'.eq_one q fun h => hq (Or.inr h)]
      with n hn hn'
    filter_upwards [hn, hn'] with y hy hy'
    simp [hy, hy']
  · obtain ⟨K, hK⟩ := h.energy_le
    obtain ⟨K', hK'⟩ := h'.energy_le
    refine ⟨2 * K + 2 * K', fun n => ?_⟩
    have hsq : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
      norm_num at h
      rwa [← mul_add]
    calc ∫⁻ q in openStrip, ‖fderiv ℝ (fun q => ρ n q * σ n q) q‖ₑ ^ 2
        ≤ ∫⁻ q in openStrip, (2 * ‖fderiv ℝ (ρ n) q‖ₑ ^ 2 + 2 * ‖fderiv ℝ (σ n) q‖ₑ ^ 2) :=
          lintegral_mono fun q => (pow_le_pow_left' (hle n q) 2).trans (hsq _ _)
      _ = 2 * (∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ ^ 2) +
          2 * (∫⁻ q in openStrip, ‖fderiv ℝ (σ n) q‖ₑ ^ 2) := by
          have m1 := (measurable_enorm_fderiv (h.contDiff n)).pow_const 2
          have m2 := (measurable_enorm_fderiv (h'.contDiff n)).pow_const 2
          rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul _ m1,
            lintegral_const_mul _ m2]
      _ ≤ 2 * K + 2 * K' := add_le_add (mul_le_mul_right (hK n) 2) (mul_le_mul_right (hK' n) 2)
  · filter_upwards [h.edge_le a ha, h'.edge_le a ha] with n hn hn'
    refine (lintegral_mono fun t => hle n (a, t)).trans ?_
    have hm : Measurable fun t => ‖fderiv ℝ (ρ n) (a, t)‖ₑ :=
      (measurable_enorm_fderiv (h.contDiff n)).comp measurable_prodMk_left
    rw [lintegral_add_left hm]
    push_cast
    exact add_le_add hn hn'

/-- The integral of a function that vanishes off a set and is bounded by a constant. -/
theorem lintegral_le_of_support {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    {S : Set X} {c v : ℝ≥0∞} (hS : MeasurableSet S) (h0 : ∀ x ∉ S, f x = 0) (hc : ∀ x, f x ≤ c)
    (hv : μ S ≤ v) : ∫⁻ x, f x ∂μ ≤ c * v := by
  refine (lintegral_mono (g := S.indicator fun _ => c) fun x => ?_).trans ?_
  · by_cases hx : x ∈ S
    · simpa [hx] using hc x
    · simp [hx, h0 x hx]
  · rw [lintegral_indicator_const hS]
    gcongr

/-- The gradient of a bump along an affine map. -/
theorem enorm_fderiv_comp_le {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {L : ℝ}
    (hL : ∀ q, ‖fderiv ℝ φ q‖ ≤ L) (h0 : ∀ q, 2 < ‖q‖ → φ =ᶠ[𝓝 q] 0)
    {T : ℝ × ℝ → ℝ × ℝ} {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ v, ‖A v‖ ≤ c * ‖v‖)
    {q : ℝ × ℝ} (hT : HasFDerivAt T A q) :
    ‖fderiv ℝ (fun y => φ (T y)) q‖ₑ ≤ ENNReal.ofReal (L * c) ∧
      (2 < ‖T q‖ → ‖fderiv ℝ (fun y => φ (T y)) q‖ₑ = 0) := by
  have h := ((hφ.differentiable one_ne_zero (T q)).hasFDerivAt.comp q hT).fderiv
  change fderiv ℝ (fun y => φ (T y)) q = _ at h
  rw [h]
  refine ⟨?_, fun hq => ?_⟩
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hL _) (A.opNorm_le_bound hc hA) (norm_nonneg _) ((norm_nonneg _).trans (hL 0))))
  · simp [(h0 _ hq).fderiv_eq (𝕜 := ℝ), enorm_eq_nnnorm]

/-- **There are cut-offs** off finitely many points of the strip, on each edge at most the one at
the time zero, that vanish for large times. -/
theorem exists_isCutoff : ∃ V : ℝ≥0, ∀ E : Set (ℝ × ℝ), E.Finite →
    E ⊆ {(0, 0), (1, 0)} ∪ openStrip → ∃ ρ, IsCutoff E V ρ ∧
      ∀ n, ∃ R : ℝ, 0 ≤ R ∧ ∀ q : ℝ × ℝ, R < |q.2| → ρ n =ᶠ[𝓝 q] 0 := by
  set φ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφsm : ContDiff ℝ 1 φ := φ.contDiff
  obtain ⟨L, hL⟩ := (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφsm.continuous_fderiv one_ne_zero)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have h0 : ∀ q : ℝ × ℝ, 2 < ‖q‖ → φ =ᶠ[𝓝 q] 0 := fun q hq =>
    notMem_tsupport_iff_eventuallyEq.1 (by
      rw [φ.tsupport_eq, mem_closedBall_zero_iff]; exact not_le.2 hq)
  have h1 : ∀ q : ℝ × ℝ, ‖q‖ < 1 → φ =ᶠ[𝓝 q] 1 := fun q hq =>
    φ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 hq)
  have hN : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hlarge : ∀ {x : ℝ}, 0 < x → ∀ᶠ n : ℕ in atTop, 2 < (n + 1 : ℝ) * x := fun {x} hx =>
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hx).eventually
      (eventually_gt_atTop 2)
  -- the cut-off about one point
  have hpoint : ∀ e : ℝ × ℝ, ∃ ρ, IsCutoff {e} (4 * L).toNNReal ρ ∧
      (e ∈ openStrip → IsCutoff {e} 0 ρ) := by
    intro e
    set T : ℕ → ℝ × ℝ → ℝ × ℝ := fun n q => (n + 1 : ℝ) • (q - e) with hT
    have hTn : ∀ n q, ‖T n q‖ = (n + 1) * dist q e := fun n q => by
      rw [hT, norm_smul, Real.norm_of_nonneg (hN n).le, dist_eq_norm]
    have hTc : ∀ n, Continuous (T n) := fun n => by fun_prop
    set ρ : ℕ → ℝ × ℝ → ℝ := fun n q => 1 - φ (T n q) with hρ
    have hg : ∀ n q, ‖fderiv ℝ (ρ n) q‖ₑ ≤ ENNReal.ofReal (L * (n + 1)) ∧
        (q ∉ closedBall e (2 / (n + 1 : ℝ)) → ‖fderiv ℝ (ρ n) q‖ₑ = 0) := by
      intro n q
      have h := enorm_fderiv_comp_le (T := T n) (q := q) hφsm hL h0 (hN n).le
        (A := (n + 1 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (fun v => by
          simp [norm_smul, abs_of_pos (hN n)]) (((hasFDerivAt_id q).sub_const e).fun_const_smul _)
      have e1 : ‖fderiv ℝ (ρ n) q‖ₑ = ‖fderiv ℝ (fun y => φ (T n y)) q‖ₑ := by
        rw [hρ, fderiv_const_sub, enorm_eq_nnnorm, enorm_eq_nnnorm, nnnorm_neg]
      rw [e1]
      refine ⟨h.1, fun hq => h.2 ?_⟩
      rw [mem_closedBall, not_le, div_lt_iff₀ (hN n)] at hq
      rwa [hTn, mul_comm]
    have hbase : ∀ V : ℝ≥0, (∀ a : ℝ, a = 0 ∨ a = 1 → ∀ᶠ n in atTop,
        ∫⁻ t, ‖fderiv ℝ (ρ n) (a, t)‖ₑ ≤ V) → IsCutoff {e} V ρ := by
      intro V hV
      refine ⟨fun n => ?_, fun n q => ⟨sub_nonneg.2 φ.le_one, sub_le_self _ φ.nonneg⟩,
        fun n e' he' => ?_, fun q hq => ?_, ⟨(16 * L ^ 2).toNNReal, fun n => ?_⟩, hV⟩
      · have hTs : ContDiff ℝ 1 (T n) := by fun_prop
        exact contDiff_const.sub (hφsm.comp hTs)
      · rw [mem_singleton_iff.1 he']
        have h2 : ‖T n e‖ < 1 := by simp [hTn]
        filter_upwards [(hTc n).continuousAt.eventually (h1 _ h2)] with q hq
        simp [hρ, hq]
      · filter_upwards [hlarge (dist_pos.2 fun h => hq (mem_singleton_iff.2 h))] with n hn
        rw [← hTn] at hn
        filter_upwards [(hTc n).continuousAt.eventually (h0 _ hn)] with y hy
        simp [hρ, hy]
      · refine (setLIntegral_le_lintegral _ _).trans ((lintegral_le_of_support
          (S := closedBall e (2 / (n + 1 : ℝ))) measurableSet_closedBall
          (fun q hq => by rw [(hg n q).2 hq]; simp) (fun q => pow_le_pow_left' (hg n q).1 2)
          (v := ENNReal.ofReal ((4 / (n + 1 : ℝ)) ^ 2)) ?_).trans_eq ?_)
        · rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
            Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
        · have := (hN n).ne'
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact congrArg ENNReal.ofReal (by field_simp; norm_num)
    refine ⟨ρ, hbase _ fun a ha => Eventually.of_forall fun n => ?_,
      fun he => hbase _ fun a ha => ?_⟩
    · refine (lintegral_le_of_support (S := closedBall e.2 (2 / (n + 1 : ℝ)))
        measurableSet_closedBall (fun t ht => (hg n (a, t)).2 fun h => ht ?_)
        (fun t => (hg n (a, t)).1) (Real.volume_closedBall _ _).le).trans_eq ?_
      · exact (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 h))
      · have := (hN n).ne'
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact congrArg ENNReal.ofReal (by field_simp; norm_num)
    · have hae : 0 < dist a e.1 := dist_pos.2 fun h => by
        rcases ha with rfl | rfl
        exacts [he.1.1.ne h, he.1.2.ne' h]
      filter_upwards [hlarge hae] with n hn
      refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t => ?_)).le
      refine (hg n (a, t)).2 fun h => ?_
      have h3 := (le_max_left _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 h))
      rw [le_div_iff₀ (hN n)] at h3
      linarith
  -- the cut-off in time
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ, IsCutoff ∅ (4 * L).toNNReal τ ∧
      ∀ n, ∃ R : ℝ, 0 ≤ R ∧ ∀ q : ℝ × ℝ, R < |q.2| → τ n =ᶠ[𝓝 q] 0 := by
    set T : ℕ → ℝ × ℝ → ℝ × ℝ := fun n q => ((0 : ℝ), (n + 1 : ℝ)⁻¹ * q.2) with hT
    have hTn : ∀ n q, ‖T n q‖ = |q.2| / (n + 1) := fun n q => by
      have h2 : 0 ≤ (n + 1 : ℝ)⁻¹ * |q.2| := by positivity
      simp [hT, Prod.norm_def, abs_of_pos (hN n), div_eq_inv_mul, h2]
    have hTc : ∀ n, Continuous (T n) := fun n => by fun_prop
    have hg : ∀ n q, ‖fderiv ℝ (fun y => φ (T n y)) q‖ₑ ≤ ENNReal.ofReal (L * (n + 1 : ℝ)⁻¹) ∧
        (q.2 ∉ closedBall (0 : ℝ) (2 * (n + 1 : ℝ)) → ‖fderiv ℝ (fun y => φ (T n y)) q‖ₑ = 0) := by
      intro n q
      have h := enorm_fderiv_comp_le (T := T n) (q := q) hφsm hL h0 (inv_pos.2 (hN n)).le
        (A := (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (fun v => by
          have h2 : 0 ≤ (n + 1 : ℝ)⁻¹ * |v.2| := by positivity
          simpa [Prod.norm_def, abs_of_pos (hN n), h2] using
            mul_le_mul_of_nonneg_left (norm_snd_le v) (inv_pos.2 (hN n)).le)
        ((hasFDerivAt_const (0 : ℝ) q).prodMk (hasFDerivAt_snd.const_mul _))
      refine ⟨h.1, fun hq => h.2 ?_⟩
      rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hq
      rwa [hTn, lt_div_iff₀ (hN n)]
    refine ⟨fun n q => φ (T n q), ⟨fun n => ?_, fun n q => ⟨φ.nonneg, φ.le_one⟩,
      fun _ _ h => h.elim, fun q _ => ?_, ⟨(4 * L ^ 2).toNNReal, fun n => ?_⟩,
      fun a _ => Eventually.of_forall fun n => ?_⟩, fun n => ⟨2 * (n + 1), by positivity,
        fun q hq => ?_⟩⟩
    · have hTs : ContDiff ℝ 1 (T n) := by fun_prop
      exact hφsm.comp hTs
    · filter_upwards [eventually_ge_atTop ⌈|q.2|⌉₊] with n hn
      have h2 : ‖T n q‖ < 1 := by
        rw [hTn, div_lt_one (hN n)]
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hn)
      exact (hTc n).continuousAt.eventually (h1 _ h2)
    · refine (lintegral_le_of_support (S := univ ×ˢ closedBall (0 : ℝ) (2 * (n + 1 : ℝ)))
        (MeasurableSet.univ.prod measurableSet_closedBall)
        (fun q hq => by rw [(hg n q).2 fun h => hq ⟨mem_univ _, h⟩]; simp)
        (fun q => pow_le_pow_left' (hg n q).1 2)
        (v := ENNReal.ofReal (4 * (n + 1 : ℝ))) ?_).trans ?_
      · rw [Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_closedBall),
          prod_inter_prod, univ_inter, inter_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_closedBall, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      · have h3 : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h3
        have h5 : (L * (n + 1 : ℝ)⁻¹) ^ 2 * (4 * (n + 1)) = 4 * L ^ 2 * (n + 1 : ℝ)⁻¹ := by
          have := (hN n).ne'
          field_simp
        rw [h5]
        exact mul_le_of_le_one_right (by positivity) h4
    · refine (lintegral_le_of_support (S := closedBall (0 : ℝ) (2 * (n + 1 : ℝ)))
        measurableSet_closedBall (fun t ht => (hg n (a, t)).2 ht)
        (fun t => (hg n (a, t)).1) (Real.volume_closedBall _ _).le).trans_eq ?_
      have := (hN n).ne'
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by field_simp; norm_num)
    · have h2 : 2 < ‖T n q‖ := by rwa [hTn, lt_div_iff₀ (hN n)]
      exact (hTc n).continuousAt.eventually (h0 _ h2)
  refine ⟨(4 * L).toNNReal + (4 * L).toNNReal + (4 * L).toNNReal, fun E hE hEO => ?_⟩
  -- the points inside
  have hin : ∀ E : Set (ℝ × ℝ), E.Finite → E ⊆ openStrip → ∃ ρ, IsCutoff E 0 ρ := by
    intro E hE
    induction E, hE using Set.Finite.induction_on with
    | empty =>
      exact fun _ => ⟨fun _ _ => 1, fun _ => contDiff_const, fun _ _ => ⟨zero_le_one, le_rfl⟩,
        fun _ _ h => h.elim, fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall
          fun _ => rfl, ⟨0, fun n => by simp [enorm_eq_nnnorm]⟩,
        fun _ _ => Eventually.of_forall fun n => by simp [enorm_eq_nnnorm]⟩
    | insert _ _ ih =>
      intro h
      obtain ⟨ρ, hρ⟩ := ih ((subset_insert _ _).trans h)
      obtain ⟨σ, -, hσ⟩ := hpoint _
      have := (hσ (h (mem_insert _ _))).mul hρ
      rw [zero_add] at this
      exact ⟨_, this⟩
  obtain ⟨ρ, hρ⟩ := hin (E ∩ openStrip) (hE.subset inter_subset_left) inter_subset_right
  -- the points on the edges
  have hedge : ∀ e : ℝ × ℝ, ∃ σ, IsCutoff (E ∩ {e}) (4 * L).toNNReal σ := fun e => by
    by_cases h : e ∈ E
    · rw [inter_eq_self_of_subset_right (singleton_subset_iff.2 h)]
      exact (hpoint e).imp fun _ h => h.1
    · rw [inter_singleton_eq_empty.2 h]
      exact ⟨τ, hτ⟩
  obtain ⟨σ, hσ⟩ := hedge (0, 0)
  obtain ⟨σ', hσ'⟩ := hedge (1, 0)
  have h := ((hρ.mul hσ).mul hσ').mul hτ
  have hE' : E ∩ openStrip ∪ E ∩ {(0, 0)} ∪ E ∩ {(1, 0)} ∪ ∅ = E := by
    rw [union_empty, ← inter_union_distrib_left, ← inter_union_distrib_left,
      inter_eq_left]
    intro e he
    rcases hEO he with (h | h) | h
    exacts [Or.inl (Or.inr h), Or.inr h, Or.inl (Or.inl h)]
  rw [hE', zero_add] at h
  refine ⟨_, h, fun n => ?_⟩
  obtain ⟨R, hR, hR'⟩ := hτ' n
  refine ⟨R, hR, fun q hq => ?_⟩
  filter_upwards [hR' q hq] with y hy
  simp [hy]

/-- **The gradients of the cut-offs** contribute nothing against a square-integrable function. -/
theorem IsCutoff.tendsto_lintegral {E : Set (ℝ × ℝ)} {V : ℝ≥0} {ρ : ℕ → ℝ × ℝ → ℝ}
    (h : IsCutoff E V ρ) (hE : E.Countable) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∫⁻ q in openStrip, g q ^ 2 ≠ ⊤) :
    Tendsto (fun n => ∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ * g q) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := h.energy_le
  have hm := fun n => measurable_enorm_fderiv (h.contDiff n)
  set S : ℕ → Set (ℝ × ℝ) := fun n => {q | ‖fderiv ℝ (ρ n) q‖ₑ ≠ 0} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => (hm n) (measurableSet_singleton 0).compl
  have hlim : Tendsto (fun n => ∫⁻ q in openStrip, (S n).indicator (fun q => g q ^ 2) q) atTop
      (𝓝 0) := by
    have h0 := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict openStrip)
      (F := fun n => (S n).indicator fun q => g q ^ 2) (f := 0) (fun q => g q ^ 2)
      (fun n => (hg.pow_const 2).indicator (hSm n))
      (fun n => Eventually.of_forall (indicator_le_self' fun _ _ => zero_le)) hfin ?_
    · simpa using h0
    · have hE0 : volume E = 0 := Measure.volume_eq_prod ℝ ℝ ▸ hE.measure_zero (volume.prod volume)
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hE0)] with q hq
      refine tendsto_const_nhds.congr' ((h.eq_one q hq).mono fun n hn => ?_)
      have h1 : q ∉ S n := fun h2 => h2 (by
        rw [hn.fderiv_eq (𝕜 := ℝ)]
        simp [enorm_eq_nnnorm])
      exact (indicator_of_notMem h1 _).symm
  have hle : ∀ n, ∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ * g q ≤
      (K : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (∫⁻ q in openStrip, (S n).indicator (fun q => g q ^ 2) q) ^ (1 / 2 : ℝ) := by
    intro n
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict openStrip)
      Real.HolderConjugate.two_two (hm n).aemeasurable (hg.indicator (hSm n)).aemeasurable
    simp only [ENNReal.rpow_two] at h1
    refine (lintegral_mono fun q => ?_).trans (h1.trans ?_)
    · by_cases hq : q ∈ S n
      · simp [hq]
      · have h2 : ‖fderiv ℝ (ρ n) q‖ₑ = 0 := not_not.1 hq
        simp [h2]
    · refine mul_le_mul' (ENNReal.rpow_le_rpow (hK n) (by norm_num))
        (ENNReal.rpow_le_rpow (lintegral_mono fun q => ?_) (by norm_num))
      by_cases hq : q ∈ S n <;> simp [hq]
  have hz := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞) ^ (1 / 2 : ℝ))
    (hlim.ennrpow_const (1 / 2)) (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.coe_ne_top))
  rw [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) hle

end FurtherProofs.NeckTriangles
