/-
The derivative of the gradient of a perturbation is symmetric and bounded between supremum and
mean.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Canon.Lemmas.Manifold.FrameStokes

/-!
# The derivative of the gradient is symmetric

For one cylinder function `f` the line derivative of `b ↦ f (A + b)` in two directions is
symmetric: the odd part in the second variable of `φ (s, t) = f (A + s b + t c)` is
`2 t α (s) + O (t³)`, where `α (s) = ⟨grad (A + s b), c⟩`, so the fourfold difference over
`(± s, ± s)` is `4 s² α' (0) + O (s³)`, and it is symmetric in `b` and `c`.  The weights allow
summing over the sequence.

* `InstantonFloer.Closed.norm_gradientDeriv_le`: the derivative is bounded by the supremum.
* `InstantonFloer.Closed.continuous_gradientDeriv`: it is continuous on the manifold.
* `InstantonFloer.Closed.l2Inner_gradientDeriv_comm`: it is symmetric.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- The odd part of a function of one variable is linear up to order three. -/
theorem abs_odd_part_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {L : ℝ}
    (hL : ∀ t, |_root_.iteratedDeriv 3 g t| ≤ L) (t : ℝ) :
    |g t - g (-t) - 2 * t * _root_.deriv g 0| ≤ 2 * L * |t| ^ 3 := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hg1 := (contDiff_infty_iff_deriv.1 hg)
  have hg2 := (contDiff_infty_iff_deriv.1 hg1.2)
  have hg3 := (contDiff_infty_iff_deriv.1 hg2.2)
  set g' := _root_.deriv g
  set g'' := _root_.deriv g'
  have d1 : ∀ s, HasDerivAt g (g' s) s := fun s => (hg1.1 s).hasDerivAt
  have d2 : ∀ s, HasDerivAt g' (g'' s) s := fun s => (hg2.1 s).hasDerivAt
  have hlip : ∀ s r, ‖g'' s - g'' r‖ ≤ L * ‖s - r‖ := fun s r =>
    Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hg3.1 y)
      (fun y _ => by
        have h := hL y
        rwa [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h)
      convex_univ (mem_univ r) (mem_univ s)
  have hneg : ∀ {f f' : ℝ → ℝ}, (∀ s, HasDerivAt f (f' s) s) → ∀ s,
      HasDerivAt (fun r => f (-r)) (-f' (-s)) s := fun hf s => by
    simpa [Function.comp_def] using (hf (-s)).comp s (hasDerivAt_neg s)
  set k' : ℝ → ℝ := fun s => g' s + g' (-s) - 2 * g' 0 with hk'
  have dk' : ∀ s, HasDerivAt k' (g'' s - g'' (-s)) s := fun s => by
    have h := ((d2 s).add (hneg d2 s)).sub_const (2 * g' 0)
    simpa [hk', sub_eq_add_neg] using h
  have habs : ∀ {s r : ℝ}, r ∈ uIcc 0 s → |r| ≤ |s| := fun hr => by
    simpa using abs_sub_left_of_mem_uIcc hr
  have hk'le : ∀ s, ‖k' s‖ ≤ 2 * L * |s| * |s| := fun s => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 s) (f := k')
      (f' := fun r => g'' r - g'' (-r)) (C := 2 * L * |s|)
      (fun r _ => (dk' r).hasDerivWithinAt) (fun r hr => (hlip r (-r)).trans ?_)
      (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
    · have h0 : k' 0 = 0 := by simp [hk']; ring
      simpa [h0] using h
    · rw [sub_neg_eq_add, Real.norm_eq_abs]
      calc L * |r + r| = 2 * L * |r| := by
            rw [← two_mul, abs_mul, abs_two]; ring
        _ ≤ 2 * L * |s| := mul_le_mul_of_nonneg_left (habs hr) (by positivity)
  set k : ℝ → ℝ := fun s => g s - g (-s) - 2 * s * g' 0 with hk
  have dk : ∀ s, HasDerivAt k (k' s) s := fun s => by
    have h := ((d1 s).sub (hneg d1 s)).sub (((hasDerivAt_id s).const_mul 2).mul_const (g' 0))
    simp only [sub_neg_eq_add, mul_one] at h
    exact h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 t) (f := k) (f' := k')
    (C := 2 * L * |t| * |t|) (fun r _ => (dk r).hasDerivWithinAt)
    (fun r hr => (hk'le r).trans ?_) (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  · have h0 : k 0 = 0 := by simp [hk]
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc |g t - g (-t) - 2 * t * g' 0| ≤ 2 * L * |t| * |t| * |t| := h
      _ = 2 * L * |t| ^ 3 := by ring
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (habs hr) (by positivity)) (habs hr) (abs_nonneg _)
      (by positivity)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

omit [CompactSpace M] in
/-- The line derivatives of one cylinder function are bounded by the weight, at every time. -/
theorem abs_iteratedDeriv_eval_le (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i A b (R : ℝ), IsConnection A →
    IsConnection b → 0 < R → (∀ a x, ‖b a x‖ ≤ R) → ∀ s : ℝ,
      |_root_.iteratedDeriv j (fun r : ℝ => (P.data i).eval e (A + r • b)) s| ≤
        K * R ^ j * P.weight i := by
  obtain ⟨K, hK⟩ := P.bound_eval j
  refine ⟨|K|, abs_nonneg _, fun i A b R hA hb hR hbR s => ?_⟩
  set g : ℝ → ℝ := fun r => (P.data i).eval e ((A + s • b) + r • R⁻¹ • b) with hg
  have hsm : ContDiff ℝ ∞ g := (P.smooth_along i _ _ (hA.add (hb.smul s)) (hb.smul R⁻¹)).1
  have hb1 : HasCBound e 0 1 (R⁻¹ • b) := fun w hw a x => by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    simp only [OrientedFrame.iteratedDeriv, List.foldr_nil, Pi.smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le]
    rw [inv_mul_le_iff₀ hR, mul_one]
    exact hbR a x
  have h0 : |_root_.iteratedDeriv j g 0| ≤ K * P.weight i :=
    hK i _ _ (hA.add (hb.smul s)) (hb.smul R⁻¹) hb1
  have he : (fun r : ℝ => (P.data i).eval e (A + r • b)) =
      fun r => (fun r' => g (R * r')) (r - s) := by
    funext r
    simp only [hg]
    rw [show (A + s • b) + (R * (r - s)) • R⁻¹ • b = A + r • b by
      rw [smul_smul, mul_comm R, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one, add_assoc,
        ← add_smul]
      congr 2
      ring]
  rw [he, iteratedDeriv_comp_sub_const j (f := fun r' => g (R * r')) s]
  simp only [sub_self]
  rw [congrFun (iteratedDeriv_comp_const_smul (hsm.of_le (mod_cast le_top)) R) 0]
  simp only [mul_zero, smul_eq_mul, abs_mul, abs_pow, abs_of_pos hR]
  calc R ^ j * |_root_.iteratedDeriv j g 0| ≤ R ^ j * (|K| * P.weight i) := by
        refine mul_le_mul_of_nonneg_left (h0.trans ?_) (pow_nonneg hR.le j)
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le
    _ = |K| * R ^ j * P.weight i := by ring

omit [CompactSpace M] in
/-- One gradient differs from its linearisation along a line by `O (s²)`, uniformly on the
manifold. -/
theorem norm_grad_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ i A b (R : ℝ), IsConnection A →
    IsConnection b → 0 < R → (∀ a x, ‖b a x‖ ≤ R) → ∀ (s : ℝ) a x,
      ‖P.grad i (A + s • b) a x - P.grad i A a x -
          s • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0‖ ≤
        K * R ^ 2 * P.weight i * s ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 2
  refine ⟨K, hK0, fun i A b R hA hb hR hbR s a x => ?_⟩
  set g : ℝ → ℍ[ℝ] := fun r => P.grad i (A + r • b) a x with hg
  have hsm : ContDiff ℝ ∞ g := (P.smooth_along i A b hA hb).2 a x
  have h1 := contDiff_infty_iff_deriv.1 hsm
  have h2 := contDiff_infty_iff_deriv.1 h1.2
  set L : ℝ := K * R ^ 2 * P.weight i
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hK0 (sq_nonneg R)) (P.weight_pos i).le
  have hlip : ∀ r, ‖_root_.deriv g r - _root_.deriv g 0‖ ≤ L * ‖r - 0‖ := fun r =>
    Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => h2.1 y)
      (fun y _ => by
        have h := hK i A b R hA hb hR hbR y a x
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at h)
      convex_univ (mem_univ 0) (mem_univ r)
  have hk : ∀ r, HasDerivAt (fun r => g r - r • _root_.deriv g 0)
      (_root_.deriv g r - _root_.deriv g 0) r := fun r => by
    have h := ((h1.1 r).hasDerivAt).sub ((hasDerivAt_id r).smul_const (_root_.deriv g 0))
    simp only [one_smul] at h
    exact h
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 s)
    (f := fun r => g r - r • _root_.deriv g 0) (f' := fun r => _root_.deriv g r - _root_.deriv g 0)
    (C := L * |s|) (fun y _ => (hk y).hasDerivWithinAt) (fun y hy => (hlip y).trans
      (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) hL0))
    (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
  have h0 : g 0 = P.grad i A a x := by simp [hg]
  simp only [zero_smul, sub_zero, h0, Real.norm_eq_abs] at hm
  calc _ = ‖g s - s • _root_.deriv g 0 - P.grad i A a x‖ := by
        rw [hg]; congr 1; abel
    _ ≤ L * |s| * |s| := hm
    _ = L * s ^ 2 := by rw [← sq_abs s]; ring

/-- The derivative of one gradient is continuous on the manifold. -/
theorem continuous_deriv_grad {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (i : ℕ) (a : Fin 3) :
    Continuous fun x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0 := by
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_grad_sub_le P
  set q : ℝ → M → ℍ[ℝ] := fun s x => s⁻¹ • (P.grad i (A + s • b) a x - P.grad i A a x)
  set L : ℝ := K * R ^ 2 * P.weight i
  refine TendstoUniformly.continuous (F := q) (p := 𝓝[≠] (0 : ℝ)) ?_ ?_
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun s : ℝ => L * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul L).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (eventually_lt_nhds hε), self_mem_nhdsWithin] with s hs hs0 x
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt ?_ hs
    have h := hK i A b R hA hb hR hbR s a x
    have e1 : q s x - _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0 =
        s⁻¹ • (P.grad i (A + s • b) a x - P.grad i A a x -
          s • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) := by
      simp only [q, smul_sub, smul_smul, inv_mul_cancel₀ (show s ≠ 0 from hs0), one_smul]
    rw [e1, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hs0)]
    calc _ ≤ L * s ^ 2 := h
      _ = |s| * (L * |s|) := by rw [← sq_abs s]; ring
  · exact Frequently.of_forall fun s =>
      (((P.isGradient i _ (hA.add (hb.smul s))).1 a).1.continuous.fun_sub
        ((P.isGradient i _ hA).1 a).1.continuous).fun_const_smul s⁻¹

variable (π : P.Element)

/-- The derivative of the gradient is the sum of those of the sequence. -/
theorem gradientDeriv_eq_tsum {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) (x : M) : P.gradientDeriv π A b a x =
      ∑' i, π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0 :=
  (hasDerivAt_gradient P π hA hb 0 a x).deriv

omit [CompactSpace M] in
/-- A term of the derivative of the gradient is bounded by the supremum of the direction. -/
theorem norm_smul_deriv_grad_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ i A b (R : ℝ), IsConnection A →
    IsConnection b → 0 < R → (∀ a x, ‖b a x‖ ≤ R) → ∀ a x,
      ‖π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0‖ ≤
        K * R * (P.weight i * |π.1 i|) := by
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  refine ⟨K, hK0, fun i A b R hA hb hR hbR a x => ?_⟩
  have h := hK i A b R hA hb hR hbR 0 a x
  rw [iteratedDeriv_one, pow_one] at h
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ |π.1 i| * (K * R * P.weight i) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = K * R * (P.weight i * |π.1 i|) := by ring

/-- **The derivative of the gradient is bounded by the supremum of the direction.** -/
theorem norm_gradientDeriv_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ A b (R : ℝ), IsConnection A →
    IsConnection b → 0 ≤ R → (∀ a x, ‖b a x‖ ≤ R) → ∀ a x,
      ‖P.gradientDeriv π A b a x‖ ≤ K * R := by
  obtain ⟨K, hK0, hK⟩ := norm_smul_deriv_grad_le P π
  have hS : 0 ≤ ∑' i, P.weight i * |π.1 i| :=
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  refine ⟨K * ∑' i, P.weight i * |π.1 i|, mul_nonneg hK0 hS, fun A b R hA hb hR hbR a x => ?_⟩
  have h : ∀ R' > R, ‖P.gradientDeriv π A b a x‖ ≤ K * (∑' i, P.weight i * |π.1 i|) * R' := by
    intro R' hR'
    rw [gradientDeriv_eq_tsum P π hA hb]
    refine (tsum_of_norm_bounded (π.2.mul_left (K * R')).hasSum fun i =>
      hK i A b R' hA hb (hR.trans_lt hR') (fun a x => (hbR a x).trans hR'.le) a x).trans_eq ?_
    rw [tsum_mul_left]
    ring
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.const_add R)).trans_eq
      (by rw [add_zero])) fun n : ℕ => ?_
  exact h _ (lt_add_of_pos_right R (by positivity))

/-- **The derivative of the gradient is continuous on the manifold.** -/
theorem continuous_gradientDeriv {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) : Continuous (P.gradientDeriv π A b a) := by
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_smul_deriv_grad_le P π
  rw [show P.gradientDeriv π A b a = fun x =>
    ∑' i, π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0 from
      funext (gradientDeriv_eq_tsum P π hA hb a)]
  exact continuous_tsum (fun i => (continuous_deriv_grad P hA hb i a).fun_const_smul (π.1 i))
    (π.2.mul_left (K * R)) fun i x => hK i A b R hA hb hR hbR a x

/-- The inner product with a connection of the derivative of one gradient is continuous. -/
theorem continuous_sum_inner_deriv_grad {A b c : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hc : IsConnection c) (i : ℕ) :
    Continuous fun x =>
      ∑ a, ⟪_root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0, c a x⟫ :=
  continuous_finsetSum _ fun a _ => (continuous_deriv_grad P hA hb i a).inner (hc a).1.continuous

/-- The fourfold difference of one cylinder function over `(± s, ± s)`. -/
def fourfoldDifference (i : ℕ) (A b c : Form M) (s : ℝ) : ℝ :=
  (P.data i).eval e (A + s • b + s • c) - (P.data i).eval e (A + s • b + (-s) • c) -
    ((P.data i).eval e (A + (-s) • b + s • c) - (P.data i).eval e (A + (-s) • b + (-s) • c))

/-- The fourfold difference is `4 s² ⟨D grad b, c⟩` up to order three. -/
theorem exists_abs_fourfoldDifference_sub_le (i : ℕ) {A b c : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hc : IsConnection c) : ∃ C : ℝ, ∀ s : ℝ,
      |fourfoldDifference P i A b c s - 4 * s ^ 2 * l2Inner e
        (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) c| ≤ C * |s| ^ 3 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h ν := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set D : Form M := fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0 with hD
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨R', hR', hcR⟩ := hc.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_grad_sub_le P
  obtain ⟨K', hK0', hK'⟩ := abs_iteratedDeriv_eval_le P 3
  set α : ℝ → ℝ := fun s => l2Inner e (P.grad i (A + s • b)) c with hα
  set L : ℝ := K * R ^ 2 * P.weight i with hL
  set W : ℝ := ∫ x, ∑ a, ‖c a x‖ ∂ν with hW
  have hgc : ∀ s, ∀ a, Continuous (P.grad i (A + s • b) a) := fun s a =>
    ((P.isGradient i _ (hA.add (hb.smul s))).1 a).1.continuous
  have hαs : ∀ s, |α s - α (-s) - 2 * s * l2Inner e D c| ≤ 2 * L * s ^ 2 * W := by
    intro s
    have hcont : ∀ s, Continuous fun x => ∑ a, ⟪P.grad i (A + s • b) a x, c a x⟫ := fun s =>
      continuous_finsetSum _ fun a _ => (hgc s a).inner (hc a).1.continuous
    have hDc : Continuous fun x => ∑ a, ⟪D a x, c a x⟫ :=
      continuous_sum_inner_deriv_grad P hA hb hc i
    simp only [hα, l2Inner]
    rw [← integral_const_mul, ← integral_sub (hint (hcont s)) (hint (hcont (-s))),
      ← integral_sub (hint ((hcont s).fun_sub (hcont (-s)))) (hint (continuous_const.fun_mul hDc)),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((hint (continuous_finsetSum _ fun a _ => (hc a).1.continuous.norm)).const_mul (2 * L * s ^ 2))
      (ae_of_all _ fun x => ?_)).trans_eq (integral_const_mul _ _)
    rw [Real.norm_eq_abs]
    have he : ∑ a, ⟪P.grad i (A + s • b) a x, c a x⟫ - ∑ a, ⟪P.grad i (A + (-s) • b) a x, c a x⟫ -
        2 * s * ∑ a, ⟪D a x, c a x⟫ = ∑ a, ⟪(P.grad i (A + s • b) a x - P.grad i A a x - s • D a x) -
          (P.grad i (A + (-s) • b) a x - P.grad i A a x - (-s) • D a x), c a x⟫ := by
      simp only [inner_sub_left, real_inner_smul_left, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [he, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 := hK i A b R hA hb hR hbR s a x
    have h2 := hK i A b R hA hb hR hbR (-s) a x
    refine (norm_sub_le_of_le h1 h2).trans_eq ?_
    rw [hL]
    ring
  set L' : ℝ := K' * R' ^ 3 * P.weight i with hL'
  have hodd : ∀ s t, |(P.data i).eval e (A + s • b + t • c) -
      (P.data i).eval e (A + s • b + (-t) • c) - 2 * t * α s| ≤ 2 * L' * |t| ^ 3 := by
    intro s t
    have hAs := hA.add (hb.smul s)
    have h := abs_odd_part_sub_le (P.smooth_along i _ c hAs hc).1
      (L := L') (fun r => hK' i _ c R' hAs hc hR' hcR r) t
    rwa [((P.isGradient i _ hAs).2 c hc fun _ => .of_compactSpace _).deriv] at h
  refine ⟨4 * L' + 4 * L * W, fun s => ?_⟩
  have h1 := hodd s s
  have h2 := hodd (-s) s
  have h3 := hαs s
  have h4 : |2 * s * (α s - α (-s) - 2 * s * l2Inner e D c)| ≤ 4 * L * W * |s| ^ 3 := by
    rw [abs_mul, abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    rw [← sq_abs s]
    ring
  simp only [fourfoldDifference, neg_smul] at h1 h2 ⊢
  rw [abs_le] at h1 h2 h4 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- **The derivative of one gradient is symmetric.** -/
theorem l2Inner_deriv_grad_comm (i : ℕ) {A b c : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hc : IsConnection c) :
    l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) c =
      l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • c) a x) 0) b := by
  obtain ⟨C, hC⟩ := exists_abs_fourfoldDifference_sub_le P i hA hb hc
  obtain ⟨C', hC'⟩ := exists_abs_fourfoldDifference_sub_le P i hA hc hb
  set H := l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) c
  set H' := l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • c) a x) 0) b
  have hswap : ∀ s, fourfoldDifference P i A c b s = fourfoldDifference P i A b c s := fun s => by
    simp only [fourfoldDifference, add_right_comm]
    ring
  have hs : ∀ s : ℝ, 0 < s → 4 * |H - H'| ≤ (C + C') * s := fun s hs => by
    have h1 := hC s
    have h2 := hC' s
    rw [hswap, abs_of_pos hs] at h2
    rw [abs_of_pos hs] at h1
    have h3 : 4 * s ^ 2 * |H - H'| ≤ (C + C') * s ^ 3 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 4 * s ^ 2), ← abs_mul, abs_le]
      rw [abs_le] at h1 h2
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hs 2)
  have h0 : 4 * |H - H'| ≤ 0 := by
    refine ge_of_tendsto (b := 4 * |H - H'|) (x := 𝓝[>] (0 : ℝ)) (f := fun s => (C + C') * s) ?_
      (eventually_nhdsWithin_of_forall hs)
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul (C + C')).mono_left nhdsWithin_le_nhds
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))

/-- The inner product with the derivative of the gradient is the sum over the sequence. -/
theorem hasSum_l2Inner_gradientDeriv {A b c : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (hc : IsConnection c) :
    HasSum (fun i => π.1 i *
        l2Inner e (fun a x => _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) c)
      (l2Inner e (P.gradientDeriv π A b) c) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨R', hR', hcR⟩ := hc.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_smul_deriv_grad_le P π
  simp only [l2Inner, ← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun i _ => 3 * (K * R * (P.weight i * |π.1 i|)) * R')
    (fun i => (continuous_const.mul
      (continuous_sum_inner_deriv_grad P hA hb hc i)).aestronglyMeasurable)
    (fun i => ae_of_all _ fun x => ?_) (ae_of_all _ fun _ => ((π.2.mul_left _).mul_left _).mul_right _)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => K * R * (P.weight i * |π.1 i|) * R') fun a _ => ?_).trans_eq
        (by simp [mul_assoc]))
    rw [← real_inner_smul_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hK i A b R hA hb hR hbR a x) (hcR a x)
      (norm_nonneg _) (mul_nonneg (mul_nonneg hK0 hR.le)
        (mul_nonneg (P.weight_pos i).le (abs_nonneg _))))
  · simp only [Finset.mul_sum]
    refine hasSum_sum fun a _ => ?_
    rw [gradientDeriv_eq_tsum P π hA hb]
    have h : HasSum (fun i => π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0)
        (∑' i, π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0) :=
      (Summable.of_norm_bounded (π.2.mul_left (K * R))
        fun i => hK i A b R hA hb hR hbR a x).hasSum
    simpa [real_inner_smul_right, real_inner_comm (c a x)] using h.mapL (innerSL ℝ (c a x))

/-- **The derivative of the gradient of a perturbation is symmetric.** -/
theorem l2Inner_gradientDeriv_comm {A b c : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (hc : IsConnection c) :
    l2Inner e (P.gradientDeriv π A b) c = l2Inner e (P.gradientDeriv π A c) b := by
  rw [← (hasSum_l2Inner_gradientDeriv P π hA hb hc).tsum_eq,
    ← (hasSum_l2Inner_gradientDeriv P π hA hc hb).tsum_eq]
  simp only [l2Inner_deriv_grad_comm P _ hA hb hc]

/-- The inner product with the derivative of the gradient is bounded by the supremum of the
direction and the mean of the other form. -/
theorem abs_l2Inner_gradientDeriv_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ A b c (R : ℝ), IsConnection A →
    IsConnection b → IsConnection c → 0 ≤ R → (∀ a x, ‖b a x‖ ≤ R) →
      |l2Inner e (P.gradientDeriv π A b) c| ≤
        K * R * ∫ x, ∑ a, ‖c a x‖ ∂Manifold.frameVolume e.toFun := by
  obtain ⟨K, hK0, hK⟩ := norm_gradientDeriv_le P π
  refine ⟨K, hK0, fun A b c R hA hb hc hR hbR => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  rw [l2Inner, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((continuous_finsetSum _ fun a _ =>
    (hc a).1.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hK A b R hA hb hR hbR a x) (norm_nonneg _))

end InstantonFloer.Closed

end
