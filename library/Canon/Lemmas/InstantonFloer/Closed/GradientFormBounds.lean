/-
The bounds on the gradient of one cylinder function from a pointwise estimate of its weights.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.LoopPullbackNorm
import Canon.Lemmas.InstantonFloer.Closed.LoopSobolev
import Canon.Lemmas.InstantonFloer.Closed.PerturbationDense

/-!
# Bounds on sums of weights carried to the manifold

Let `W j A` be functions of the time and the disc, smooth along lines of connections, such that
about a point `x`, after a scaling by `ε`, their derivatives along a direction `b` are bounded
whenever `ε ^ i` times the integrals over the loops through `x.2` of the derivatives of the orders
`i` and `i - 1` of the pull-backs of `A` are at most `1`, and those of `b` bounded.  Then forms
`∑ k, χ k a • W (idx k) A ∘ σ k` on the manifold, with `σ k` not enlarging integrals, satisfy the
bounds asked of the gradient of one cylinder function: in the smooth norms, in the Sobolev norms
and Lipschitz in every `L^p` norm.  The scaling at a point is the inverse of `1` plus the sum of
the `i`-th roots of the loop integrals.

## Main results

* `InstantonFloer.Closed.exists_hasCBound_derivAlong_sum`.
* `InstantonFloer.Closed.exists_sobolevNorm_derivAlong_sum_le`.
* `InstantonFloer.Closed.exists_sobolevNorm_sum_sub_le`.
-/

open MeasureTheory Set Metric
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace InstantonFloer.Closed

/-- A power of an integral over a set of finite measure is at most a multiple of the integral of
the power, for real exponents. -/
private theorem rpow_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {g : α → ℝ} {p : ℝ} (hp : 1 ≤ p) (hg0 : ∀ x, 0 ≤ g x) (hs : μ s ≠ ⊤) (hg : IntegrableOn g s μ)
    (hgp : IntegrableOn (fun x => g x ^ p) s μ) :
    (∫ x in s, g x ∂μ) ^ p ≤ (μ.real s + 1) ^ p * ∫ x in s, g x ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set J := ∫ x in s, g x ^ p ∂μ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) p
  have hI0 : 0 ≤ ∫ x in s, g x ∂μ := integral_nonneg hg0
  have hv : 0 < μ.real s + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have main : ∀ t : ℝ, 0 < t → J ≤ t ^ p → ∫ x in s, g x ∂μ ≤ (μ.real s + 1) * t := by
    intro t ht hJt
    have key : ∀ x, g x ≤ t + g x ^ p * t ^ (1 - p) := fun x => by
      have h0 : 0 ≤ g x ^ p * t ^ (1 - p) :=
        mul_nonneg (Real.rpow_nonneg (hg0 x) _) (Real.rpow_nonneg ht.le _)
      rcases le_total (g x) t with h | h
      · linarith
      · have hgx : 0 < g x := ht.trans_le h
        have h1 : g x ^ p * g x ^ (1 - p) ≤ g x ^ p * t ^ (1 - p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht h (by linarith))
            (Real.rpow_nonneg (hg0 x) _)
        rw [← Real.rpow_add hgx, add_sub_cancel, Real.rpow_one] at h1
        linarith
    have hc : IntegrableOn (fun _ : α => t) s μ := integrableOn_const hs
    calc ∫ x in s, g x ∂μ ≤ ∫ x in s, (t + g x ^ p * t ^ (1 - p)) ∂μ :=
          integral_mono hg (hc.add (hgp.mul_const _)) key
      _ = μ.real s * t + J * t ^ (1 - p) := by
          rw [integral_add hc (hgp.mul_const _), setIntegral_const, integral_mul_const,
            smul_eq_mul]
      _ ≤ μ.real s * t + t ^ p * t ^ (1 - p) := by gcongr
      _ = _ := by rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one, add_mul, one_mul]
  rcases hJ0.eq_or_lt with h0 | h0
  · have : ∫ x in s, g x ∂μ = 0 := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun d hd => ?_) hI0
      refine (main (d / (μ.real s + 1)) (div_pos hd hv) ?_).trans_eq ?_
      · exact h0.symm.le.trans (Real.rpow_nonneg (div_pos hd hv).le p)
      · field_simp
    rw [this, Real.zero_rpow hp0.ne']
    exact mul_nonneg (Real.rpow_nonneg hv.le _) hJ0
  · refine (Real.rpow_le_rpow hI0 (main (J ^ p⁻¹) (Real.rpow_pos_of_pos h0 _)
      (Real.rpow_inv_rpow hJ0 hp0.ne').ge) hp0.le).trans_eq ?_
    rw [Real.mul_rpow hv.le (Real.rpow_nonneg hJ0 _), Real.rpow_inv_rpow hJ0 hp0.ne']

/-- The integral over a product of a function of the second coordinate. -/
private theorem setIntegral_prod_snd {a b : ℝ} (hab : a ≤ b) (t : Set (EuclideanSpace ℝ (Fin 2)))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z in Icc a b ×ˢ t, h z.2 = (b - a) * ∫ y in t, h y := by
  have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (fun _ => (1 : ℝ)) h (Icc a b) t
  simpa [Real.volume_real_Icc_of_le hab, ← Measure.volume_eq_prod] using h1

/-- The power of `1` plus a sum is at most a multiple of `1` plus the sum of the powers. -/
private theorem one_add_sum_pow_le {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (k : ℕ) : (1 + ∑ i, f i) ^ (k + 1) ≤
      ((Fintype.card ι : ℝ) + 1) ^ k * (1 + ∑ i, f i ^ (k + 1)) := by
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun o : Option ι => o.elim 1 f)
    (fun o _ => by cases o <;> simp [hf]) k
  simpa [Fintype.sum_option] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [CompactSpace M]

section Sum

variable {N : ℕ} {χ : Fin N → Fin 3 → M → ℝ} {σ : Fin N → M → ℝ × EuclideanSpace ℝ (Fin 2)}
  (hχ : ∀ k a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (χ k a))
  (hσ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (σ k))

include hχ hσ

/-- The derivatives along the frame of `∑ k, χ k a • V k ∘ σ k` at a point are bounded by the
derivatives of those `V k` at the images of the point whose coefficient does not vanish near it. -/
theorem exists_norm_iteratedDeriv_sum_smul_comp_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ V : Fin N → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ],
      (∀ k, ContDiff ℝ ∞ (V k)) → ∀ (a : Fin 3) (x : M) (R : Fin N → ℝ), (∀ k, 0 ≤ R k) →
      (∀ k, x ∈ tsupport (χ k a) → ∀ i ≤ m, ‖iteratedFDeriv ℝ i (V k) (σ k x)‖ ≤ R k) →
      ∀ w : List (Fin 3), w.length ≤ m →
        ‖e.iteratedDeriv w (fun y => ∑ k, χ k a y • V k (σ k y)) x‖ ≤ K * ∑ k, R k := by
  choose K hK0 hK using fun u : Fin N × Fin 3 × (Σ j : Fin (m + 1), Fin j → Fin 3) =>
    Manifold.exists_norm_foldr_frameDeriv_smul_comp_le (V := ℍ[ℝ]) e.isFrame (hσ u.1)
      (List.ofFn u.2.2.2) (χ u.1 u.2.1) (hχ u.1 u.2.1)
  refine ⟨∑ u, K u, Finset.sum_nonneg fun u _ => hK0 u, fun V hV a x R hR0 hR w hw => ?_⟩
  have he : e.iteratedDeriv w (fun y => ∑ k, χ k a y • V k (σ k y)) x =
      ∑ k, w.foldr (Manifold.frameDeriv e.toFun) (fun y => χ k a y • V k (σ k y)) x :=
    Manifold.foldr_frameDeriv_sum e.isFrame _ (fun k _ => (hχ k a).smul
      ((hV k).contMDiff.comp (hσ k))) w x
  rw [he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases hx : x ∈ tsupport (χ k a)
  · obtain ⟨j, v, rfl⟩ : ∃ (j : ℕ) (v : Fin j → Fin 3), List.ofFn v = w :=
      ⟨w.length, w.get, List.ofFn_get w⟩
    rw [List.length_ofFn] at hw
    exact (hK (k, a, ⟨⟨j, Nat.lt_succ_of_le hw⟩, v⟩) (V k) (hV k) x (R k) fun i hi =>
      hR k hx i (hi.trans ((List.length_ofFn).trans_le hw))).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun u _ => hK0 u) (Finset.mem_univ _)) (hR0 k))
  · rw [Manifold.foldr_frameDeriv_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_smul_subset_left _ _ h)), norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun u _ => hK0 u) (hR0 k)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {B : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
  (hdens : ∀ k a, ∃ C, ∀ f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f → (∀ z, 0 ≤ f z) →
    ∫ x in tsupport (χ k a), f (σ k x) ∂Manifold.frameVolume e.toFun ≤ C * ∫ z in B, f z)

include hdens

omit [T2Space M] in
/-- The Sobolev norm of `∑ k, χ k a • V k ∘ σ k` is bounded by the `L^p` norms on `B` of the
derivatives of the `V k`, with a constant independent of `p ≥ 1`. -/
theorem exists_sobolevNorm_sum_smul_comp_le (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (p : ℝ) (V : Fin N → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) (J : ℝ), 1 ≤ p →
      (∀ k, ContDiff ℝ ∞ (V k)) → 0 ≤ J →
      (∀ k, ∫ z in B, ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (V k) z‖ ^ p ≤ J ^ p) →
        sobolevNorm e m p (fun a x => ∑ k, χ k a x • V k (σ k x)) ≤ K * J := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨K₀, hK₀, hK⟩ := exists_norm_iteratedDeriv_sum_smul_comp_le e hχ hσ m
  choose C hC using hdens
  set T : ℝ := ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ a, ∑ k, |C k a| with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨K₀ * ((N : ℝ) + 1) * max T 1, by positivity, fun p V J hp hV hJ hVJ => ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f : Fin N → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun k z =>
    ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (V k) z‖ ^ p with hf
  have hf0 : ∀ k z, 0 ≤ f k z := fun k z =>
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p
  have hfc : ∀ k, Continuous (f k) := fun k => continuous_finsetSum _ fun i _ =>
    ((hV k).continuous_iteratedFDeriv (mod_cast le_top)).norm.rpow_const fun _ => .inr hp0.le
  set h : Fin 3 → M → ℝ := fun a x =>
    ∑ k, (tsupport (χ k a)).indicator (fun x => f k (σ k x)) x with hh
  have hh0 : ∀ a x, 0 ≤ h a x := fun a x =>
    Finset.sum_nonneg fun k _ => indicator_nonneg (fun y _ => hf0 k _) x
  have hindi : ∀ k a, Integrable ((tsupport (χ k a)).indicator fun x => f k (σ k x))
      (Manifold.frameVolume e.toFun) := fun k a =>
    (((hfc k).comp (hσ k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (isClosed_tsupport _).measurableSet
  have hhi : ∀ a, Integrable (h a) (Manifold.frameVolume e.toFun) := fun a =>
    integrable_finsetSum _ fun k _ => hindi k a
  have hint : ∀ a, ∫ x, h a x ∂Manifold.frameVolume e.toFun ≤ (∑ k, |C k a|) * J ^ p :=
    fun a => by
      rw [hh, integral_finsetSum _ fun k _ => hindi k a, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_indicator (isClosed_tsupport _).measurableSet]
      refine (hC k a (f k) (hfc k) (hf0 k)).trans ?_
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg (hf0 k))).trans
        (mul_le_mul_of_nonneg_left (hVJ k) (abs_nonneg _))
  have hpt : ∀ a x, ∀ w : List (Fin 3), w.length ≤ m →
      ‖e.iteratedDeriv w (fun y => ∑ k, χ k a y • V k (σ k y)) x‖ ^ p ≤
        (K₀ * ((N : ℝ) + 1)) ^ p * h a x := by
    intro a x w hw
    set R : Fin N → ℝ := fun k =>
      ((tsupport (χ k a)).indicator (fun x => f k (σ k x)) x) ^ p⁻¹ with hR
    have hi0 : ∀ k, 0 ≤ (tsupport (χ k a)).indicator (fun x => f k (σ k x)) x :=
      fun k => indicator_nonneg (fun y _ => hf0 k _) x
    have hR0 : ∀ k, 0 ≤ R k := fun k => Real.rpow_nonneg (hi0 k) _
    refine (Real.rpow_le_rpow (norm_nonneg _) (hK V hV a x R hR0 (fun k hx i hi => ?_) w hw)
      hp0.le).trans ?_
    · simp only [hR, indicator_of_mem hx]
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg (hf0 k _) _) hp0,
        Real.rpow_inv_rpow (hf0 k _) hp0.ne']
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (V k) (σ k x)‖ ^ p)
        (fun i _ => Real.rpow_nonneg (norm_nonneg _) p)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [Real.mul_rpow hK₀ (Finset.sum_nonneg fun k _ => hR0 k),
      Real.mul_rpow hK₀ (by positivity : (0 : ℝ) ≤ N + 1), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      Finset.univ hp fun k _ => hR0 k).trans (mul_le_mul ?_ (le_of_eq ?_) ?_ (by positivity)))
      (Real.rpow_nonneg hK₀ _)
    · rw [Finset.card_univ, Fintype.card_fin]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
    · exact Finset.sum_congr rfl fun k _ => Real.rpow_inv_rpow (hi0 k) hp0.ne'
    · exact Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hR0 k) p
  set c := (K₀ * ((N : ℝ) + 1)) ^ p with hc
  have hc0 : 0 ≤ c := by positivity
  have hS : ∫ x, ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
      ‖e.iteratedDeriv (List.ofFn w) (fun y => ∑ k, χ k a y • V k (σ k y)) x‖ ^ p
        ∂Manifold.frameVolume e.toFun ≤
      (K₀ * ((N : ℝ) + 1) * max T 1 * J) ^ p := by
    calc _ ≤ ∫ x, ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ a, c * h a x
          ∂Manifold.frameVolume e.toFun := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun j _ =>
            Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun a _ =>
              Real.rpow_nonneg (norm_nonneg _) p)
            (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun w _ =>
              integrable_finsetSum _ fun a _ => (hhi a).const_mul c)
            (ae_of_all _ fun x => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
              Finset.sum_le_sum fun a _ => hpt a x _ ?_)
          rw [List.length_ofFn]
          exact Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      _ = ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ a,
            c * ∫ x, h a x ∂Manifold.frameVolume e.toFun := by
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun w _ =>
            integrable_finsetSum _ fun a _ => (hhi a).const_mul c]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun a _ =>
            (hhi a).const_mul c]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [integral_finsetSum _ fun a _ => (hhi a).const_mul c]
          simp only [integral_const_mul]
      _ ≤ ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ a,
            c * ((∑ k, |C k a|) * J ^ p) := by
          gcongr with j _ w _ a
          exact hint a
      _ = c * T * J ^ p := by
          simp only [hT, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ c * max T 1 ^ p * J ^ p := by
          gcongr
          exact (le_max_left T 1).trans (Real.self_le_rpow_of_one_le (le_max_right T 1) hp)
      _ = _ := by
          rw [hc, ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) hJ]
  refine (Real.rpow_le_rpow (integral_nonneg fun x => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun a _ =>
      Real.rpow_nonneg (norm_nonneg _) p) hS (by positivity)).trans_eq ?_
  rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']

end Sum

omit [CompactSpace M] in
/-- The loop integrals of the pull-back are continuous on the disc. -/
theorem continuous_loopIntegral_loopPullback {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q) {A : Form M}
    (hA : IsConnection A) (L : ℝ) (i : ℕ) :
    Continuous (LinearTransport.loopIntegral L i (loopPullback e q A)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y σ => ‖iteratedFDeriv ℝ i (loopPullback e q A) (σ, y)‖)
    (((contDiff_loopPullback e hq hA).continuous_iteratedFDeriv (mod_cast le_top)).comp
      continuous_swap).norm _ _

omit [CompactSpace M] in
/-- The loop integrals of the pull-back are non-negative. -/
theorem loopIntegral_loopPullback_nonneg {L : ℝ} (hL : 0 ≤ L) (i : ℕ)
    (q : ℝ × EuclideanSpace ℝ (Fin 2) → M) (A : Form M) (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ LinearTransport.loopIntegral L i (loopPullback e q A) y :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- On the disc of radius `r < 1` the first loop integral of the pull-back is bounded, and those
of higher order are bounded in the mean with the powers `m p / i` of their sums with the previous
one, by the Sobolev norm of the connection. -/
theorem exists_loopIntegral_le {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    (himm : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2), ‖t.2‖ ≤ 1 → Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q t))
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : r < 1) (m p : ℕ) (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ C, 0 ≤ C ∧ ∀ A, IsConnection A →
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        LinearTransport.loopIntegral L 0 (loopPullback e q A) y ≤
          C * (1 + sobolevNorm e m p A)) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          ((LinearTransport.loopIntegral L i (loopPullback e q A) y +
            LinearTransport.loopIntegral L (i - 1) (loopPullback e q A) y) ^ ((i : ℝ)⁻¹)) ^
              (m * p) ≤
        C * (1 + sobolevNorm e m p A) ^ (m * p) := by
  obtain ⟨C₁, hC₁, hH⟩ := exists_integral_loopPullback_le e hq L
    (fun t ht => himm t (mem_closedBall_zero_iff.1 ht.2)) m
  obtain ⟨C₂, hC₂, hS⟩ := exists_loopSobolev (F := ℍ[ℝ]) hL hr hr1 m p hp hmp
  set D : ℝ := 1 + C₂ * C₁ with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hC₂ hC₁)
  set v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  refine ⟨D + 2 ^ (m * p) * ((v + 2) * D ^ (m * p)), by positivity, fun A hA => ?_⟩
  set a := loopPullback e q A with hadef
  set n := sobolevNorm e m p A with hn
  have hn0 : 0 ≤ n := sobolevNorm_nonneg e _ _ _
  have ha : ContDiff ℝ ∞ a := contDiff_loopPullback e hq hA
  obtain ⟨hS0, hSi⟩ := hS a ha
  have hN : (∫ t in Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j a t‖ ^ p) ^ (1 / (p : ℝ)) ≤ C₁ * n := by
    have h := hH p A (mod_cast le_trans (by norm_num) hp) hA
    simp only [Real.rpow_natCast] at h
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
      (by positivity)).trans_eq ?_
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have hN0 : 0 ≤ (∫ t in Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j a t‖ ^ p) ^ (1 / (p : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hCN : C₂ * (∫ t in Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j a t‖ ^ p) ^ (1 / (p : ℝ)) ≤
        D * (1 + n) := by
    refine (mul_le_mul_of_nonneg_left hN hC₂).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (by linarith) (by linarith) hn0 (by positivity)
  set P : ℝ := (D * (1 + n)) ^ (m * p) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD1 (by linarith))
  set u := fun (i : ℕ) y => LinearTransport.loopIntegral L i a y with hu
  have hu0 : ∀ i y, 0 ≤ u i y := fun i y => loopIntegral_loopPullback_nonneg e hL i q A y
  have huc : ∀ i, Continuous (u i) := fun i => continuous_loopIntegral_loopPullback e hq hA L i
  have h0 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, u 0 y ≤ D * (1 + n) :=
    fun y hy => (hS0 y hy).trans hCN
  refine ⟨fun y hy => (h0 y hy).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity)), fun i hi him => ?_⟩
  set Q : ℕ → ℝ := fun j => ((m * p : ℕ) : ℝ) / j with hQ
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => by positivity
  have hQle : ∀ j, 1 ≤ j → Q j ≤ (m * p : ℕ) := fun j hj => by
    refine div_le_self (Nat.cast_nonneg _) ?_
    exact_mod_cast hj
  have hint : ∀ (j : ℕ) (q' : ℝ), 0 ≤ q' → IntegrableOn (fun y => u j y ^ q')
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := fun j q' hq' =>
    ((huc j).rpow_const fun _ => .inr hq').continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hmain : ∀ j, 1 ≤ j → j ≤ m →
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, u j y ^ Q j ≤ P := fun j hj hjm => by
    refine (hSi j hj hjm).trans ?_
    rw [hP, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (mul_nonneg hC₂ hN0) hCN (hQ0 j)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hD1 (by linarith))
        (hQle j hj))
  have hlow : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, u (i - 1) y ^ Q i ≤
      (v + 1) * P := by
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2
    · calc _ ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, P := by
            refine setIntegral_mono_on (hint _ _ (hQ0 1))
              (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
              fun y hy => ?_
            refine (Real.rpow_le_rpow (hu0 _ y) (h0 y hy) (hQ0 1)).trans_eq ?_
            simp only [hP, hQ, Nat.cast_one, div_one, Real.rpow_natCast]
        _ ≤ _ := by
            rw [setIntegral_const, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by linarith)
    · calc _ ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
            (1 + u (i - 1) y ^ Q (i - 1)) := by
            refine setIntegral_mono (hint _ _ (hQ0 i))
              ((integrableOn_const measure_closedBall_lt_top.ne).add (hint _ _ (hQ0 _)))
              fun y => ?_
            rcases le_total (u (i - 1) y) 1 with h | h
            · exact (Real.rpow_le_one (hu0 _ y) h (hQ0 i)).trans
                (le_add_of_nonneg_right (Real.rpow_nonneg (hu0 _ y) _))
            · refine le_add_of_nonneg_of_le zero_le_one
                (Real.rpow_le_rpow_of_exponent_le h ?_)
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by
                exact_mod_cast (show 0 < i - 1 by omega)) (by exact_mod_cast Nat.sub_le i 1)
        _ ≤ v * P + P := by
            have hone : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ))
                (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
              integrableOn_const measure_closedBall_lt_top.ne
            rw [integral_add hone (hint _ _ (hQ0 _)),
              setIntegral_const, smul_eq_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hP1 hv0) (hmain _ (by omega) (by omega))
        _ = _ := by ring
  calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ((u i y + u (i - 1) y) ^ ((i : ℝ)⁻¹)) ^ (m * p)
      = ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, (u i y + u (i - 1) y) ^ Q i := by
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
        simp only [hQ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg (hu0 _ y) (hu0 _ y)), mul_comm,
          div_eq_mul_inv]
    _ ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          2 ^ (m * p) * (u i y ^ Q i + u (i - 1) y ^ Q i) := by
        refine setIntegral_mono ((((huc i).add (huc _)).rpow_const fun _ => .inr
          (hQ0 i)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          (((hint _ _ (hQ0 i)).add (hint _ _ (hQ0 i))).const_mul _) fun y => ?_
        refine (Real.rpow_le_rpow (add_nonneg (hu0 i y) (hu0 _ y))
          (show u i y + u (i - 1) y ≤ 2 * max (u i y) (u (i - 1) y) by
            linarith [le_max_left (u i y) (u (i - 1) y), le_max_right (u i y) (u (i - 1) y)])
          (hQ0 i)).trans ?_
        rw [Real.mul_rpow zero_le_two (le_max_of_le_left (hu0 i y))]
        refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (le_max_of_le_left (hu0 i y)) _) (by positivity)
        · rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (hQle i hi)
        · rcases max_cases (u i y) (u (i - 1) y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · exact le_add_of_nonneg_right (Real.rpow_nonneg (hu0 _ y) _)
          · exact le_add_of_nonneg_left (Real.rpow_nonneg (hu0 _ y) _)
    _ ≤ 2 ^ (m * p) * (P + (v + 1) * P) := by
        rw [integral_const_mul, integral_add (hint _ _ (hQ0 i)) (hint _ _ (hQ0 i))]
        exact mul_le_mul_of_nonneg_left (add_le_add (hmain i hi him) hlow) (by positivity)
    _ = 2 ^ (m * p) * ((v + 2) * D ^ (m * p)) * (1 + n) ^ (m * p) := by
        rw [hP, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- The inverse of the scaling at a point: `1` plus the `i`-th roots of the sums of the loop
integrals of the orders `i` and `i - 1`, over the loops and `1 ≤ i ≤ m`. -/
private def loopScale {l : ℕ} (q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M) (L : ℝ) (m : ℕ)
    (A : Form M) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + ∑ u : Fin l × Fin m, (LinearTransport.loopIntegral L (u.2 + 1) (loopPullback e (q u.1) A) y +
    LinearTransport.loopIntegral L u.2 (loopPullback e (q u.1) A) y) ^ (((u.2 + 1 : ℕ) : ℝ)⁻¹)

section Scale

variable {l : ℕ} {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M} {L : ℝ} (hL : 0 ≤ L) {m : ℕ}
  {A : Form M}

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
include hL in
/-- The roots in the inverse scaling are non-negative. -/
private theorem loopScale_term_nonneg (A : Form M) (u : Fin l × Fin m)
    (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (LinearTransport.loopIntegral L (u.2 + 1) (loopPullback e (q u.1) A) y +
      LinearTransport.loopIntegral L u.2 (loopPullback e (q u.1) A) y) ^
        (((u.2 + 1 : ℕ) : ℝ)⁻¹) :=
  Real.rpow_nonneg (add_nonneg (loopIntegral_loopPullback_nonneg e hL _ _ _ _)
    (loopIntegral_loopPullback_nonneg e hL _ _ _ _)) _

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
include hL in
/-- The inverse scaling is at least `1`. -/
private theorem one_le_loopScale (y : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ loopScale e q L m A y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => loopScale_term_nonneg e hL A u y)

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The inverse scaling is continuous. -/
private theorem continuous_loopScale
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k))
    (hA : IsConnection A) : Continuous (loopScale e q L m A) :=
  continuous_const.add (continuous_finsetSum _ fun u _ =>
    ((continuous_loopIntegral_loopPullback e (hq u.1) hA L _).add
      (continuous_loopIntegral_loopPullback e (hq u.1) hA L _)).rpow_const
        fun _ => .inr (by positivity))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
include hL in
/-- Scaled by the inverse of anything larger, the loop integrals are at most `1`. -/
private theorem inv_pow_mul_loopIntegral_le {D : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hD : loopScale e q L m A y ≤ D) (k : Fin l) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    D⁻¹ ^ i * (LinearTransport.loopIntegral L i (loopPullback e (q k) A) y +
      LinearTransport.loopIntegral L (i - 1) (loopPullback e (q k) A) y) ≤ 1 := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h1 := ((Finset.single_le_sum (fun u _ => loopScale_term_nonneg e hL A u y)
    (Finset.mem_univ (k, (⟨i, by omega⟩ : Fin m)))).trans
      (le_add_of_nonneg_left zero_le_one)).trans hD
  have h2 := pow_le_pow_left₀ (loopScale_term_nonneg e hL A _ y) h1 (i + 1)
  rw [Real.rpow_inv_natCast_pow (add_nonneg (loopIntegral_loopPullback_nonneg e hL _ _ _ _)
    (loopIntegral_loopPullback_nonneg e hL _ _ _ _)) (Nat.succ_ne_zero i)] at h2
  have hD0 : 0 < D := zero_lt_one.trans_le ((one_le_loopScale e hL y).trans hD)
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hD0 _), mul_one]
  exact h2

include hL in
/-- The `m p`-th power of the inverse scaling is integrable on the disc of radius `r < 1` with a
bound by the Sobolev norm. -/
private theorem exists_integral_loopScale_pow_le
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k))
    (himm : ∀ k (t : ℝ × EuclideanSpace ℝ (Fin 2)), ‖t.2‖ ≤ 1 → Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (q k) t))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {p : ℕ} (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ C, 0 ≤ C ∧ ∀ A, IsConnection A →
      (∀ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        LinearTransport.loopIntegral L 0 (loopPullback e (q k) A) y ≤
          C * (1 + sobolevNorm e m p A)) ∧
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, loopScale e q L m A y ^ (m * p) ≤
        C * (1 + sobolevNorm e m p A) ^ (m * p) := by
  obtain ⟨M', hM'⟩ : ∃ M', m * p = M' + 1 := ⟨m * p - 1, by omega⟩
  choose C₁ hC₁ hI using fun k => exists_loopIntegral_le e (hq k) (himm k) hL hr hr1 m p hp hmp
  set S : ℝ := ∑ k, C₁ k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hC₁ k
  set v := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  refine ⟨S + ((Fintype.card (Fin l × Fin m) : ℝ) + 1) ^ M' *
    (v + Fintype.card (Fin l × Fin m) * S), by positivity, fun A hA => ?_⟩
  set n := sobolevNorm e m p A with hn
  have hn0 : 0 ≤ n := sobolevNorm_nonneg e _ _ _
  refine ⟨fun k y hy => ((hI k A hA).1 y hy).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => hC₁ j) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)), ?_⟩
  set ρ : Fin l × Fin m → EuclideanSpace ℝ (Fin 2) → ℝ := fun u y =>
    ((LinearTransport.loopIntegral L (u.2 + 1) (loopPullback e (q u.1) A) y +
      LinearTransport.loopIntegral L u.2 (loopPullback e (q u.1) A) y) ^
        (((u.2 + 1 : ℕ) : ℝ)⁻¹)) ^ (m * p) with hρ
  have hρc : ∀ u, IntegrableOn (ρ u) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := fun u =>
    ((((continuous_loopIntegral_loopPullback e (hq u.1) hA L _).add
      (continuous_loopIntegral_loopPullback e (hq u.1) hA L _)).rpow_const
        fun _ => .inr (by positivity)).pow _).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)
  have hone : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hsum : IntegrableOn (fun y => ∑ u, ρ u y)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := integrable_finsetSum _ fun u _ => hρc u
  calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, loopScale e q L m A y ^ (m * p)
      ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          ((Fintype.card (Fin l × Fin m) : ℝ) + 1) ^ M' * (1 + ∑ u, ρ u y) := by
        refine setIntegral_mono (((continuous_loopScale e hq hA).pow _).continuousOn
          |>.integrableOn_compact (isCompact_closedBall _ _)) ((hone.add hsum).const_mul _)
          fun y => ?_
        simp only [hρ, loopScale, hM']
        exact one_add_sum_pow_le (fun u => loopScale_term_nonneg e hL A u y) M'
    _ = ((Fintype.card (Fin l × Fin m) : ℝ) + 1) ^ M' *
          (v + ∑ u, ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ρ u y) := by
        rw [integral_const_mul, integral_add hone hsum, integral_finsetSum _ fun u _ => hρc u,
          setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ((Fintype.card (Fin l × Fin m) : ℝ) + 1) ^ M' *
          ((v + Fintype.card (Fin l × Fin m) * S) * (1 + n) ^ (m * p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [add_mul]
        refine add_le_add (le_mul_of_one_le_right hv0 (one_le_pow₀ (by linarith))) ?_
        refine (Finset.sum_le_card_nsmul _ _ (S * (1 + n) ^ (m * p)) fun u _ => ?_).trans_eq
          (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])
        exact ((hI u.1 A hA).2 (u.2 + 1) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hC₁ j) (Finset.mem_univ u.1)) (by positivity))
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS0) (by positivity)

end Scale

variable {l N : ℕ} {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M}
  (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k))
  {W : Fin l → Form M → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
  (hW : ∀ j A b, IsConnection A → IsConnection b →
    ContDiff ℝ ∞ fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => W j (A + z.1 • b) z.2)
  {L r : ℝ} (hL : 1 ≤ L) (hr1 : r < 1)
  (hbd : ∀ (j : Fin l) (m n : ℕ) (B : ℝ), ∃ C, 0 ≤ C ∧
    ∀ (A b : Form M) (x : ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ), IsConnection A → IsConnection b →
      |x.1| ≤ L - 1 → 0 < ε →
      (∀ k i, 1 ≤ i → i ≤ m → ε ^ i *
        (LinearTransport.loopIntegral L i (loopPullback e (q k) A) x.2 +
          LinearTransport.loopIntegral L (i - 1) (loopPullback e (q k) A) x.2) ≤ 1) →
      (∀ k i, i ≤ m → ε ^ i *
        (LinearTransport.loopIntegral L i (loopPullback e (q k) b) x.2 +
          LinearTransport.loopIntegral L (i - 1) (loopPullback e (q k) b) x.2) ≤ B) →
      ∀ i ≤ m, ε ^ i * ‖iteratedFDeriv ℝ i
        (fun z => _root_.iteratedDeriv n (fun s : ℝ => W j (A + s • b) z) 0) x‖ ≤ C)
  (idx : Fin N → Fin l) {χ : Fin N → Fin 3 → M → ℝ}
  {σ : Fin N → M → ℝ × EuclideanSpace ℝ (Fin 2)}
  (hχ : ∀ k a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (χ k a))
  (hσ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (σ k))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
include hW in
/-- The derivatives of the weights along a line are smooth in the time and the disc. -/
theorem contDiff_iteratedDeriv_weight (j : Fin l) (n : ℕ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    ContDiff ℝ ∞ fun z => _root_.iteratedDeriv n (fun s : ℝ => W j (A + s • b) z) 0 :=
  (LineJets.contDiff_iteratedDeriv_slice (hW j A b hA hb) n).comp
    (contDiff_prodMk_right (0 : ℝ))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
include hW in
/-- The derivative along a line of the sum of weights carried to the manifold. -/
theorem derivAlong_sum_eq (n : ℕ) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    derivAlong (fun A a x => ∑ k, χ k a x • W (idx k) A (σ k x)) n A b = fun a x =>
      ∑ k, χ k a x • _root_.iteratedDeriv n (fun s : ℝ => W (idx k) (A + s • b) (σ k x)) 0 := by
  funext a x
  have hs : ∀ k, ContDiff ℝ ∞ fun s : ℝ => W (idx k) (A + s • b) (σ k x) := fun k =>
    (hW (idx k) A b hA hb).comp (contDiff_prodMk_left _)
  rw [derivAlong, iteratedDeriv_fun_sum fun k _ =>
    ((hs k).const_smul (χ k a x)).contDiffAt.of_le (mod_cast le_top)]
  exact Finset.sum_congr rfl fun k _ => iteratedDeriv_fun_const_smul_field _ _

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
include hq hW hL hr1 hbd hχ hσ in
/-- **The bound in the smooth norms.**  Where the `σ k` map the supports of the coefficients into
`[-(L - 1), L - 1]` times the disc of radius `r`, the derivatives along lines of the sum of
weights grow like the power `m` of the `C^m` size of the connection. -/
theorem exists_hasCBound_derivAlong_sum
    (hsupp : ∀ k a, σ k '' tsupport (χ k a) ⊆
      Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) (n m : ℕ) :
    ∃ K, ∀ A b R, IsConnection A → IsConnection b → 0 ≤ R → HasCBound e m R A →
      HasCBound e m 1 b → HasCBound e m (K * (1 + R) ^ m)
        (derivAlong (fun A a x => ∑ k, χ k a x • W (idx k) A (σ k x)) n A b) := by
  choose C₁ hC₁ hD using fun k => exists_norm_iteratedFDeriv_loopPullback_le e (hq k)
    (K := Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) m
  set c : ℝ := 4 * L * ∑ k, C₁ k with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ => hC₁ k)
  choose C₂ hC₂ hV using fun j => hbd j m n c
  obtain ⟨K₀, hK₀, hK⟩ := exists_norm_iteratedDeriv_sum_smul_comp_le e hχ hσ m
  refine ⟨K₀ * ((∑ k, C₂ (idx k)) * (1 + c) ^ m), fun A b R hA hb hR hAR hb1 w hw a x => ?_⟩
  rw [derivAlong_sum_eq hW idx n hA hb]
  have hI : ∀ {A' : Form M} {R' : ℝ}, IsConnection A' → 0 ≤ R' → HasCBound e m R' A' →
      ∀ k, ∀ i ≤ m, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearTransport.loopIntegral L i (loopPullback e (q k) A') y +
          LinearTransport.loopIntegral L (i - 1) (loopPullback e (q k) A') y ≤ c * R' := by
    intro A' R' hA' hR' hb' k i hi y hy
    have h : ∀ i ≤ m, LinearTransport.loopIntegral L i (loopPullback e (q k) A') y ≤
        2 * L * ((∑ k, C₁ k) * R') := fun i hi => by
      refine (intervalIntegral.integral_mono_on (by linarith)
        ((((contDiff_loopPullback e (hq k) hA').continuous_iteratedFDeriv
          (mod_cast le_top)).comp (Continuous.prodMk_left y)).norm.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => (hD k A' hA' (t, y) ⟨ht, hy⟩ R'
          (fun w hw a => hb' w hw a _) i hi).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => hC₁ j) (Finset.mem_univ k)) hR')).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    refine (add_le_add (h i hi) (h (i - 1) ((Nat.sub_le i 1).trans hi))).trans_eq ?_
    rw [hc]
    ring
  set ε : ℝ := (1 + c * R)⁻¹ with hε
  have hcR : 0 ≤ c * R := mul_nonneg hc0 hR
  have hε0 : 0 < ε := inv_pos.2 (by linarith)
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine (hK _ (fun k => contDiff_iteratedDeriv_weight hW (idx k) n hA hb) a x
    (fun k => C₂ (idx k) * ((1 + c) ^ m * (1 + R) ^ m))
    (fun k => mul_nonneg (hC₂ _) (by positivity)) (fun k hx i hi => ?_) w hw).trans_eq ?_
  · obtain ⟨ht, hy⟩ := hsupp k a ⟨x, hx, rfl⟩
    have hy1 := closedBall_subset_closedBall hr1.le hy
    have h := hV (idx k) A b (σ k x) ε hA hb (abs_le.2 ht) hε0
      (fun k' i' hi' him' => ?_) (fun k' i' him' => ?_) i hi
    · rw [hε, inv_pow, inv_mul_le_iff₀ (pow_pos (by linarith) i)] at h
      refine h.trans ?_
      rw [mul_comm _ (C₂ (idx k)), ← mul_pow]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by linarith) hi).trans
        (pow_le_pow_left₀ (by linarith) (by nlinarith) m)) (hC₂ _)
    · refine (mul_le_mul (pow_le_of_le_one hε0.le hε1 (by omega))
        (hI hA hR hAR k' i' him' _ hy1) (add_nonneg (loopIntegral_loopPullback_nonneg e
          (by linarith) _ _ _ _) (loopIntegral_loopPullback_nonneg e (by linarith) _ _ _ _))
        hε0.le).trans ?_
      rw [hε, inv_mul_le_iff₀ (by linarith)]
      linarith
    · refine (mul_le_of_le_one_left (add_nonneg (loopIntegral_loopPullback_nonneg e
        (by linarith) _ _ _ _) (loopIntegral_loopPullback_nonneg e (by linarith) _ _ _ _))
        (pow_le_one₀ hε0.le hε1)).trans ((hI hb zero_le_one hb1 k' i' him' _ hy1).trans_eq
          (mul_one c))
  · rw [← Finset.sum_mul]
    ring

variable (hdens : ∀ k a, ∃ C, ∀ f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f →
    (∀ z, 0 ≤ f z) → ∫ x in tsupport (χ k a), f (σ k x) ∂Manifold.frameVolume e.toFun ≤
      C * ∫ z in Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, f z)
  (himm : ∀ k (t : ℝ × EuclideanSpace ℝ (Fin 2)), ‖t.2‖ ≤ 1 → Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (q k) t))

include hq hW hL hr1 hbd hχ hσ hdens himm in
/-- **The bound in the Sobolev norms.**  For `p ≥ 2` and `m p > 2` the derivatives along lines of
the sum of weights grow like the power `m` of the `L^p_m` norm of the connection. -/
theorem exists_sobolevNorm_derivAlong_sum_le (hr : 0 < r) (n m p : ℕ) (hp : 2 ≤ p)
    (hmp : 2 < m * p) :
    ∃ K, ∀ A b, IsConnection A → IsConnection b → sobolevNorm e m p b ≤ 1 →
      sobolevNorm e m p (derivAlong (fun A a x => ∑ k, χ k a x • W (idx k) A (σ k x)) n A b) ≤
        K * (1 + sobolevNorm e m p A) ^ m := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨S, hS0, hI⟩ := exists_integral_loopScale_pow_le e hL0 hq himm hr hr1 hp hmp
  choose C₂ hC₂ hV using fun j => hbd j m n (max 1 (4 * S))
  set C : ℝ := ∑ k, C₂ (idx k) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => hC₂ _
  obtain ⟨K₀, hK₀, hK⟩ := exists_sobolevNorm_sum_smul_comp_le e hχ hσ hdens m
  set Kp : ℝ := ((m : ℝ) + 1) * C ^ p * (2 * L * (2 ^ (m * p) * (2 * S * 2 ^ (m * p)))) with hKp
  refine ⟨K₀ * max Kp 1, fun A b hA hb hb1 => ?_⟩
  rw [derivAlong_sum_eq hW idx n hA hb]
  set n₀ := sobolevNorm e m p A with hn
  have hn0 : 0 ≤ n₀ := sobolevNorm_nonneg e _ _ _
  have hb0 : 0 ≤ sobolevNorm e m p b := sobolevNorm_nonneg e _ _ _
  rw [mul_assoc]
  refine hK p (fun k z => _root_.iteratedDeriv n (fun s : ℝ => W (idx k) (A + s • b) z) 0)
    (max Kp 1 * (1 + n₀) ^ m) (mod_cast le_trans (by norm_num) hp)
    (fun k => contDiff_iteratedDeriv_weight hW (idx k) n hA hb) (by positivity) fun k => ?_
  simp only [Real.rpow_natCast]
  set D : EuclideanSpace ℝ (Fin 2) → ℝ := fun y =>
    loopScale e q L m A y + loopScale e q L m b y with hD
  have hDA : ∀ y, loopScale e q L m A y ≤ D y := fun y =>
    le_add_of_nonneg_right (zero_le_one.trans (one_le_loopScale e hL0 y))
  have hDb : ∀ y, loopScale e q L m b y ≤ D y := fun y =>
    le_add_of_nonneg_left (zero_le_one.trans (one_le_loopScale e hL0 y))
  have hD1 : ∀ y, 1 ≤ D y := fun y => (one_le_loopScale e hL0 y).trans (hDA y)
  have hDc : Continuous D := (continuous_loopScale e hq hA).add (continuous_loopScale e hq hb)
  have hVb : ∀ z ∈ Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (fun z => _root_.iteratedDeriv n
        (fun s : ℝ => W (idx k) (A + s • b) z) 0) z‖ ^ p ≤
      ((m : ℝ) + 1) * C ^ p * D z.2 ^ (m * p) := by
    rintro z ⟨ht, hy⟩
    have hD0 : 0 < D z.2 := zero_lt_one.trans_le (hD1 _)
    refine (Finset.sum_le_card_nsmul _ _ (C ^ p * D z.2 ^ (m * p)) fun i hi => ?_).trans_eq
      (by simp [mul_assoc])
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have h := hV (idx k) A b z _ hA hb (abs_le.2 ht) (inv_pos.2 hD0)
      (fun k' i' hi' him' => inv_pow_mul_loopIntegral_le e hL0 (hDA _) k' hi' him')
      (fun k' i' him' => ?_) i him
    · rw [inv_pow, inv_mul_le_iff₀ (pow_pos hD0 i), mul_comm] at h
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul
        (Finset.single_le_sum (fun j _ => hC₂ (idx j)) (Finset.mem_univ k))
        (pow_le_pow_right₀ (hD1 _) him) (by positivity) hC0)) p
    · rcases Nat.eq_zero_or_pos i' with rfl | hi'
      · rw [pow_zero, one_mul]
        have h1 : LinearTransport.loopIntegral L 0 (loopPullback e (q k') b) z.2 ≤ S * 2 :=
          ((hI b hb).1 k' z.2 hy).trans (mul_le_mul_of_nonneg_left (by linarith) hS0)
        exact le_trans (by linarith) (le_max_right 1 (4 * S))
      · exact (inv_pow_mul_loopIntegral_le e hL0 (hDb _) k' hi' him').trans (le_max_left _ _)
  have hDint : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, D y ^ (m * p) ≤
      2 ^ (m * p) * (2 * S * 2 ^ (m * p)) * (1 + n₀) ^ (m * p) := by
    have hint : ∀ {B : Form M}, IsConnection B → IntegrableOn
        (fun y => loopScale e q L m B y ^ (m * p))
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := fun hB =>
      ((continuous_loopScale e hq hB).pow _).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have hsc : ∀ {B : Form M}, IsConnection B → sobolevNorm e m p B ≤ 1 + 2 * n₀ →
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, loopScale e q L m B y ^ (m * p) ≤
          S * (2 ^ (m * p) * (1 + n₀) ^ (m * p)) := fun {B} hB hn => by
      refine (hI B hB).2.trans (mul_le_mul_of_nonneg_left ?_ hS0)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [sobolevNorm_nonneg e m p B]) (by linarith) _
    refine (setIntegral_mono ((hDc.pow _).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)) (((hint hA).add (hint hb)).const_mul _) fun y =>
      LoopSobolev.add_pow_le_two_pow (zero_le_one.trans (one_le_loopScale e hL0 y))
        (zero_le_one.trans (one_le_loopScale e hL0 y)) (m * p)).trans ?_
    rw [integral_const_mul, integral_add' (hint hA) (hint hb)]
    calc _ ≤ (2 : ℝ) ^ (m * p) * (S * (2 ^ (m * p) * (1 + n₀) ^ (m * p)) +
          S * (2 ^ (m * p) * (1 + n₀) ^ (m * p))) := mul_le_mul_of_nonneg_left
          (add_le_add (hsc hA (by linarith)) (hsc hb (by linarith))) (by positivity)
      _ = _ := by ring
  have hcont : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (fun z => _root_.iteratedDeriv n
        (fun s : ℝ => W (idx k) (A + s • b) z) 0) z‖ ^ p :=
    continuous_finsetSum _ fun i _ => ((contDiff_iteratedDeriv_weight hW (idx k) n hA hb)
      |>.continuous_iteratedFDeriv (mod_cast le_top)).norm.pow p
  have hbox : IsCompact (Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hDi : 0 ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, D y ^ (m * p) :=
    integral_nonneg fun y => pow_nonneg (zero_le_one.trans (hD1 y)) _
  calc _ ≤ ∫ z in Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ((m : ℝ) + 1) * C ^ p * D z.2 ^ (m * p) :=
        setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hbox)
          ((continuous_const.mul ((hDc.comp continuous_snd).pow _)).continuousOn
            |>.integrableOn_compact hbox) hbox.measurableSet hVb
    _ = ((m : ℝ) + 1) * C ^ p * ((L - 1 - -(L - 1)) *
          ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, D y ^ (m * p)) := by
        rw [integral_const_mul, setIntegral_prod_snd (by linarith) _ fun y => D y ^ (m * p)]
    _ ≤ ((m : ℝ) + 1) * C ^ p *
          (2 * L * (2 ^ (m * p) * (2 * S * 2 ^ (m * p)) * (1 + n₀) ^ (m * p))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (by linarith) hDint hDi (by linarith)
    _ = Kp * (1 + n₀) ^ (m * p) := by rw [hKp]; ring
    _ ≤ max Kp 1 ^ p * (1 + n₀) ^ (m * p) := by
        gcongr
        exact (le_max_left Kp 1).trans (le_self_pow₀ (le_max_right Kp 1) (by omega))
    _ = _ := by rw [mul_pow, pow_mul]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
include hW hL hbd in
/-- The difference of the weights at two connections is bounded by the first loop integrals of
the difference of the connections. -/
theorem exists_norm_weight_sub_le (j : Fin l) :
    ∃ C, 0 ≤ C ∧ ∀ A A' (z : ℝ × EuclideanSpace ℝ (Fin 2)), IsConnection A → IsConnection A' →
      |z.1| ≤ L - 1 → ‖W j A z - W j A' z‖ ≤
        C * ∑ k, LinearTransport.loopIntegral L 0 (loopPullback e (q k) (A - A')) z.2 := by
  obtain ⟨C, hC, hV⟩ := hbd j 0 1 2
  refine ⟨C, hC, fun A A' z hA hA' hz => ?_⟩
  set b := A - A' with hb
  set u : Fin l → ℝ := fun k => LinearTransport.loopIntegral L 0 (loopPullback e (q k) b) z.2
  have hu0 : ∀ k, 0 ≤ u k := fun k =>
    loopIntegral_loopPullback_nonneg e (zero_le_one.trans hL) _ _ _ _
  have hlim : Filter.Tendsto (fun t => C * t) (𝓝[>] (∑ k, u k)) (𝓝 (C * ∑ k, u k)) :=
    ((continuous_id.tendsto _).const_mul C).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := (Finset.sum_nonneg fun k _ => hu0 k).trans_lt ht
  set b' := t⁻¹ • b with hb'
  have hb'c : IsConnection b' := (hA.sub hA').smul _
  set g : ℝ → ℍ[ℝ] := fun s => W j (A' + s • b') z with hg
  have hgd : Differentiable ℝ g :=
    ((hW j A' b' hA' hb'c).comp (contDiff_prodMk_left z)).differentiable (by simp)
  have hbound : ∀ s ∈ (univ : Set ℝ), ‖deriv g s‖ ≤ C := fun s _ => by
    have h := hV (A' + s • b') b' z 1 (hA'.add (hb'c.smul s)) hb'c hz one_pos
      (fun k i h1 h2 => absurd (h1.trans h2) (Nat.not_succ_le_self 0)) (fun k i hi => ?_) 0 le_rfl
    · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, iteratedDeriv_one] at h
      simp only [add_assoc, ← add_smul] at h
      rwa [deriv_comp_const_add (f := g) (a := s) (x := 0), add_zero] at h
    · obtain rfl : i = 0 := Nat.le_zero.1 hi
      rw [pow_zero, one_mul]
      have h1 : LinearTransport.loopIntegral L 0 (loopPullback e (q k) b') z.2 ≤ 1 := by
        have h2 : u k ≤ t := (Finset.single_le_sum (fun k _ => hu0 k) (Finset.mem_univ k)).trans
          ht.le
        simp only [u, LinearTransport.loopIntegral, norm_iteratedFDeriv_zero] at h2
        simp only [LinearTransport.loopIntegral, norm_iteratedFDeriv_zero, hb',
          loopPullback_smul, Pi.smul_apply, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos ht0, intervalIntegral.integral_const_mul]
        rwa [inv_mul_le_iff₀ ht0, mul_one]
      exact (add_le_add h1 h1).trans_eq (by norm_num)
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ => hgd s) hbound
    (mem_univ (0 : ℝ)) (mem_univ t)
  simp only [hg, hb', smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, zero_mul, zero_smul,
    add_zero, hb, add_sub_cancel, sub_zero, Real.norm_eq_abs, abs_of_pos ht0] at h
  exact h

include hq hW hL hr1 hbd hχ hσ hdens himm in
/-- **The Lipschitz bound.**  In the `L^p` norms, uniformly in `p ≥ 1`, the sum of weights is
Lipschitz in the connection. -/
theorem exists_sobolevNorm_sum_sub_le :
    ∃ K, ∀ (p : ℝ) (A A' : Form M), 1 ≤ p → IsConnection A → IsConnection A' →
      sobolevNorm e 0 p ((fun a x => ∑ k, χ k a x • W (idx k) A (σ k x)) -
          fun a x => ∑ k, χ k a x • W (idx k) A' (σ k x)) ≤
        K * sobolevNorm e 0 p (A - A') := by
  choose C₁ hC₁ hH using fun k => exists_integral_loopPullback_le e (hq k) L
    (fun t ht => himm k t (mem_closedBall_zero_iff.1 ht.2)) 0
  choose C₂ hC₂ hV using exists_norm_weight_sub_le e hW hL hbd
  set S : ℝ := ∑ k, C₁ k with hS
  set C : ℝ := ∑ k, C₂ (idx k) with hC
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hC₁ k
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => hC₂ _
  obtain ⟨K₀, hK₀, hK⟩ := exists_sobolevNorm_sum_smul_comp_le e hχ hσ hdens 0
  refine ⟨K₀ * ((2 * L + 1) * C * ((l : ℝ) + 1) * ((l : ℝ) + 1) * (2 * L + 1) * S),
    fun p A A' hp hA hA' => ?_⟩
  set b := A - A' with hbdef
  have hb : IsConnection b := hA.sub hA'
  set n := sobolevNorm e 0 p b with hn
  have hn0 : 0 ≤ n := sobolevNorm_nonneg e _ _ _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [show ((fun a x => ∑ k, χ k a x • W (idx k) A (σ k x)) -
      fun a x => ∑ k, χ k a x • W (idx k) A' (σ k x)) =
      fun a x => ∑ k, χ k a x • (fun z => W (idx k) A z - W (idx k) A' z) (σ k x) by
    funext a x; simp [smul_sub, Finset.sum_sub_distrib], mul_assoc]
  have hWc : ∀ j {B : Form M}, IsConnection B → ContDiff ℝ ∞ (W j B) := fun j B hB => by
    have h := (hW j B B hB hB).comp (contDiff_prodMk_right (0 : ℝ))
    simpa [Function.comp_def] using h
  refine hK p (fun k z => W (idx k) A z - W (idx k) A' z)
    ((2 * L + 1) * C * ((l : ℝ) + 1) * ((l : ℝ) + 1) * (2 * L + 1) * S * n) hp
    (fun k => (hWc _ hA).sub (hWc _ hA')) (by positivity) fun k => ?_
  set u : Fin l → EuclideanSpace ℝ (Fin 2) → ℝ := fun k' y =>
    LinearTransport.loopIntegral L 0 (loopPullback e (q k') b) y with hu
  have hu0 : ∀ k' y, 0 ≤ u k' y := fun k' y =>
    loopIntegral_loopPullback_nonneg e (by linarith) _ _ _ _
  have huc : ∀ k', Continuous (u k') := fun k' =>
    continuous_loopIntegral_loopPullback e (hq k') hb L 0
  have hpt : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), |z.1| ≤ L - 1 →
      ‖W (idx k) A z - W (idx k) A' z‖ ≤ C * ∑ k', u k' z.2 := fun z hz =>
    (hV (idx k) A A' z hA hA' hz).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hC₂ (idx j)) (Finset.mem_univ k))
      (Finset.sum_nonneg fun k' _ => hu0 k' _))
  -- the integrals
  have hB := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hbox : IsCompact (Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    isCompact_Icc.prod hB
  have hup : ∀ k', ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, u k' y ^ p ≤
      ((2 * L + 1) * (S * n)) ^ p := fun k' => by
    have hac : Continuous fun z => ‖loopPullback e (q k') b z‖ :=
      (contDiff_loopPullback e (hq k') hb).continuous.norm
    have hacp : Continuous fun z => ‖loopPullback e (q k') b z‖ ^ p :=
      hac.rpow_const fun _ => .inr hp0.le
    have hy : Continuous fun y => ∫ t in Icc (-L) L, ‖loopPullback e (q k') b (t, y)‖ ^ p :=
      continuous_parametric_integral_of_continuous
        (f := fun y t => ‖loopPullback e (q k') b (t, y)‖ ^ p)
        (hacp.comp continuous_swap) isCompact_Icc
    calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, u k' y ^ p
        ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, (2 * L + 1) ^ p *
            ∫ t in Icc (-L) L, ‖loopPullback e (q k') b (t, y)‖ ^ p := by
          refine setIntegral_mono (((huc k').rpow_const fun _ => .inr hp0.le).continuousOn
            |>.integrableOn_compact hB)
            ((continuous_const.mul hy).continuousOn.integrableOn_compact hB) fun y => ?_
          have huy : u k' y = ∫ t in Icc (-L) L, ‖loopPullback e (q k') b (t, y)‖ := by
            simp only [hu, LinearTransport.loopIntegral, norm_iteratedFDeriv_zero,
              intervalIntegral.integral_of_le (by linarith : -L ≤ L),
              integral_Icc_eq_integral_Ioc]
          rw [huy]
          refine (rpow_setIntegral_le hp (fun t => norm_nonneg _) measure_Icc_lt_top.ne
            ((hac.comp (Continuous.prodMk_left y)).continuousOn.integrableOn_compact isCompact_Icc)
            ((hacp.comp (Continuous.prodMk_left y)).continuousOn.integrableOn_compact
              isCompact_Icc)).trans_eq ?_
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring_nf
      _ = (2 * L + 1) ^ p * ∫ z in Icc (-L) L ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
            ‖loopPullback e (q k') b z‖ ^ p := by
          rw [integral_const_mul, ← LoopSobolev.setIntegral_swap volume volume
            (G := fun t y => ‖loopPullback e (q k') b (t, y)‖ ^ p) hacp isCompact_Icc hB,
            Measure.volume_eq_prod, setIntegral_prod (fun z => ‖loopPullback e (q k') b z‖ ^ p)
              (hacp.continuousOn.integrableOn_compact (isCompact_Icc.prod hB))]
      _ ≤ (2 * L + 1) ^ p * (S * n) ^ p := by
          refine mul_le_mul_of_nonneg_left (le_trans (setIntegral_mono_set
            (hacp.continuousOn.integrableOn_compact
              (isCompact_Icc.prod (isCompact_closedBall _ 1)))
            (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) p)
            (prod_mono_right (closedBall_subset_closedBall hr1.le)).eventuallyLE) ?_)
            (by positivity)
          have h := hH k' p b hp hb
          simp only [zero_add, Finset.sum_range_one, norm_iteratedFDeriv_zero] at h
          exact h.trans (Real.rpow_le_rpow (mul_nonneg (hC₁ k') hn0) (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => hC₁ j) (Finset.mem_univ k')) hn0) hp0.le)
      _ = _ := (Real.mul_rpow (by linarith) (mul_nonneg hS0 hn0)).symm
  simp only [zero_add, Finset.sum_range_one, norm_iteratedFDeriv_zero]
  set P : ℝ := ((2 * L + 1) * (S * n)) ^ p with hP
  have hP0 : 0 ≤ P := by positivity
  have hup' : ∀ k', IntegrableOn (fun y => u k' y ^ p)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := fun k' =>
    ((huc k').rpow_const fun _ => .inr hp0.le).continuousOn.integrableOn_compact hB
  calc ∫ z in Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖W (idx k) A z - W (idx k) A' z‖ ^ p
      ≤ ∫ z in Icc (-(L - 1)) (L - 1) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          C ^ p * (((l : ℝ) + 1) ^ p * ∑ k', u k' z.2 ^ p) := by
        refine setIntegral_mono_on ((((hWc _ hA).continuous.sub (hWc _ hA').continuous).norm
          |>.rpow_const fun _ => .inr hp0.le).continuousOn.integrableOn_compact hbox)
          ((continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun k' _ =>
            ((huc k').comp continuous_snd).rpow_const fun _ => .inr hp0.le))).continuousOn
            |>.integrableOn_compact hbox) hbox.measurableSet fun z hz => ?_
        refine (Real.rpow_le_rpow (norm_nonneg _) (hpt z (abs_le.2 hz.1)) hp0.le).trans ?_
        rw [Real.mul_rpow hC0 (Finset.sum_nonneg fun k' _ => hu0 k' _)]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
          Finset.univ hp fun k' _ => hu0 k' _).trans (mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun k' _ => Real.rpow_nonneg (hu0 k' _) _))) (by positivity)
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Real.rpow_le_rpow (Nat.cast_nonneg l) (by linarith) (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
    _ = C ^ p * (((l : ℝ) + 1) ^ p * ((2 * (L - 1)) *
          ∑ k', ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, u k' y ^ p)) := by
        rw [integral_const_mul, integral_const_mul,
          setIntegral_prod_snd (by linarith) _ fun y => ∑ k', u k' y ^ p,
          integral_finsetSum _ fun k' _ => hup' k', sub_neg_eq_add, ← two_mul]
    _ ≤ C ^ p * (((l : ℝ) + 1) ^ p * ((2 * L + 1) ^ p * (((l : ℝ) + 1) ^ p * P))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_)
          (by positivity)) (by positivity)
        · exact (show 2 * (L - 1) ≤ 2 * L + 1 by linarith).trans
            (Real.self_le_rpow_of_one_le (by linarith) hp)
        · refine (Finset.sum_le_sum fun k' _ => hup k').trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
            (Real.self_le_rpow_of_one_le (by simp) hp)) hP0
        · exact Finset.sum_nonneg fun k' _ => integral_nonneg fun y => Real.rpow_nonneg (hu0 k' y) _
        · positivity
    _ = _ := by
        rw [hP, ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow hC0 (by positivity)]
        congr 1
        ring

end InstantonFloer.Closed
