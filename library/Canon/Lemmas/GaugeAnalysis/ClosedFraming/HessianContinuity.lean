/-
The perturbed Hessian depends continuously on the connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivLipschitz
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Mathlib.Topology.CompactOpen

/-!
# Continuity of the Hessian in the connection

The derivative of the gradient of a perturbation is Lipschitz in the connection, from the supremum
to the operator norm of square mean.  With the pointwise bound for the extended Hessian, the Hessian
is Lipschitz in the supremum of the connection.

## Main results

* `FarTopology.InstantonClosed.exists_norm_hessianEnd_sub_le`: the bound in square mean.
* `FarTopology.InstantonClosed.eventually_forall_norm_sub_le`: continuous families are uniform.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A jointly continuous family of forms on a compact space tends uniformly to its value. -/
theorem eventually_forall_norm_sub_le {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [CompactSpace M] {B : X → Form M} (hB : ∀ a, Continuous fun p : X × M => B p.1 a p.2) (t : X)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ s in 𝓝 t, ∀ a x, ‖B s a x - B t a x‖ ≤ ρ := by
  refine eventually_all.2 fun a => ?_
  set F := (ContinuousMap.mk _ (hB a)).curry
  filter_upwards [(F.continuous.tendsto t).eventually (Metric.closedBall_mem_nhds (F t) hρ)]
    with s hs x
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := F s) (g := F t) x).trans
    (Metric.mem_closedBall.1 hs)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- A pointwise bound gives one in square mean. -/
theorem norm_le_mul_of_pointwise {u v : PairFields e} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖u x‖ ≤ C * ‖v x‖) : ‖u‖ ≤ C * ‖v‖ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _)) ?_
  rw [FrameFields.norm_eq, FrameFields.norm_eq, mul_pow,
    meanNorm_sq e.isFrame u.contMDiff.continuous, meanNorm_sq e.isFrame v.contMDiff.continuous, ← integral_const_mul]
  refine integral_mono (u.contMDiff.continuous.norm.fun_pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.fun_mul
      (v.contMDiff.continuous.norm.fun_pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun x => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The extended Hessians of near connections are near pointwise. -/
theorem norm_extendedHessianEnd_sub_le {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') {ρ : ℝ} (hρ : ∀ a x, ‖A' a x - A a x‖ ≤ ρ) (u : PairFields e) (x : M) :
    ‖(extendedHessianEnd hA' u - extendedHessianEnd hA u) x‖ ≤ 12 * ρ * ‖u x‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0 x)
  set N := ‖u x‖
  have hq : ∀ k, ‖(u x).1 k‖ ≤ N := fun k => PiLp.norm_apply_le (u x).1 k
  have hl : ∀ (a : Fin 3) (q : ℍ[ℝ]), ‖q‖ ≤ N → ‖⁅A' a x - A a x, q⁆‖ ≤ 2 * ρ * N := fun a q h => by
    rw [Ring.lie_def]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_mul_le (A' a x - A a x) q).trans
      (mul_le_mul (hρ a x) h (norm_nonneg _) hρ0)
    have h2 := (norm_mul_le q (A' a x - A a x)).trans
      (mul_le_mul h (hρ a x) (norm_nonneg _) (norm_nonneg (u x)))
    linarith
  set U := toPair u
  set d : PairValue :=
    pairVec (extendedHessian e A' U) x - pairVec (extendedHessian e A U) x
  have hN : ‖(extendedHessianEnd hA' u - extendedHessianEnd hA u) x‖ = ‖d‖ := by
    rw [FrameFields.coe_sub, Pi.sub_apply, Submodule.coe_norm, Submodule.coe_sub,
      ← pairVec_toPair, ← pairVec_toPair, toPair_extendedHessianEnd, toPair_extendedHessianEnd]
  have hk : ∀ k, ‖d k‖ ≤ 6 * ρ * N := by
    intro k
    refine Fin.cases ?_ (fun a => ?_) k
    · rw [show d 0 = -(⁅A' 0 x - A 0 x, U.2 0 x⁆ + ⁅A' 1 x - A 1 x, U.2 1 x⁆ +
          ⁅A' 2 x - A 2 x, U.2 2 x⁆) by
        simp [d, pairVec, extendedHessian, covAdjoint, Fin.sum_univ_three, Ring.lie_def,
          sub_mul, mul_sub]
        abel, norm_neg]
      exact (norm_add₃_le).trans
        (by linarith [hl 0 (U.2 0 x) (hq 1), hl 1 (U.2 1 x) (hq 2), hl 2 (U.2 2 x) (hq 3)])
    · rw [show d a.succ = ⁅A' a x - A a x, U.1 x⁆ +
          ⁅A' (a + 1) x - A (a + 1) x, U.2 (a + 2) x⁆ +
            -⁅A' (a + 2) x - A (a + 2) x, U.2 (a + 1) x⁆ by
        fin_cases a <;>
          · simp [d, pairVec, extendedHessian, covDeriv, starCovCurl, Ring.lie_def,
              sub_mul, mul_sub]
            abel]
      refine (norm_add₃_le).trans ?_
      rw [norm_neg]
      linarith [hl a (U.1 x) (hq 0), hl (a + 1) (U.2 (a + 2) x) (hq (a + 2 : Fin 3).succ),
        hl (a + 2) (U.2 (a + 1) x) (hq (a + 1 : Fin 3).succ)]
  rw [hN]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hk 0) 2, pow_le_pow_left₀ (norm_nonneg _) (hk 1) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hk 2) 2, pow_le_pow_left₀ (norm_nonneg _) (hk 3) 2]

/-- The derivatives of the gradient at near connections are near in square mean, with a constant
times the norm of the perturbation. -/
theorem exists_norm_gradientDerivEnd_sub_le_mul [T2Space M] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ),
      0 < ρ → (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖gradientDerivEnd P π hA' u - gradientDerivEnd P π hA u‖ ≤ K * P.norm π * ρ * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_gradientDeriv_sub_le P
  refine ⟨K, hK0, fun π {A A'} hA hA' ρ hρ hd u => ?_⟩
  have hN : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set c : Form M := A' + (-1 : ℝ) • A
  have hc : IsConnection c := hA'.add (hA.smul _)
  have hb : IsConnection (toPair u).2 := (isSmoothPair_toPair u).2.2
  have h := hK π A c _ ρ hA hc hb hρ fun a x => by simpa [c, ← sub_eq_add_neg] using hd a x
  rw [show A + c = A' by simp [c]] at h
  set D := gradientDerivEnd P π hA' u - gradientDerivEnd P π hA u
  have hD : toPair D =
      (0, P.gradientDeriv π A' (toPair u).2 - P.gradientDeriv π A (toPair u).2) := by
    rw [map_sub, gradientDerivEnd_eq, gradientDerivEnd_eq, formField, formField]
    erw [toPair_ofPair, toPair_ofPair]
    rw [Prod.mk_sub_mk, sub_zero]
  have hD2 : ‖D‖ ^ 2 = l2Inner e (toPair D).2 (toPair D).2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, hD]
    simp [l2Inner, pairInner]
  have hu : l2Inner e (toPair u).2 (toPair u).2 ≤ ‖u‖ ^ 2 := by
    set F := formField e _ hb
    have h1 : l2Inner e (toPair u).2 (toPair u).2 = ⟪F, F⟫ := by
      rw [inner_formField, show toPair F = (0, (toPair u).2) from toPair_ofPair _ _]
    have h2 : l2Inner e (toPair u).2 (toPair u).2 = ⟪F, u⟫ := (inner_formField hb u).symm
    have h3 : ‖F‖ ≤ ‖u‖ := by
      have h4 := (h1.symm.trans h2).trans_le (real_inner_le_norm F u)
      rw [real_inner_self_eq_norm_sq, sq] at h4
      rcases (norm_nonneg F).eq_or_lt with h0 | h0
      · exact h0 ▸ norm_nonneg u
      · exact le_of_mul_le_mul_left h4 h0
    rw [h1, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hD2, hD, mul_pow _ ‖u‖]
  exact h.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

/-- The derivatives of the gradient at near connections are near in square mean. -/
theorem exists_norm_gradientDerivEnd_sub_le [T2Space M] : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : Form M}
    (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), 0 < ρ →
      (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖gradientDerivEnd P π hA' u - gradientDerivEnd P π hA u‖ ≤ C * ρ * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_sub_le_mul P
  exact ⟨K * P.norm π, mul_nonneg hK0 (tsum_nonneg fun i =>
    mul_nonneg (P.weight_pos i).le (abs_nonneg _)), hK π⟩

/-- **The Hessians of near connections are near in square mean.** -/
theorem exists_norm_hessianEnd_sub_le [T2Space M] : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : Form M}
    (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), 0 < ρ →
      (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖hessianEnd P π hA' u - hessianEnd P π hA u‖ ≤ C * ρ * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_gradientDerivEnd_sub_le P π
  refine ⟨12 + C, by positivity, fun {A A'} hA hA' ρ hρ hd u => ?_⟩
  simp only [hessianEnd, LinearMap.add_apply]
  rw [add_sub_add_comm, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_mul_of_pointwise (by positivity)
    (norm_extendedHessianEnd_sub_le hA hA' hd u)) (hC hA hA' ρ hρ hd u))

end FarTopology.InstantonClosed
