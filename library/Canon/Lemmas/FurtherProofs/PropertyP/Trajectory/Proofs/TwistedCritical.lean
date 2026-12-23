/-
Connections in the slice at a twisted critical point.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.GradientTaylor
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.TwistedSlice

/-!
# The distance from a critical point

In the slice at a critical point without kernel among the twisted forms, the distance of a twisted
connection from the critical point is bounded by the gradient of the perturbed Chern-Simons function
at the connection.

## Main results

* `FurtherProofs.PropertyP.exists_l2Inner_le_vectorField`: the bound in square mean.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField covAdjoint hessian
  l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {γ : Form M}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {P : PerturbationFamily e}
  {π : P.Element}

omit [T2Space M] [CompactSpace M] in
/-- The Hessian at a critical point and the gradient at a connection near it. -/
theorem hessian_snd_eq (hγ : InstantonFloer.Closed.IsConnection γ) (hγ0 : vectorField P π γ = 0)
    {c : Form M} (hc : InstantonFloer.Closed.IsConnection c) (a : Fin 3) (x : M) :
    (hessian P π γ (0, c)).2 a x = vectorField P π (γ + c) a x - ⁅c (a + 1) x, c (a + 2) x⁆ -
      (P.gradient π (γ + c) - P.gradient π γ - P.gradientDeriv π γ c) a x := by
  have h1 := congrFun (congrFun hγ0 a) x
  simp only [vectorField, Pi.add_apply, Pi.zero_apply] at h1
  have hs := starCurvature_add_sub (e := e) hγ hc a x
  have h0 : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
    simp [OrientedFrame.deriv, Pi.zero_def, Manifold.frameDeriv_fun_const]
  simp only [hessian, InstantonFloer.Closed.extendedHessian, vectorField, Prod.snd_add,
    Pi.add_apply, InstantonFloer.Closed.covDeriv, InstantonFloer.Closed.starCovCurl, h0,
    Pi.zero_apply, Ring.lie_def, mul_zero, zero_mul, sub_zero, zero_add, Pi.sub_apply] at hs ⊢
  linear_combination (norm := abel) -hs - h1

/-- **The distance from a critical point** in its slice is bounded by the gradient. -/
theorem exists_l2Inner_le_vectorField [Finite G] (ht : IsTwist e.toFun q)
    (hγ : InstantonFloer.Closed.IsConnection γ) (hγ0 : vectorField P π γ = 0)
    (hreg : ∀ b, IsConnection (𝓡 3) q b → hessian P π γ (0, b) = 0 → b = 0) :
    ∃ r > 0, ∃ C > 0, ∀ c, IsConnection (𝓡 3) q c → covAdjoint e γ c = 0 →
      (∀ i x, ‖c i x‖ ≤ r) → l2Inner e c c ≤
        C * l2Inner e (vectorField P π (γ + c)) (vectorField P π (γ + c)) := by
  obtain ⟨C, hC, hgap⟩ := exists_gap_of_isTwisted P ht hγ hreg
  obtain ⟨K, hK, hT⟩ := exists_sqMean_gradient_taylor_le P
  set D := 4 + (K * P.norm π) ^ 2
  set r := 1 / (6 * C * D + 1)
  have hr : 0 < r := by positivity
  refine ⟨r, hr, 6 * C, by positivity, fun c hc hco hcr => ?_⟩
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f (frameVolume e.toFun) :=
    integrable_of_continuous e.isFrame
  have hQ : ∀ b : Form M, l2Inner e b b = ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂frameVolume e.toFun := fun b => by
    simp only [l2Inner, real_inner_self_eq_norm_sq]
  have hcont : ∀ {b : Form M}, InstantonFloer.Closed.IsConnection b →
      Integrable (fun x => ∑ a, ‖b a x‖ ^ 2) (frameVolume e.toFun) := fun hb =>
    hint (continuous_finsetSum _ fun a _ => (hb a).1.continuous.norm.fun_pow 2)
  have hγc : InstantonFloer.Closed.IsConnection (γ + c) := hγ.add hc.closed
  set W := vectorField P π (γ + c) with hWdef
  have hW : InstantonFloer.Closed.IsConnection W := isConnection_vectorField P π hγc
  set T := P.gradient π (γ + c) - P.gradient π γ - P.gradientDeriv π γ c
  have hT' := hT π γ c r hγ hc.closed hr hcr
  have hTi : InstantonFloer.Closed.IsConnection T := fun a =>
    ⟨(((P.isConnection_gradient π hγc a).1.sub (P.isConnection_gradient π hγ a).1).sub
      (isConnection_gradientDeriv P π hγ hc.closed a).1), fun x => by
        simp [T, (P.isConnection_gradient π hγc a).2 x, (P.isConnection_gradient π hγ a).2 x,
          (isConnection_gradientDeriv P π hγ hc.closed a).2 x]⟩
  -- the Hessian
  set u := hessianEnd P π hγ (formField e c hc.closed)
  have hu : toPair u = hessian P π γ (0, c) := by rw [toPair_hessianEnd, toPair_formField]
  have hH : InstantonFloer.Closed.IsConnection (hessian P π γ (0, c)).2 := by
    rw [← hu]
    exact (isSmoothPair_toPair u).2.2
  have hu' : u = formField e _ hH := toPair_injective (by
    rw [hu, toPair_formField]
    refine Prod.ext ?_ rfl
    show covAdjoint e γ c + 0 = 0
    rw [hco, add_zero])
  have h1 : l2Inner e (hessian P π γ (0, c)).2 (hessian P π γ (0, c)).2 ≤
      3 * l2Inner e W W + 3 * D * r ^ 2 * l2Inner e c c := by
    have h2 : ∀ x, ∑ a, ‖(hessian P π γ (0, c)).2 a x‖ ^ 2 ≤ 3 * (∑ a, ‖W a x‖ ^ 2) +
        12 * r ^ 2 * (∑ a, ‖c a x‖ ^ 2) + 3 * ∑ a, ‖T a x‖ ^ 2 := fun x => by
      have h3 : ∀ a, ‖(hessian P π γ (0, c)).2 a x‖ ^ 2 ≤
          3 * ‖W a x‖ ^ 2 + 12 * r ^ 2 * ‖c (a + 2) x‖ ^ 2 + 3 * ‖T a x‖ ^ 2 := fun a => by
        have h4 : ‖⁅c (a + 1) x, c (a + 2) x⁆‖ ≤ 2 * r * ‖c (a + 2) x‖ := by
          rw [Ring.lie_def, two_mul, add_mul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hcr _ x) (norm_nonneg _)
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hcr _ x) (norm_nonneg _)
        have h5 : ‖(hessian P π γ (0, c)).2 a x‖ ≤ ‖W a x‖ + 2 * r * ‖c (a + 2) x‖ + ‖T a x‖ := by
          rw [hessian_snd_eq hγ hγ0 hc.closed]
          exact (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
            (add_le_add_right h4 _)) _)
        refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
        nlinarith [sq_nonneg (‖W a x‖ - 2 * r * ‖c (a + 2) x‖), sq_nonneg (‖W a x‖ - ‖T a x‖),
          sq_nonneg (2 * r * ‖c (a + 2) x‖ - ‖T a x‖)]
      refine (Finset.sum_le_sum fun a _ => h3 a).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight 2) fun a => 12 * r ^ 2 * ‖c a x‖ ^ 2]
      rfl
    rw [hQ, hQ W]
    refine (integral_mono (hcont hH) ((((hcont hW).const_mul _).fun_add
      ((hcont hc.closed).const_mul _)).fun_add ((hcont hTi).const_mul _)) h2).trans ?_
    rw [integral_add (((hcont hW).const_mul _).fun_add ((hcont hc.closed).const_mul _))
      ((hcont hTi).const_mul _), integral_add ((hcont hW).const_mul _)
        ((hcont hc.closed).const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, ← hQ c, ← hQ T]
    simp only [D]
    linarith
  have h3 : l2Inner e c c ≤ C * ‖u‖ ^ 2 := hgap c hc
  rw [hu', norm_sq_formField] at h3
  have h4 : 3 * C * D * r ^ 2 ≤ 1 / 2 := by
    have h5 : r ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    have h6 : (6 * C * D + 1) * r = 1 := mul_one_div_cancel (by positivity)
    have h7 : 0 ≤ C * D * r := by positivity
    nlinarith
  have h5 : 0 ≤ l2Inner e c c := by
    rw [hQ]
    exact integral_nonneg fun x => by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hC.le, mul_le_mul_of_nonneg_right h4 h5]

end FurtherProofs.PropertyP
