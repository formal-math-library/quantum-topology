/-
The flow of a loop of connections does not depend on the perturbation or the shift.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Conjugation

/-!
# The flow of a loop and the perturbation

Let the perturbation and the shift shrink to zero along a path from a connection to its gauge
transform. The families at the two ends are conjugate, so they have equal flows and cancel in the
rectangle.

## Main results

* `FarTopology.InstantonClosed.gradientDeriv_element_smul`: linearity in the perturbation.
* `FarTopology.InstantonClosed.isSpectralFlow_loop_perturbation`: the flow of a loop for the zero
  perturbation and shift is the flow for all.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- The derivative of the gradient is linear in the perturbation. -/
theorem gradientDeriv_element_smul (c : ℝ) (A b : Form M) :
    P.gradientDeriv (c • π) A b = c • P.gradientDeriv π A b := by
  have h : ∀ (B : Form M) a x, P.gradient (c • π) B a x = c • P.gradient π B a x := fun B a x => by
    show (∑' i, (c * π.1 i) • P.grad i B a x) = c • ∑' i, π.1 i • P.grad i B a x
    simp only [mul_smul]
    exact tsum_const_smul'' c
  funext a x
  simp only [PerturbationFamily.gradientDeriv, h, Pi.smul_apply]
  exact deriv_fun_const_smul_field c _

variable [CompactSpace M] [T2Space M]

/-- The Hessians of the shrunk data near a parameter. -/
theorem eventually_norm_shrunk_sub_le (δ : ℝ) {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ a, Continuous fun p : ℝ × M => B p.1 a p.2) {X : Type*} [TopologicalSpace X]
    {q : X → ℝ × ℝ} (hq : Continuous q) (r : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 r, ∀ v,
      ‖shiftedEnd P ((q s).1 • π) ((q s).1 * δ) (hB (q s).2) v -
          shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB (q r).2) v‖ ≤
        ε * (‖v‖ + ‖shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB (q r).2) v‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_gradientDerivEnd_le P π
  have h1 := (((continuous_snd.comp hq).tendsto r)).eventually
    (eventually_norm_shiftedEnd_sub_le P ((q r).1 • π) ((q r).1 * δ) hB hc (q r).2 (half_pos hε))
  have h2 : ∀ᶠ s in 𝓝 r, |(q s).1 - (q r).1| * (C + |δ|) < ε / 2 := by
    have hcc : Continuous fun s => |(q s).1 - (q r).1| * (C + |δ|) := by fun_prop
    exact hcc.continuousAt.eventually (Iio_mem_nhds (by simpa using half_pos hε))
  filter_upwards [h1, h2] with s hs hs' v
  set w := shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB (q r).2) v
  have he : shiftedEnd P ((q s).1 • π) ((q s).1 * δ) (hB (q s).2) v -
      shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB (q s).2) v =
      ((q s).1 - (q r).1) • (gradientDerivEnd P π (hB (q s).2) v - δ • v) := by
    refine toPair_injective ?_
    simp only [map_sub, map_smul, toPair_shiftedEnd, gradientDerivEnd, toPair_liftPairMap]
    simp only [hessian, gradientDeriv_element_smul]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [sub_smul, smul_sub, mul_smul]
    all_goals abel
  rw [show shiftedEnd P ((q s).1 • π) ((q s).1 * δ) (hB (q s).2) v - w =
    (shiftedEnd P ((q s).1 • π) ((q s).1 * δ) (hB (q s).2) v -
      shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB (q s).2) v) +
    (shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB (q s).2) v - w) from (sub_add_sub_cancel _ _ _).symm,
    he]
  refine (norm_add_le _ _).trans ((add_le_add ?_ (hs v)).trans_eq (b := ε / 2 * (‖v‖ + ‖w‖) +
    ε / 2 * (‖v‖ + ‖w‖)) (by ring))
  rw [norm_smul, Real.norm_eq_abs]
  have h3 : ‖gradientDerivEnd P π (hB (q s).2) v - δ • v‖ ≤ (C + |δ|) * ‖v‖ := by
    rw [add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hC _ v) ?_)
    rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs'.le (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (half_pos hε).le)

/-- **The flow of a loop does not see the perturbation or the shift.** -/
theorem isSpectralFlow_loop_perturbation {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M}
    {B : ℝ → Form M} (hB : IsPath A (gaugeTransform e g A) B) (δ : ℝ) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P (0 : P.Element) 0 (B t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n := by
  have hBc := continuous_of_isPath hB
  set D : ℝ × ℝ → _ := fun q => shiftedHessian P (q.1 • π) (q.1 * δ) (B q.2)
  have hD0 : ∀ t, D (0, t) = shiftedHessian P (0 : P.Element) 0 (B t) := fun t => by simp [D]
  have hD1 : ∀ t, D (1, t) = shiftedHessian P π δ (B t) := fun t => by simp [D]
  have hex : ∀ q : ℝ → ℝ × ℝ, Continuous q → ∀ {α β : ℝ}, α ≤ β →
      ∃ m, SpectralFlow.IsSpectralFlow (fun r => D (q r)) α β m := fun q hq α β hαβ =>
    SpectralFlow.exists_isSpectralFlow_of_regularOperator hαβ toPair toPair_injective
      (T := fun r => shiftedEnd P ((q r).1 • π) ((q r).1 * δ) (hB.2.2.1 (q r).2))
      (fun r _ μ => eigenspace_shiftedHessian P _ _ _ μ)
      (fun r _ => regularOperator_shiftedEnd P _ _ _)
      fun r _ ε hε => (eventually_norm_shrunk_sub_le P π δ hB.2.2.1 hBc hq r hε).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨l, hl⟩ := hex (fun r => (r, 0)) (by fun_prop) zero_le_one
  obtain ⟨m, hm⟩ := hex (fun t => (1, t)) (by fun_prop) zero_le_one
  have hr : SpectralFlow.IsSpectralFlow (fun r => D (r, 1)) 0 1 l := by
    refine hl.of_eigenspace_eq_map (conjPairEquiv hg) fun r μ => ?_
    simp only [D, hB.1, hB.2.1]
    exact eigenspace_shiftedHessian_gaugeTransform P _ _ hg (hB.1 ▸ hB.2.2.1 0) μ
  set γ₀ : ℝ → ℝ × ℝ := fun r => (min r 1, max (r - 1) 0)
  set γ₁ : ℝ → ℝ × ℝ := fun r => (max (r - 1) 0, min r 1)
  have hrest : ∀ {α : ℝ} (_ : 1 ≤ α), min α (1 : ℝ) = 1 ∧ max (α - 1) 0 = α - 1 := fun h =>
    ⟨min_eq_right h, max_eq_left (by linarith)⟩
  have hγ₀ : SpectralFlow.IsSpectralFlow (fun r => D (γ₀ r)) 0 2 (l + m) := by
    refine (hl.congr_family fun r hr => ?_).append ?_
    · simp [γ₀, hr.2]
    · have := SpectralFlow.IsSpectralFlow.shift (D := fun r => D (γ₀ r)) (α := 0) (β := 1) 1
        (hm.congr_family fun t ht => by simp [γ₀, ht.1])
      norm_num at this
      exact this
  have hγ₁ : SpectralFlow.IsSpectralFlow (fun r => D (γ₁ r)) 0 2 (n + l) := by
    refine ((h.congr_family fun r hr => (hD0 r).symm).congr_family fun r hr => ?_).append ?_
    · simp [γ₁, hr.2]
    · have := SpectralFlow.IsSpectralFlow.shift (D := fun r => D (γ₁ r)) (α := 0) (β := 1) 1
        (hr.congr_family fun t ht => by simp [γ₁, ht.1])
      norm_num at this
      exact this
  set W : ℝ → ℝ → ℝ × ℝ := fun w r => (1 - w) • γ₀ r + w • γ₁ r
  have hW : Continuous fun p : ℝ × ℝ => W p.1 p.2 := by fun_prop
  have key := SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_two toPair
    toPair_injective (D := fun w r => D (W w r))
    (T := fun w r => shiftedEnd P ((W w r).1 • π) ((W w r).1 * δ) (hB.2.2.1 (W w r).2))
    (fun w _ r _ μ => eigenspace_shiftedHessian P _ _ _ μ)
    (fun w _ r _ => regularOperator_shiftedEnd P _ _ _)
    (fun w _ r _ ε hε => (eventually_norm_shrunk_sub_le P π δ hB.2.2.1 hBc hW (w, r) hε).filter_mono
      nhdsWithin_le_nhds)
    (fun w _ => by norm_num [W, γ₀, γ₁, sub_smul])
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (n := l + m) (by simpa [W] using hγ₀)
  obtain rfl : m = n := by
    have := (show SpectralFlow.IsSpectralFlow (fun r => D (γ₁ r)) 0 2 (l + m) by
      simpa [W] using key).unique hγ₁
    omega
  exact hm.congr_family fun t _ => hD1 t

end FarTopology.InstantonClosed

end
