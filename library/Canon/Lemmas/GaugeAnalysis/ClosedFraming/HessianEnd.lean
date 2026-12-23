/-
The perturbed Hessian on smooth pairs is a solvable operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GradientTerm
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric

/-!
# The Hessian of a perturbed functional as a solvable operator

On the fields of smooth pairs the derivative of the gradient of a perturbation is symmetric,
bounded in square mean, and, as a series of terms bounded by the weights, in every jet norm of
order at least two.  So the Hessian at every connection is a solvable operator: compactness and
elliptic regularity hold for it on smooth pairs.

## Main definitions and results

* `FarTopology.InstantonClosed.hessianEnd`: the Hessian on the fields.
* `FarTopology.InstantonClosed.exists_jetNorm_gradientDerivEnd_le`: the bounds in high orders.
* `FarTopology.InstantonClosed.solvableOperator_hessianEnd`: solvability.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A : Form M} (hA : IsConnection A)

include hA in
/-- The derivative of the gradient gives smooth pairs. -/
theorem isSmoothPair_gradientDeriv {b : Form M} (hb : IsConnection b) :
    IsSmoothPair ((0 : M → ℍ[ℝ]), P.gradientDeriv π A b) :=
  ⟨contMDiff_const, fun _ => by simp, isConnection_gradientDeriv P π hA hb⟩

/-- The derivative of the gradient on the fields. -/
def gradientDerivEnd : End ℝ (PairFields e) :=
  liftPairMap (fun u => (0, P.gradientDeriv π A u.2))
    (fun _ hu => isSmoothPair_gradientDeriv P π hA hu.2.2)
    (fun _ _ hu hv => by
      simp only [Prod.snd_add, gradientDeriv_add P π hA hu.2.2 hv.2.2, Prod.mk_add_mk, add_zero])
    fun _ c hu => by
      simp only [Prod.smul_snd, gradientDeriv_smul P π hA hu.2.2, Prod.smul_mk, smul_zero]

/-- The Hessian of the perturbed functional on the fields. -/
def hessianEnd : End ℝ (PairFields e) := extendedHessianEnd hA + gradientDerivEnd P π hA

/-- The Hessian on the fields is the Hessian. -/
theorem toPair_hessianEnd (u : PairFields e) :
    toPair (hessianEnd P π hA u) = hessian P π A (toPair u) := by
  rw [hessianEnd, LinearMap.add_apply, map_add, toPair_extendedHessianEnd, gradientDerivEnd,
    toPair_liftPairMap]
  rfl

/-- The inner product with the field of a form. -/
theorem inner_formField {b : Form M} (hb : IsConnection b) (w : PairFields e) :
    ⟪formField e b hb, w⟫ = l2Inner e b (toPair w).2 := by
  rw [inner_eq_integral_pairInner, show toPair (formField e b hb) = (0, b) from toPair_ofPair _ _]
  simp [l2Inner, pairInner]

/-- The derivative of the gradient is the field of a form. -/
theorem gradientDerivEnd_eq (u : PairFields e) :
    gradientDerivEnd P π hA u = formField e (P.gradientDeriv π A (toPair u).2)
      (isConnection_gradientDeriv P π hA (isSmoothPair_toPair u).2.2) := rfl

/-- The derivative of the gradient is symmetric. -/
theorem isSymmetric_gradientDerivEnd : (gradientDerivEnd P π hA).IsSymmetric := fun u v => by
  rw [real_inner_comm _ u, gradientDerivEnd_eq, gradientDerivEnd_eq, inner_formField,
    inner_formField]
  exact l2Inner_gradientDeriv_comm P π hA (isSmoothPair_toPair u).2.2 (isSmoothPair_toPair v).2.2

/-- The derivative of the gradient is bounded in square mean by the norm of the perturbation. -/
theorem exists_norm_gradientDerivEnd_le_mul : ∃ K : ℝ, 0 ≤ K ∧ ∀ (π : P.Element) {A : Form M}
    (hA : IsConnection A) (u : PairFields e),
      ‖gradientDerivEnd P π hA u‖ ≤ K * P.norm π * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  refine ⟨K, hK0, fun π {A} hA u => ?_⟩
  have hN : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair u
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg hK0 hN) (norm_nonneg _)) ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    gradientDerivEnd_eq, inner_formField, inner_eq_integral_pairInner u u]
  rw [show toPair (formField e _ (isConnection_gradientDeriv P π hA h2)) =
    (0, P.gradientDeriv π A (toPair u).2) from toPair_ofPair _ _]
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  refine (hK π A _ hA h2).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine integral_mono (hint (continuous_finsetSum _ fun a _ => (h2 a).1.continuous.norm.fun_pow 2))
    (hint ((h1.continuous.inner h1.continuous).add (continuous_finsetSum _ fun a _ =>
      (h2 a).1.continuous.inner (h2 a).1.continuous))) fun x => ?_
  simp only [pairInner, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The derivative of the gradient is bounded in square mean. -/
theorem exists_norm_gradientDerivEnd_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Form M} (hA : IsConnection A)
    (u : PairFields e), ‖gradientDerivEnd P π hA u‖ ≤ C * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_mul P
  exact ⟨K * P.norm π,
    mul_nonneg hK0 (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)),
    fun hA u => hK π hA u⟩

/-- The terms of the derivative of the gradient. -/
def gradientDerivTerm (i : ℕ) (u : PairFields e) : PairFields e :=
  formField e (derivAlong (P.grad i) 1 A (toPair u).2)
    (isConnection_derivAlong_grad P i hA (isSmoothPair_toPair u).2.2)

/-- The partial sums converge to the derivative of the gradient in the weak sense. -/
theorem tendsto_inner_sum_gradientDerivTerm (u w : PairFields e) :
    Tendsto (fun n => ⟪∑ i ∈ Finset.range n, π.1 i • gradientDerivTerm P hA i u, w⟫) atTop
      (𝓝 ⟪gradientDerivEnd P π hA u, w⟫) := by
  rw [gradientDerivEnd_eq, inner_formField]
  refine (hasSum_l2Inner_gradientDeriv P π hA (isSmoothPair_toPair u).2.2
    (isSmoothPair_toPair w).2.2).tendsto_sum_nat.congr fun n => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, gradientDerivTerm, inner_formField]
  rw [show derivAlong (P.grad i) 1 A (toPair u).2 = fun a x =>
    _root_.deriv (fun r : ℝ => P.grad i (A + r • (toPair u).2) a x) 0 from
      funext fun a => funext fun x => by simp [derivAlong, iteratedDeriv_one]]

variable [T2Space M]

/-- **The derivative of the gradient is bounded in every jet norm of order at least two.** -/
theorem exists_jetNorm_gradientDerivEnd_le {m : ℕ} (hm : 2 ≤ m) : ∃ C : ℝ, ∀ u : PairFields e,
    jetNorm e.toFun m ⇑(gradientDerivEnd P π hA u) ≤ C * jetNorm e.toFun m ⇑u := by
  have hterm : ∀ k, 2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ i (u : PairFields e),
      jetNorm e.toFun k ⇑(gradientDerivTerm P hA i u) ≤
        C * P.weight i * jetNorm e.toFun k ⇑u := fun k hk => by
    obtain ⟨K, hK, hKb⟩ := exists_sobolevNorm_derivAlong_grad_le P hA hk
    obtain ⟨C, hC, hCb⟩ := exists_jetNorm_formField_le (e := e) k
    obtain ⟨D, hD, hDb⟩ := exists_sobolevNorm_le_jetNorm (e := e) k
    refine ⟨C * K * D, by positivity, fun i u => ?_⟩
    refine (hCb _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hKb i _ (isSmoothPair_toPair u).2.2).trans
      (mul_le_mul_of_nonneg_left (hDb u) (mul_nonneg hK (P.weight_pos i).le))) hC).trans_eq ?_
    ring
  set v : ℕ → ℝ := fun i => P.weight i * |π.1 i|
  have hv : Summable v := PerturbationFamily.Element.summable P π
  have hv0 : ∀ i, 0 ≤ v i := fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hpart : ∀ k, 2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℕ) (u : PairFields e),
      jetNorm e.toFun k ⇑(∑ i ∈ s, π.1 i • gradientDerivTerm P hA i u) ≤
        C * (∑ i ∈ s, v i) * jetNorm e.toFun k ⇑u := fun k hk => by
    obtain ⟨C, hC, hCb⟩ := hterm k hk
    refine ⟨C, hC, fun s u => ?_⟩
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, FrameFields.coe_zero, mul_zero, zero_mul]
      have h0 := jetNorm_const_smul (0 : ℝ) k u.contMDiff e.isFrame
      rw [zero_smul, abs_zero, zero_mul] at h0
      exact h0.le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FrameFields.coe_add, mul_add, add_mul]
      refine (jetNorm_add_le e.isFrame k (π.1 a • gradientDerivTerm P hA a u).contMDiff
        (FrameFields.contMDiff _)).trans (add_le_add ?_ ih)
      rw [FrameFields.coe_smul, jetNorm_const_smul _ k (FrameFields.contMDiff _) e.isFrame]
      exact (mul_le_mul_of_nonneg_left (hCb a u) (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨C, hC0, hC⟩ := hpart m hm
  refine ⟨C * ∑' i, v i, fun u => ?_⟩
  set S : ℕ → PairFields e := fun n => ∑ i ∈ Finset.range n, π.1 i • gradientDerivTerm P hA i u
  have hCau : ∀ k, ∀ ε > 0, ∃ N, ∀ a, N ≤ a → ∀ b, N ≤ b →
      jetNorm e.toFun k (⇑(S a) - ⇑(S b)) < ε := fun k ε hε => by
    obtain ⟨D, hD, hDb⟩ := hpart (max k 2) (le_max_right _ _)
    set J := jetNorm e.toFun (max k 2) ⇑u
    have hJ : 0 ≤ J := jetNorm_nonneg _ _
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hv.hasSum.tendsto_sum_nat.cauchySeq)
      (ε / (D * J + 1)) (by positivity)
    have hab : ∀ a b, N ≤ b → b ≤ a → jetNorm e.toFun k (⇑(S a) - ⇑(S b)) < ε := by
      intro a b hb hba
      rw [← FrameFields.coe_sub, show S a - S b = ∑ i ∈ Finset.Ico b a,
        π.1 i • gradientDerivTerm P hA i u from (Finset.sum_Ico_eq_sub _ hba).symm]
      refine ((jetNorm_mono (le_max_left k 2) _).trans (hDb _ u)).trans_lt ?_
      have h := hN a (hb.trans hba) b hb
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hba,
        abs_of_nonneg (Finset.sum_nonneg fun i _ => hv0 i), lt_div_iff₀ (by positivity)] at h
      nlinarith [Finset.sum_nonneg (s := Finset.Ico b a) fun i _ => hv0 i]
    refine ⟨N, fun a ha b hb => ?_⟩
    rcases le_total b a with h | h
    · exact hab a b hb h
    · have hn : ⇑(S a) - ⇑(S b) = (-1 : ℝ) • (⇑(S b) - ⇑(S a)) := by simp
      rw [hn, jetNorm_const_smul (u := ⇑(S b) - ⇑(S a)) _ k ((S b).contMDiff.sub (S a).contMDiff)
        e.isFrame]
      simpa using hab b a ha h
  obtain ⟨g, hg, hgl⟩ :=
    exists_contMDiff_tendsto_of_cauchy e.isFrame (fun n => (S n).contMDiff) hCau
  have hlim : Tendsto S atTop (𝓝 (FrameFields.mk e.isFrame g hg)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (hgl.congr fun n => by rw [FrameFields.norm_eq]; rfl)
  have heq : FrameFields.mk e.isFrame g hg = gradientDerivEnd P π hA u :=
    ext_inner_right ℝ fun w => tendsto_nhds_unique (hlim.inner tendsto_const_nhds)
      (tendsto_inner_sum_gradientDerivTerm P π hA u w)
  rw [heq] at hlim
  refine jetNorm_le_of_tendsto hCau hlim fun n => (hC _ u).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hv.sum_le_tsum _ fun i _ => hv0 i) hC0) (jetNorm_nonneg _ _)

/-- **The Hessian of the perturbed functional is a solvable operator on smooth pairs.** -/
theorem solvableOperator_hessianEnd : SpectralFlow.SolvableOperator (hessianEnd P π hA) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨C, -, hC⟩ := exists_norm_gradientDerivEnd_le P π
  exact solvableOperator_add_of_jetBounded inner_imaginarySymbol imaginarySymbol_clifford hY hD
    (isSymmetric_extendedHessianEnd hA) (isSymmetric_gradientDerivEnd P π hA)
    ⟨C, fun u => hC hA u⟩ (k := 2) fun n hn => exists_jetNorm_gradientDerivEnd_le P π hA hn

end FarTopology.InstantonClosed
