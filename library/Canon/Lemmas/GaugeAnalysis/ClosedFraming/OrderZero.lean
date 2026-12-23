/-
Operators of order zero on smooth pairs, extended to the completion and lifted to every order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity

/-!
# Operators of order zero

An operator on smooth pairs has order zero when it is bounded in square mean and in every jet norm
of order at least two.  Multiplication by a smooth field of endomorphisms and the derivative of
the gradient of a perturbation have order zero.  Such an operator extends to the completion, and a
combination of such operators with coefficients that are bounded smooth in the time has lifts of
that kind to every order of the scale.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsJetBounded K`: order zero.
* `FarTopology.InstantonClosed.Cylinder.IsJetBounded.extension`: the extension.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isJetBounded_gradientDerivEnd`: the gradient.
* `FarTopology.InstantonClosed.Cylinder.exists_lifts_sum`: the lifts.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The operator has order zero: bounded in square mean and in every jet norm from the second. -/
structure IsJetBounded (K : End ℝ (PairFields e)) : Prop where
  /-- It is bounded in square mean. -/
  exists_norm_le : ∃ C : ℝ, ∀ u, ‖K u‖ ≤ C * ‖u‖
  /-- It is bounded in every jet norm of order at least two. -/
  exists_jetNorm_le : ∀ n, 2 ≤ n → ∃ C : ℝ, ∀ u : PairFields e,
    jetNorm e.toFun n ⇑(K u) ≤ C * jetNorm e.toFun n ⇑u

namespace IsJetBounded

variable {K L : End ℝ (PairFields e)}

/-- Sums have order zero. -/
theorem add (hK : IsJetBounded K) (hL : IsJetBounded L) : IsJetBounded (K + L) := by
  refine ⟨?_, fun n hn => ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_norm_le
    obtain ⟨D, hD⟩ := hL.exists_norm_le
    exact ⟨C + D, fun u => (norm_add_le _ _).trans ((add_le_add (hC u) (hD u)).trans_eq
      (add_mul _ _ _).symm)⟩
  · obtain ⟨C, hC⟩ := hK.exists_jetNorm_le n hn
    obtain ⟨D, hD⟩ := hL.exists_jetNorm_le n hn
    refine ⟨C + D, fun u => ?_⟩
    rw [LinearMap.add_apply, FrameFields.coe_add, add_mul]
    exact (jetNorm_add_le e.isFrame n (K u).contMDiff (L u).contMDiff).trans
      (add_le_add (hC u) (hD u))

/-- Multiples have order zero. -/
theorem smul (hK : IsJetBounded K) (c : ℝ) : IsJetBounded (c • K) := by
  refine ⟨?_, fun n hn => ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_norm_le
    refine ⟨|c| * C, fun u => ?_⟩
    rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)
  · obtain ⟨C, hC⟩ := hK.exists_jetNorm_le n hn
    refine ⟨|c| * C, fun u => ?_⟩
    rw [LinearMap.smul_apply, FrameFields.coe_smul, jetNorm_const_smul c n (K u).contMDiff
      e.isFrame, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

/-- The opposite has order zero. -/
theorem neg (hK : IsJetBounded K) : IsJetBounded (-K) := by
  simpa using hK.smul (-1)

/-- Differences have order zero. -/
theorem sub (hK : IsJetBounded K) (hL : IsJetBounded L) : IsJetBounded (K - L) := by
  rw [sub_eq_add_neg]
  exact hK.add hL.neg

/-- Composites have order zero. -/
theorem comp (hK : IsJetBounded K) (hL : IsJetBounded L) : IsJetBounded (K * L) := by
  refine ⟨?_, fun n hn => ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_norm_le
    obtain ⟨D, hD⟩ := hL.exists_norm_le
    refine ⟨|C| * D, fun u => ?_⟩
    rw [mul_assoc]
    exact ((hC (L u)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hD u) (abs_nonneg C))
  · obtain ⟨C, hC⟩ := hK.exists_jetNorm_le n hn
    obtain ⟨D, hD⟩ := hL.exists_jetNorm_le n hn
    refine ⟨|C| * D, fun u => ?_⟩
    rw [mul_assoc]
    exact ((hC (L u)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (jetNorm_nonneg _ _))).trans
      (mul_le_mul_of_nonneg_left (hD u) (abs_nonneg C))

/-- The identity has order zero. -/
theorem one : IsJetBounded (1 : End ℝ (PairFields e)) :=
  ⟨⟨1, fun _ => (one_mul _).ge⟩, fun _ _ => ⟨1, fun _ => (one_mul _).ge⟩⟩

/-- The extension of an operator of order zero to the completion. -/
def extension (hK : IsJetBounded K) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  (K.mkContinuousOfExistsBound hK.exists_norm_le).completion

/-- The extension on smooth pairs. -/
@[simp]
theorem extension_coe (hK : IsJetBounded K) (u : PairFields e) :
    hK.extension (u : Completion (PairFields e)) = (K u : Completion (PairFields e)) := by
  simp [extension]

/-- The extension of a symmetric operator is symmetric. -/
theorem inner_extension (hK : IsJetBounded K) (hs : K.IsSymmetric)
    (x y : Completion (PairFields e)) : ⟪hK.extension x, y⟫ = ⟪x, hK.extension y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u v => simp [Completion.inner_coe, hs u v]

variable [T2Space M] {A : Form M} (hA : IsConnection A)

/-- An operator of order zero is bounded on every order from the second. -/
theorem isScaleBounded (hK : IsJetBounded K) {n : ℕ} (hn : 2 ≤ n) :
    (solvableOperator_extendedHessianEnd (e := e) hA).IsScaleBounded n n K := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (solvableOperator_extendedHessianEnd hA) n
  obtain ⟨b, hb, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD
    (solvableOperator_extendedHessianEnd hA) n
  obtain ⟨C, hC⟩ := hK.exists_jetNorm_le n hn
  refine ⟨b * (|C| * a), fun u => (hge _).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC u).trans ?_) hb
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (jetNorm_nonneg n _)).trans
    (mul_le_mul_of_nonneg_left (hle u) (abs_nonneg C))

/-- The lift to an order lies over the extension. -/
theorem inclusion_pow_scaleMap (hK : IsJetBounded K) {n : ℕ} (hn : 2 ≤ n)
    (x : Completion (PairFields e)) :
    ((solvableOperator_extendedHessianEnd hA).inclusion ^ n)
        (SolvableOperator.scaleMap (hK.isScaleBounded hA hn) x) =
      hK.extension (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  have h : ∀ u : PairFields e,
      (hT.inclusion ^ n) (hT.embed n u) = (u : Completion (PairFields e)) := fun u => by
    simpa [SolvableOperator.embed_zero] using hT.inclusion_pow_embed 0 n u
  exact DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
    (f := (hT.inclusion ^ n).comp (SolvableOperator.scaleMap (hK.isScaleBounded hA hn)))
    (f' := hK.extension.comp (hT.inclusion ^ n)) fun u => by
      simp only [ContinuousLinearMap.comp_apply, SolvableOperator.scaleMap_embed]
      rw [h, h, extension_coe]) x

end IsJetBounded

/-- **Multiplication by a smooth field of endomorphisms has order zero.** -/
theorem isJetBounded_of_pointwise {K : End ℝ (PairFields e)}
    {Z : M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z)
    (h : ∀ (u : PairFields e) x, K u x = Z x (u x)) : IsJetBounded K := by
  have hb : ∀ n, ∃ C : ℝ, ∀ u : PairFields e,
      jetNorm e.toFun n ⇑(K u) ≤ C * jetNorm e.toFun n ⇑u := fun n => by
    obtain ⟨C, -, hC⟩ := exists_jetNorm_clm_le e.isFrame n hZ
    exact ⟨C, fun u => by rw [funext (h u)]; exact hC _ u.contMDiff⟩
  refine ⟨?_, fun n _ => hb n⟩
  obtain ⟨C, hC⟩ := hb 0
  exact ⟨C, fun u => by simpa [FrameFields.norm_eq, jetNorm] using hC u⟩

variable [T2Space M] (P : PerturbationFamily e) (π : P.Element) {A : Form M} (hA : IsConnection A)

/-- **The derivative of the gradient of a perturbation has order zero.** -/
theorem isJetBounded_gradientDerivEnd : IsJetBounded (gradientDerivEnd P π hA) := by
  obtain ⟨C, -, hC⟩ := exists_norm_gradientDerivEnd_le P π
  exact ⟨⟨C, hC hA⟩, fun n hn => exists_jetNorm_gradientDerivEnd_le P π hA hn⟩

variable {κ : Type*} [Fintype κ] {K : κ → End ℝ (PairFields e)}

/-- **Lifts of a combination.**  With coefficients bounded smooth in the time a combination of
operators of order zero has lifts, bounded smooth in the time, to every order from the second. -/
theorem exists_lifts_sum (hK : ∀ k, IsJetBounded (K k)) {c : κ → ℝ → ℝ}
    (hc : ∀ k j, IsBddSmooth j (c k)) :
    ∃ Bs : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ n, 2 ≤ n → ∀ j, IsBddSmooth j (Bs n)) ∧
      (∀ n, 2 ≤ n → ∀ t x, ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bs n t x) =
        (∑ k, c k t • (hK k).extension)
          (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x)) ∧
      ∀ n, 2 ≤ n → ∀ t u, Bs n t ((solvableOperator_extendedHessianEnd hA).embed n u) =
        (solvableOperator_extendedHessianEnd hA).embed n (∑ k, c k t • K k u) := by
  classical
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  set L : ℕ → κ → Completion (PairFields e) →L[ℝ] Completion (PairFields e) := fun n k =>
    if hn : 2 ≤ n then SolvableOperator.scaleMap ((hK k).isScaleBounded hA hn) else 0
  refine ⟨fun n t => ∑ k, c k t • L n k, fun n hn j => ?_, fun n hn t x => ?_, fun n hn t u => ?_⟩
  · have h : ∀ s : Finset κ, IsBddSmooth j fun t => ∑ k ∈ s, c k t • L n k := fun s => by
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        clear hn
        induction j with
        | zero => exact ⟨continuous_const, 0, fun _ => ContinuousLinearMap.opNorm_zero.le⟩
        | succ j ih => exact ⟨⟨0, fun _ => ContinuousLinearMap.opNorm_zero.le⟩, _,
            fun t => hasDerivAt_const t 0, ih⟩
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using ((hc a j).map
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (L n a))).add ih
    exact h Finset.univ
  · simp only [_root_.sum_apply, smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [L, dif_pos hn, (hK k).inclusion_pow_scaleMap hA hn]
  · simp only [_root_.sum_apply, smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [L, dif_pos hn, SolvableOperator.scaleMap_embed]

end FarTopology.InstantonClosed.Cylinder

end
