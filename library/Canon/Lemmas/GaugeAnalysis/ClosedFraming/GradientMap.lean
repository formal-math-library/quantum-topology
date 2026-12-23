/-
The gradient of a perturbation as a smooth map between orders of the scale.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GradientTerms
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The gradient as a smooth map

For a connection `A₀` and an order `n ≥ 2` of the scale of its extended Hessian the gradients,
divided by their weights, form one smooth map of fields into bounded sequences, with derivatives
bounded on bounded sets.  Summing with the coefficients of the perturbation gives a map of the
perturbation and the field that is linear in the perturbation, smooth, and whose derivative in
the field is the derivative of the gradient.

## Main results

* `FarTopology.InstantonClosed.exists_contDiff_gradientMap`: the map.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of a sum of forms. -/
theorem formField_add {b c : Form M} (hb : IsConnection b) (hc : IsConnection c)
    (h : IsConnection (b + c)) : formField e (b + c) h = formField e b hb + formField e c hc :=
  toPair_injective <| by
    rw [map_add]
    refine (toPair_ofPair _ _).trans (Eq.symm ?_)
    exact (congrArg₂ (· + ·) (toPair_ofPair _ _) (toPair_ofPair _ _)).trans
      (Prod.ext (by simp) rfl)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of a multiple of a form. -/
theorem formField_smul {b : Form M} (hb : IsConnection b) (r : ℝ) (h : IsConnection (r • b)) :
    formField e (r • b) h = r • formField e b hb :=
  toPair_injective <| by
    rw [map_smul]
    refine (toPair_ofPair _ _).trans (Eq.symm ?_)
    exact (congrArg (r • ·) (toPair_ofPair _ _)).trans (Prod.ext (by simp) rfl)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Equal forms have equal fields. -/
theorem formField_congr {b c : Form M} (h : b = c) (hb : IsConnection b) (hc : IsConnection c) :
    formField e b hb = formField e c hc := by subst h; rfl

variable [CompactSpace M]

/-- The inner product with the gradient is the sum over the sequence. -/
theorem hasSum_l2Inner_gradient (π : P.Element) {A c : Form M} (hA : IsConnection A)
    (hc : IsConnection c) :
    HasSum (fun i => π.1 i * l2Inner e (P.grad i A) c) (l2Inner e (P.gradient π A) c) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨R, hR, hcR⟩ := hc.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := P.exists_norm_grad_le
  simp only [l2Inner, ← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun i _ => 3 * K * R * (P.weight i * |π.1 i|))
    (fun i => (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((P.isGradient i A hA).1 a).1.continuous.inner (hc a).1.continuous)).aestronglyMeasurable)
    (fun i => ae_of_all _ fun x => ?_) (ae_of_all _ fun _ => π.2.mul_left _)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ => K * P.weight i * R) fun a _ =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hK i A hA a x) (hcR a x) (norm_nonneg _)
          (mul_nonneg hK0 (P.weight_pos i).le)))) (abs_nonneg _)).trans_eq ?_
    simp
    ring
  · simp only [Finset.mul_sum]
    refine hasSum_sum fun a _ => ?_
    simpa [real_inner_smul_right, real_inner_comm (c a x), PerturbationFamily.gradient] using
      (P.summable_gradient π hA a x).hasSum.mapL (innerSL ℝ (c a x))

omit [CompactSpace M] in
/-- The coefficients of a perturbation act on bounded sequences, weighted. -/
theorem exists_weightedSum (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] :
    ∃ L : P.Element →L[ℝ] (ℕ →ᵇ H) →L[ℝ] H,
      ∀ π y, HasSum (fun i => (π.1 i * P.weight i) • y i) (L π y) := by
  have hnorm : ∀ (π : P.Element) (y : ℕ →ᵇ H) i,
      ‖(π.1 i * P.weight i) • y i‖ ≤ P.weight i * |π.1 i| * ‖y‖ := fun π y i => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (P.weight_pos i), mul_comm |π.1 i|]
    exact mul_le_mul_of_nonneg_left (y.norm_coe_le_norm i)
      (mul_nonneg (P.weight_pos i).le (abs_nonneg _))
  have hs : ∀ (π : P.Element) (y : ℕ →ᵇ H), Summable fun i => (π.1 i * P.weight i) • y i :=
    fun π y => .of_norm_bounded (π.2.mul_right _) (hnorm π y)
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun π y => ∑' i, (π.1 i * P.weight i) • y i)
    (fun π π' y => ?_) (fun c π y => ?_) (fun π y y' => ?_) fun c π y => ?_) 1 fun π y => ?_,
    fun π y => (hs π y).hasSum⟩
  · rw [← (hs π y).tsum_add (hs π' y)]
    exact tsum_congr fun i => by
      rw [← add_smul, ← add_mul]; rfl
  · rw [← Summable.tsum_const_smul c (hs π y)]
    exact tsum_congr fun i => by
      rw [smul_smul, ← mul_assoc]; rfl
  · rw [← (hs π y).tsum_add (hs π y')]
    exact tsum_congr fun i => by rw [BoundedContinuousFunction.coe_add, Pi.add_apply, smul_add]
  · rw [← Summable.tsum_const_smul c (hs π y)]
    exact tsum_congr fun i => by
      rw [BoundedContinuousFunction.coe_smul, smul_comm]
  · rw [one_mul]
    exact tsum_of_norm_bounded ((π.2.hasSum).mul_right _) (hnorm π y)

variable [T2Space M] {A₀ : Form M} (hA₀ : IsConnection A₀)

/-- A family of forms which is differentiable point by point with bounded derivative is
differentiable in every order, tested against a smooth field. -/
theorem hasDerivAt_inner_embed_formField (n : ℕ) {F F' : ℝ → Form M}
    (hF : ∀ s, IsConnection (F s)) (hF' : ∀ s, IsConnection (F' s)) {C : ℝ}
    (hC : ∀ s a x, ‖F' s a x‖ ≤ C)
    (hd : ∀ a x t, HasDerivAt (fun s => F s a x) (F' t a x) t) (ψ : PairFields e) (t : ℝ) :
    HasDerivAt
      (fun s => ⟪(solvableOperator_extendedHessianEnd hA₀).embed n (formField e (F s) (hF s)),
        (ψ : Completion (PairFields e))⟫)
      ⟪(solvableOperator_extendedHessianEnd hA₀).embed n (formField e (F' t) (hF' t)),
        (ψ : Completion (PairFields e))⟫ t := by
  simp only [SpectralFlow.SolvableOperator.embed_apply, Completion.inner_coe,
    SpectralFlow.SolvableOperator.inner_shiftEquiv_pow, inner_formField, l2Inner]
  set c := (toPair ((((solvableOperator_extendedHessianEnd (e := e) hA₀)).shiftEquiv ^ n) ψ)).2
  have hc : IsConnection c := isConnection_snd_toPair _
  obtain ⟨R, hR, hcR⟩ := hc.exists_norm_le
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hcont : ∀ {A : Form M}, IsConnection A → Continuous fun x => ∑ a, ⟪A a x, c a x⟫ :=
    fun hA => continuous_finsetSum _ fun a _ => (hA a).1.continuous.inner (hc a).1.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => ∑ a, ⟪F s a x, c a x⟫) (F' := fun s x => ∑ a, ⟪F' s a x, c a x⟫)
    (bound := fun _ => ∑ _a : Fin 3, C * R) (x₀ := t) (s := univ) univ_mem
    (.of_forall fun s => (hcont (hF s)).aestronglyMeasurable)
    ((hcont (hF t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont (hF' t)).aestronglyMeasurable (.of_forall fun x s _ => ?_) (integrable_const _)
    (.of_forall fun x s _ => ?_)).2
  · rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hC s a x) (hcR a x) (norm_nonneg _) ((norm_nonneg _).trans (hC s a x))))
  · exact HasDerivAt.fun_sum fun a _ => by
      simpa using (hd a x s).inner ℝ (hasDerivAt_const s (c a x))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A multilinear map into connections is a multilinear map into fields. -/
theorem exists_multilinear_formField {U : Type*} [AddCommGroup U] [Module ℝ U] {j : ℕ}
    (q : MultilinearMap ℝ (fun _ : Fin j => U) (Form M)) (hq : ∀ m, IsConnection (q m)) :
    ∃ Q : MultilinearMap ℝ (fun _ : Fin j => U) (PairFields e),
      ∀ m, Q m = formField e (q m) (hq m) :=
  ⟨{ toFun := fun m => formField e (q m) (hq m)
     map_update_add' := fun {_} m l x y => by
       rw [formField_congr (q.map_update_add m l x y) _ ((hq _).add (hq _)),
         formField_add (hq _) (hq _)]
     map_update_smul' := fun {_} m l r x => by
       rw [formField_congr (q.map_update_smul m l r x) _ ((hq _).smul r),
         formField_smul (hq _) r] }, fun _ => rfl⟩

include hA₀ in
/-- **The derivatives of the gradients in one order**, divided by the weights: symmetric, bounded
on the diagonal on bounded sets uniformly in the sequence, and each the weak derivative along
lines of the one before. -/
theorem exists_scaleDerivatives_grad {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q : ℕ → ∀ j, PairFields e →
        MultilinearMap ℝ (fun _ : Fin j => PairFields e) (Completion (PairFields e)),
      (∀ i u m, Q i 0 u m = (P.weight i)⁻¹ • (solvableOperator_extendedHessianEnd hA₀).embed n
        (formField e (P.grad i (A₀ + (toPair u).2))
          (P.isGradient i _ (isConnection_add_snd_toPair hA₀ u)).1)) ∧
      (∀ i (u v : PairFields e), Q i 1 u (fun _ => v) =
        (P.weight i)⁻¹ • (solvableOperator_extendedHessianEnd hA₀).embed n
          (formField e (derivAlong (P.grad i) 1 (A₀ + (toPair u).2) (toPair v).2)
            (isConnection_derivAlong_grad P i (isConnection_add_snd_toPair hA₀ u)
              (isConnection_snd_toPair v)))) ∧
      (∀ i j u (σ : Equiv.Perm (Fin j)) m, Q i j u (fun k => m (σ k)) = Q i j u m) ∧
      (∀ (j : ℕ) (R : ℝ), ∃ C, 0 ≤ C ∧ ∀ i (u b : PairFields e),
        ‖(solvableOperator_extendedHessianEnd hA₀).embed n u‖ ≤ R →
        ‖(solvableOperator_extendedHessianEnd hA₀).embed n b‖ ≤ 1 →
          ‖Q i j u fun _ => b‖ ≤ C) ∧
      ∀ i j (u h : PairFields e) (m : Fin j → PairFields e) (ψ : PairFields e) (t : ℝ),
        HasDerivAt (fun s : ℝ => ⟪Q i j (u + s • h) m, (ψ : Completion (PairFields e))⟫)
          ⟪Q i (j + 1) (u + t • h) (Fin.cons h m), (ψ : Completion (PairFields e))⟫ t := by
  choose D h0 hd hsymm hdiag hconn using exists_derivatives_grad P hA₀
  choose F hF using fun i j u => exists_multilinear_formField (e := e) (D i j u) (hconn i j u)
  set E := (solvableOperator_extendedHessianEnd (e := e) hA₀).embed n
  let Q : ℕ → ∀ j, PairFields e →
      MultilinearMap ℝ (fun _ : Fin j => PairFields e) (Completion (PairFields e)) :=
    fun i j u => (P.weight i)⁻¹ • E.compMultilinearMap (F i j u)
  have hQ : ∀ i j u m, Q i j u m = (P.weight i)⁻¹ • E (formField e (D i j u m) (hconn i j u m)) :=
    fun i j u m => congrArg (fun x => (P.weight i)⁻¹ • E x) (hF i j u m)
  refine ⟨Q, fun i u m => ?_, fun i u v => ?_, fun i j u σ m => ?_, fun j R => ?_,
    fun i j u h m ψ t => ?_⟩
  · rw [hQ, formField_congr (h0 i u m)]
  · rw [hQ, formField_congr (hdiag i 1 u v)]
  · rw [hQ, hQ, formField_congr (hsymm i j u σ m)]
  · obtain ⟨C, hC0, hC⟩ := exists_norm_embed_derivAlong_grad_le P hA₀ hn j R
    refine ⟨C, hC0, fun i u b hu hb => ?_⟩
    rw [hQ, norm_smul, norm_inv, Real.norm_of_nonneg (P.weight_pos i).le,
      inv_mul_le_iff₀ (P.weight_pos i), mul_comm, formField_congr (hdiag i j u b)]
    exact hC i u b hu hb
  · choose K hK0 hK using fun S : Finset (Fin (j + 1)) =>
      exists_norm_derivAlong_grad_le P i (j + 1)
        (isConnection_snd_toPair (∑ l ∈ S, (Fin.cons h m : Fin (j + 1) → PairFields e) l))
    have hsup : ∀ (s : ℝ) a x, ‖D i (j + 1) (u + s • h) (Fin.cons h m) a x‖ ≤
        ((j + 1).factorial : ℝ)⁻¹ * ∑ S, K S := fun s a x => by
      have h' := congrArg (fun A : Form M => ‖A a x‖) (factorial_smul_eq_sum_diagonal _
        (hsymm i (j + 1) (u + s • h)) (Fin.cons h m))
      simp only [Pi.smul_apply, norm_smul, Real.norm_natCast, Finset.sum_apply] at h'
      rw [le_inv_mul_iff₀ (by positivity), h']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hdiag]
      exact hK S _ (isConnection_add_snd_toPair hA₀ _) a x
    have hpt : ∀ a x (r : ℝ), HasDerivAt (fun s : ℝ => D i j (u + s • h) m a x)
        (D i (j + 1) (u + r • h) (Fin.cons h m) a x) r := fun a x r => by
      have h' := hd i j (u + r • h) h m a x
      rw [← sub_self r] at h'
      have h'' := h'.comp_sub_const r r
      simpa [add_assoc, ← add_smul] using h''
    simp only [hQ, real_inner_smul_left]
    exact (hasDerivAt_inner_embed_formField hA₀ n (fun s => hconn i j _ _)
      (fun s => hconn i (j + 1) _ _) hsup hpt ψ t).const_mul _

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Bounded sequences of curves with two weak derivatives, the second one bounded, are
differentiable in the supremum norm. -/
theorem hasDerivAt_boundedSeq_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hS : Dense S) {v v₁ v₂ : ℝ → ℕ →ᵇ H} {C : ℝ}
    (h₁ : ∀ i, ∀ z ∈ S, ∀ t, HasDerivAt (fun s => ⟪v s i, z⟫) ⟪v₁ t i, z⟫ t)
    (h₂ : ∀ i, ∀ z ∈ S, ∀ t, HasDerivAt (fun s => ⟪v₁ s i, z⟫) ⟪v₂ t i, z⟫ t)
    (hC : ∀ i t, |t| ≤ 1 → ‖v₂ t i‖ ≤ C) : HasDerivAt v (v₁ 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun i => ?_
  simpa using (norm_sub_sub_smul_le_of_weak hS (v := fun r => v r i) (v₁ := fun r => v₁ r i)
    (h₁ i) (h₂ i) (fun t ht => (hC i t ht).trans (le_max_left C 0)) hs.le)

include hA₀ in
/-- In every order, tested against a smooth field, the gradient is the sum over the sequence. -/
theorem hasSum_inner_embed_gradient (n : ℕ) (π : P.Element) (u φ : PairFields e) :
    HasSum (fun i => π.1 i * ⟪(solvableOperator_extendedHessianEnd hA₀).embed n
        (formField e (P.grad i (A₀ + (toPair u).2))
          (P.isGradient i _ (isConnection_add_snd_toPair hA₀ u)).1),
        (φ : Completion (PairFields e))⟫)
      ⟪(solvableOperator_extendedHessianEnd hA₀).embed n
        (formField e (P.gradient π (A₀ + (toPair u).2))
          (P.isConnection_gradient π (isConnection_add_snd_toPair hA₀ u))),
        (φ : Completion (PairFields e))⟫ := by
  simp only [SpectralFlow.SolvableOperator.embed_apply, Completion.inner_coe,
    SpectralFlow.SolvableOperator.inner_shiftEquiv_pow, inner_formField]
  exact hasSum_l2Inner_gradient P π (isConnection_add_snd_toPair hA₀ u)
    (isConnection_snd_toPair _)

include hA₀ in
/-- In every order, tested against a smooth field, the derivative of the gradient is the sum over
the sequence. -/
theorem hasSum_inner_embed_gradientDeriv (n : ℕ) (π : P.Element) {A : Form M} (hA : IsConnection A)
    (v φ : PairFields e) :
    HasSum (fun i => π.1 i * ⟪(solvableOperator_extendedHessianEnd hA₀).embed n
        (formField e (derivAlong (P.grad i) 1 A (toPair v).2)
          (isConnection_derivAlong_grad P i hA (isConnection_snd_toPair v))),
        (φ : Completion (PairFields e))⟫)
      ⟪(solvableOperator_extendedHessianEnd hA₀).embed n (gradientDerivEnd P π hA v),
        (φ : Completion (PairFields e))⟫ := by
  simp only [SpectralFlow.SolvableOperator.embed_apply, Completion.inner_coe,
    SpectralFlow.SolvableOperator.inner_shiftEquiv_pow, gradientDerivEnd_eq, inner_formField]
  have h : ∀ i, derivAlong (P.grad i) 1 A (toPair v).2 = fun a x =>
      _root_.deriv (fun r : ℝ => P.grad i (A + r • (toPair v).2) a x) 0 := fun i =>
    funext fun a => funext fun x => by simp [derivAlong, iteratedDeriv_one]
  simp only [h]
  exact hasSum_l2Inner_gradientDeriv P π hA
    (isConnection_snd_toPair v) (isConnection_snd_toPair
      (((solvableOperator_extendedHessianEnd (e := e) hA₀).shiftEquiv ^ n) φ))

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A weighted sum of rescaled vectors is known by its products with a dense set. -/
theorem eq_of_hasSum_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hS : Dense S) {c w : ℕ → ℝ} (hw : ∀ i, w i ≠ 0) {y x : ℕ → H} {s z : H}
    (hy : HasSum (fun i => (c i * w i) • y i) s) (hyx : ∀ i, y i = (w i)⁻¹ • x i)
    (h : ∀ v ∈ S, HasSum (fun i => c i * ⟪x i, v⟫) ⟪z, v⟫) : s = z := by
  have key : S ⊆ {v | ⟪s, v⟫ = ⟪z, v⟫} := fun v hv => by
    have h1 := hy.mapL (innerSL ℝ v)
    have h2 : (fun i => innerSL ℝ v ((c i * w i) • y i)) = fun i => c i * ⟪x i, v⟫ :=
      funext fun i => by
        rw [hyx, smul_smul, mul_assoc, mul_inv_cancel₀ (hw i), mul_one, innerSL_apply_apply,
          real_inner_smul_right, real_inner_comm]
    rw [h2, innerSL_apply_apply, real_inner_comm] at h1
    exact h1.unique (h v hv)
  exact ext_inner_right ℝ fun v => closure_minimal key
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
      (hS v)

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Sequences of derivatives.**  Symmetric multilinear maps on a space with a dense injective
image in a Hilbert space, bounded on the diagonal on bounded sets uniformly in the sequence and
each the weak derivative along lines of the one before, are the derivatives of a smooth map into
bounded sequences. -/
theorem exists_contDiff_boundedSeq {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (E : U →ₗ[ℝ] X)
    (hE : Function.Injective E) (hEd : DenseRange E) {S : Set X} (hS : Dense S)
    (Q : ℕ → ∀ j, U → MultilinearMap ℝ (fun _ : Fin j => U) X)
    (hQs : ∀ i j u (σ : Equiv.Perm (Fin j)) m, Q i j u (fun k => m (σ k)) = Q i j u m)
    (hQb : ∀ (j : ℕ) (R : ℝ), ∃ C, 0 ≤ C ∧ ∀ i (u b : U), ‖E u‖ ≤ R → ‖E b‖ ≤ 1 →
      ‖Q i j u fun _ => b‖ ≤ C)
    (hQd : ∀ i j (u h : U) (m : Fin j → U), ∀ z ∈ S, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ⟪Q i j (u + s • h) m, z⟫)
        ⟪Q i (j + 1) (u + t • h) (Fin.cons h m), z⟫ t) :
    ∃ g : X → (ℕ →ᵇ X), ContDiff ℝ ∞ g ∧
      (∀ i u, g (E u) i = Q i 0 u fun _ => 0) ∧
      (∀ i u v, fderiv ℝ g (E u) (E v) i = Q i 1 u fun _ => v) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
  let ε := LinearEquiv.ofInjective E hE
  let V : Submodule ℝ X := LinearMap.range E
  have hV : Dense (V : Set X) := hEd
  have hε : ∀ v : V, ‖E (ε.symm v)‖ = ‖v‖ := fun v =>
    congrArg Norm.norm (congrArg Subtype.val (ε.apply_symm_apply v))
  let q : ∀ (i j : ℕ), V → MultilinearMap ℝ (fun _ : Fin j => V) X :=
    fun i j a => (Q i j (ε.symm a)).compLinearMap fun _ => (ε.symm : V →ₗ[ℝ] U)
  have hqb : ∀ (j : ℕ) (R : ℝ), ∃ C, 0 ≤ C ∧ ∀ i (a : V), ‖a‖ ≤ R → ∀ m,
      ‖q i j a m‖ ≤ C * ∏ k, ‖m k‖ := by
    intro j R
    obtain ⟨C, hC0, hC⟩ := hQb j R
    obtain ⟨c, hc0, hc⟩ := exists_norm_le_of_diagonal j
    exact ⟨c * C, mul_nonneg hc0 hC0, fun i a ha => hc (q i j a) C
      (fun σ m => hQs i j _ σ fun k => ε.symm (m k))
      fun b hb => hC i _ _ ((hε a).trans_le ha) ((hε b).trans_le hb)⟩
  choose C hC0 hC using hqb
  let d : ∀ j, V → MultilinearMap ℝ (fun _ : Fin j => V) (ℕ →ᵇ X) := fun j a =>
    { toFun := fun m => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun i => q i j a m) (C j ‖a‖ * ∏ k, ‖m k‖) (fun i => hC j ‖a‖ i a le_rfl m)
      map_update_add' := fun m l x y =>
        BoundedContinuousFunction.ext fun i => (q i j a).map_update_add m l x y
      map_update_smul' := fun m l r x =>
        BoundedContinuousFunction.ext fun i => (q i j a).map_update_smul m l r x }
  have hd' : ∀ j (a b : V) (m : Fin j → V),
      HasDerivAt (fun s : ℝ => d j (a + s • b) m) (d (j + 1) a (Fin.cons b m)) 0 := by
    intro j a b m
    have hweak : ∀ i k (m' : Fin k → V), ∀ z ∈ S,
        ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪d k (a + s • b) m' i, z⟫)
          ⟪d (k + 1) (a + t • b) (Fin.cons b m') i, z⟫ t := by
      intro i k m' z hz t
      have h := hQd i k (ε.symm a) (ε.symm b) (fun l => ε.symm (m' l)) z hz t
      have hcons : (fun l => ε.symm ((Fin.cons b m' : Fin (k + 1) → V) l)) =
          Fin.cons (ε.symm b) fun l => ε.symm (m' l) := funext fun l => by
        cases l using Fin.cases <;> simp
      simp only [← map_smul, ← map_add] at h
      show HasDerivAt (fun s : ℝ => ⟪Q i k (ε.symm (a + s • b)) (fun l => ε.symm (m' l)), _⟫)
        ⟪Q i (k + 1) (ε.symm (a + t • b))
          (fun l => ε.symm ((Fin.cons b m' : Fin (k + 1) → V) l)), _⟫ t
      rw [hcons]
      exact h
    have h := hasDerivAt_boundedSeq_of_weak hS
      (v := fun t => d j (a + t • b) m) (v₁ := fun t => d (j + 1) (a + t • b) (Fin.cons b m))
      (v₂ := fun t => d (j + 2) (a + t • b) (Fin.cons b (Fin.cons b m)))
      (fun i => hweak i j m) (fun i => hweak i (j + 1) (Fin.cons b m))
      (C := C (j + 2) (‖a‖ + ‖b‖) *
        ∏ k, ‖(Fin.cons b (Fin.cons b m) : Fin (j + 2) → V) k‖) fun i t ht => by
        refine hC (j + 2) (‖a‖ + ‖b‖) i (a + t • b)
          ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg b) ht
    simpa using h
  obtain ⟨g, hg, hgf, hgd, hgb⟩ := exists_contDiff_extension hV (fun a => d 0 a Fin.elim0) d
    (fun a m => congrArg (d 0 a) (funext fun l => l.elim0)) hd' fun j R => ⟨C j R, fun a ha m =>
      (BoundedContinuousFunction.norm_le (mul_nonneg (hC0 j R)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 fun i => hC j R i a ha m⟩
  refine ⟨g, hg, fun i u => ?_, fun i u v => ?_, hgb⟩
  · rw [show E u = (ε u : X) from rfl, hgf (ε u)]
    exact (congrArg (Q i 0 _) (funext fun l => l.elim0)).trans
      (congrArg (fun w => Q i 0 w fun _ => 0) (ε.symm_apply_apply u))
  · rw [← iteratedFDeriv_one_apply (fun _ => E v), show iteratedFDeriv ℝ 1 g (E u) (fun _ => E v) =
      d 1 (ε u) fun _ => ε v from hgd 1 (ε u) fun _ => ε v]
    exact congrArg₂ (fun w w' => Q i 1 w fun _ => w') (ε.symm_apply_apply u)
      (ε.symm_apply_apply v)

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A bilinear map composed with a smooth map in the second variable. -/
theorem contDiff_bilinear_comp_snd {A X Y Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : A →L[ℝ] Y →L[ℝ] Z) {g : X → Y}
    (hg : ContDiff ℝ ∞ g) (hgb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k g x‖ ≤ C) :
    ContDiff ℝ ∞ (fun p : A × X => L p.1 (g p.2)) ∧
      (∀ a a' x x', fderiv ℝ (fun p : A × X => L p.1 (g p.2)) (a, x) (a', x') =
        L a' (g x) + L a (fderiv ℝ g x x')) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p : A × X, ‖p‖ ≤ R →
        ‖iteratedFDeriv ℝ k (fun p : A × X => L p.1 (g p.2)) p‖ ≤ C := by
  have hfst : ContDiff ℝ ∞ fun p : A × X => p.1 := contDiff_fst
  have hsnd : ContDiff ℝ ∞ fun p : A × X => g p.2 := hg.comp contDiff_snd
  refine ⟨L.isBoundedBilinearMap.contDiff.comp (hfst.prodMk hsnd), fun a a' x x' => ?_,
    fun k R => ?_⟩
  · have h2 : HasFDerivAt (fun p : A × X => L p.1 (g p.2)) _ (a, x) :=
      L.hasFDerivAt_of_bilinear hasFDerivAt_fst
        (((hg.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)).comp (a, x)
          hasFDerivAt_snd)
    rw [h2.fderiv]
    simp [add_comm]
  · choose B hB using fun l => hgb l R
    refine ⟨‖L‖ * ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * (|R| + 1) * |B (k - l)|,
      fun p hp => ?_⟩
    refine (L.norm_iteratedFDeriv_le_of_bilinear hfst hsnd p
      (n := k) (by exact_mod_cast le_top)).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (norm_nonneg L)
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ?_ (norm_nonneg _)
      (by positivity)
    · show ‖iteratedFDeriv ℝ l (ContinuousLinearMap.fst ℝ A X) p‖ ≤ |R| + 1
      rcases l with _ | _ | l
      · rw [norm_iteratedFDeriv_zero]
        exact ((norm_fst_le p).trans (hp.trans (le_abs_self R))).trans
          (le_add_of_nonneg_right zero_le_one)
      · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        exact (ContinuousLinearMap.norm_fst_le _ _ _).trans
          (le_add_of_nonneg_left (abs_nonneg R))
      · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (ContinuousLinearMap.fst ℝ A X) =
            fun _ => ContinuousLinearMap.fst ℝ A X from funext fun _ => ContinuousLinearMap.fderiv _,
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
        positivity
    · show ‖iteratedFDeriv ℝ (k - l) (g ∘ ContinuousLinearMap.snd ℝ A X) p‖ ≤ _
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hg p (i := k - l)
        (WithTop.coe_le_coe.2 le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
        (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
      exact (hB _ _ ((norm_snd_le p).trans hp)).trans (le_abs_self _)

/-- **The gradient is a smooth map** of the perturbation and the field between the orders of the
scale at a connection, with bounded derivatives on bounded sets; its derivative in the field is
the derivative of the gradient. -/
theorem exists_contDiff_gradientMap {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : P.Element × Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ G ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C) ∧
      (∀ (π : P.Element) (u : PairFields e),
        G (π, (solvableOperator_extendedHessianEnd hA₀).embed n u) =
          (solvableOperator_extendedHessianEnd hA₀).embed n
            (formField e (P.gradient π (A₀ + (toPair u).2))
              (P.isConnection_gradient π (isConnection_add_snd_toPair hA₀ u)))) ∧
      ∀ (π ρ : P.Element) (u v : PairFields e),
        fderiv ℝ G (π, (solvableOperator_extendedHessianEnd hA₀).embed n u)
            (ρ, (solvableOperator_extendedHessianEnd hA₀).embed n v) =
          (solvableOperator_extendedHessianEnd hA₀).embed n
            (formField e (P.gradient ρ (A₀ + (toPair u).2))
              (P.isConnection_gradient ρ (isConnection_add_snd_toPair hA₀ u)) +
            gradientDerivEnd P π (isConnection_add_snd_toPair hA₀ u) v) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  obtain ⟨Q, hQ0, hQ1, hQs, hQb, hQd⟩ := exists_scaleDerivatives_grad P hA₀ hn
  have hdense : Dense (Set.range ((↑) : PairFields e → Completion (PairFields e))) :=
    Completion.denseRange_coe
  obtain ⟨g, hg, hg0, hg1, hgb⟩ := exists_contDiff_boundedSeq (hT.embed n) (hT.embed_injective n)
    (hT.denseRange_embed n) hdense Q hQs hQb fun i j u h m z hz t => by
      obtain ⟨ψ, rfl⟩ := hz
      exact hQd i j u h m ψ t
  obtain ⟨L, hL⟩ := exists_weightedSum P (Completion (PairFields e))
  have hw := fun i => (P.weight_pos i).ne'
  have hval : ∀ (π : P.Element) (u : PairFields e), L π (g (hT.embed n u)) = hT.embed n
      (formField e (P.gradient π (A₀ + (toPair u).2))
        (P.isConnection_gradient π (isConnection_add_snd_toPair hA₀ u))) := by
    intro π u
    refine eq_of_hasSum_inner hdense hw (hL π _) (fun i => (hg0 i u).trans (hQ0 i u _)) ?_
    rintro _ ⟨φ, rfl⟩
    exact hasSum_inner_embed_gradient P hA₀ n π u φ
  have hder : ∀ (π : P.Element) (u v : PairFields e),
      L π (fderiv ℝ g (hT.embed n u) (hT.embed n v)) =
        hT.embed n (gradientDerivEnd P π (isConnection_add_snd_toPair hA₀ u) v) := by
    intro π u v
    refine eq_of_hasSum_inner hdense hw (hL π _) (fun i => (hg1 i u v).trans (hQ1 i u v)) ?_
    rintro _ ⟨φ, rfl⟩
    exact hasSum_inner_embed_gradientDeriv P hA₀ n π _ v φ
  obtain ⟨hG, hGd, hGb⟩ := contDiff_bilinear_comp_snd L hg hgb
  refine ⟨fun p => L p.1 (g p.2), hG, hGb, fun π u => hval π u, fun π ρ u v => ?_⟩
  rw [hGd, map_add, hval ρ u, hder π u v]

end FarTopology.InstantonClosed
