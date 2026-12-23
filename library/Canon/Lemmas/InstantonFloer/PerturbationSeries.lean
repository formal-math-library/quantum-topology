/-
The series of a perturbation: its function and its gradient.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.ConstantCylinder
import Canon.Lemmas.InstantonFloer.SeriesInFrame
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The series of a perturbation

For an element `π` of a family of perturbations the series `∑ π i F i` converges at every
connection, uniformly bounded by a multiple of the norm of `π`, the series of the gradients
converges to a smooth imaginary 1-form, and this form is the `L²` gradient of the sum.

* `InstantonFloer.Closed.PerturbationFamily.exists_abs_eval_le`.
* `InstantonFloer.Closed.PerturbationFamily.exists_norm_gradient_le`.
* `InstantonFloer.Closed.PerturbationFamily.isConnection_gradient`.
* `InstantonFloer.Closed.PerturbationFamily.isGradient_gradient`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivatives along words of fields of the frame of a smooth function are smooth. -/
theorem OrientedFrame.contMDiff_iteratedDeriv (e : OrientedFrame o) (w : List (Fin 3))
    {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (e.iteratedDeriv w f) := by
  induction w with
  | nil => exact hf
  | cons a v ih => exact e.contMDiff_deriv a ih

/-- The derivatives along words of fields of the frame commute with constant factors. -/
theorem OrientedFrame.iteratedDeriv_const_smul (e : OrientedFrame o) (w : List (Fin 3)) (c : ℝ)
    {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    e.iteratedDeriv w (c • f) = c • e.iteratedDeriv w f := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    change e.deriv a (e.iteratedDeriv v (c • f)) = c • e.deriv a (e.iteratedDeriv v f)
    rw [ih]
    funext x
    exact e.deriv_const_smul a c ((e.contMDiff_iteratedDeriv v hf x).mdifferentiableAt (by simp))

/-- On a compact manifold a connection has finite `C^m` size for every `m`. -/
theorem IsConnection.exists_hasCBound [CompactSpace M] {A : Form M} (hA : IsConnection A)
    (e : OrientedFrame o) (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ HasCBound e m R A := by
  choose C hC using fun q : (Σ j : Fin (m + 1), Fin j → Fin 3) × Fin 3 =>
    isCompact_univ.exists_bound_of_continuousOn
      (e.contMDiff_iteratedDeriv (List.ofFn q.1.2) (hA q.2).1).continuous.continuousOn
  refine ⟨∑ q, |C q|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun w hw a x => ?_⟩
  have h := hC (⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩, a) x (mem_univ x)
  simp only [List.ofFn_get] at h
  exact h.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))

variable [MeasurableSpace M] [BorelSpace M] {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

namespace PerturbationFamily

omit π in
/-- The zero form is a connection of size zero in every order. -/
theorem hasCBound_zero (m : ℕ) : HasCBound e m 1 (0 : Form M) := fun w _ a x => by
  rw [show ((0 : Form M) a) = (0 : M → ℍ[ℝ]) from rfl, e.iteratedDeriv_zero_fun]
  simp

omit π in
/-- The weights dominate the cylinder functions themselves. -/
theorem exists_abs_data_eval_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ i A, IsConnection A →
    |(P.data i).eval e A| ≤ K * P.weight i := by
  obtain ⟨K, hK⟩ := P.bound_eval 0
  refine ⟨|K|, abs_nonneg _, fun i A hA => ?_⟩
  have h := hK i A 0 hA (fun _ => ⟨contMDiff_const, fun _ => by simp⟩) (hasCBound_zero 0)
  simp only [iteratedDeriv_zero, smul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le)

omit π in
/-- The weights dominate the gradients in the supremum norm. -/
theorem exists_norm_grad_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ i A, IsConnection A → ∀ a x,
    ‖P.grad i A a x‖ ≤ K * P.weight i := by
  obtain ⟨K, hK⟩ := P.bound_grad 0
  refine ⟨|K|, abs_nonneg _, fun i A hA a x => ?_⟩
  have h := hK i A 0 hA (fun _ => ⟨contMDiff_const, fun _ => by simp⟩) (hasCBound_zero 0)
    [] le_rfl a x
  simp only [OrientedFrame.iteratedDeriv, List.foldr_nil, iteratedDeriv_zero, smul_zero,
    add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le)

/-- The series `∑ π i F i` converges absolutely at every connection. -/
theorem summable_eval {A : Form M} (hA : IsConnection A) :
    Summable fun i => π.1 i * (P.data i).eval e A := by
  obtain ⟨K, hK0, hK⟩ := P.exists_abs_data_eval_le
  refine .of_norm_bounded (π.2.mul_left K) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hK i A hA) (abs_nonneg _)).trans_eq (by ring)

omit π in
/-- The functions of the elements are bounded on all connections by a multiple of the norm. -/
theorem exists_abs_eval_le : ∃ K : ℝ, ∀ (π : P.Element) A, IsConnection A →
    |P.eval π A| ≤ K * P.norm π := by
  obtain ⟨K, hK0, hK⟩ := P.exists_abs_data_eval_le
  refine ⟨K, fun π A hA => ?_⟩
  rw [eval, ← Real.norm_eq_abs, PerturbationFamily.norm, ← tsum_mul_left]
  refine tsum_of_norm_bounded (π.2.mul_left K).hasSum fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hK i A hA) (abs_nonneg _)).trans_eq (by ring)

/-- The series of the gradients converges absolutely at every connection and point. -/
theorem summable_gradient {A : Form M} (hA : IsConnection A) (a : Fin 3) (x : M) :
    Summable fun i => π.1 i • P.grad i A a x := by
  obtain ⟨K, hK0, hK⟩ := P.exists_norm_grad_le
  refine .of_norm_bounded (π.2.mul_left K) fun i => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hK i A hA a x) (abs_nonneg _)).trans_eq (by ring)

omit π in
/-- The gradients of the elements are bounded on all connections by a multiple of the norm. -/
theorem exists_norm_gradient_le : ∃ K : ℝ, ∀ (π : P.Element) A, IsConnection A → ∀ a x,
    ‖P.gradient π A a x‖ ≤ K * P.norm π := by
  obtain ⟨K, hK0, hK⟩ := P.exists_norm_grad_le
  refine ⟨K, fun π A hA a x => ?_⟩
  rw [gradient, PerturbationFamily.norm, ← tsum_mul_left]
  refine tsum_of_norm_bounded (π.2.mul_left K).hasSum fun i => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hK i A hA a x) (abs_nonneg _)).trans_eq (by ring)

/-- **The gradient of a perturbation at a connection is a smooth imaginary 1-form.** -/
theorem isConnection_gradient {A : Form M} (hA : IsConnection A) :
    IsConnection (P.gradient π A) := by
  have := P.compactSpace
  intro a
  refine ⟨?_, fun x => ?_⟩
  · refine e.contMDiff_tsum (f := fun i x => π.1 i • P.grad i A a x)
      (fun i => (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := π.1 i)).smul ((P.isGradient i A hA).1 a).1)
      fun m => ?_
    obtain ⟨K, hK⟩ := P.bound_grad_smooth 0 m
    obtain ⟨R, hR0, hR⟩ := hA.exists_hasCBound e m
    refine ⟨fun i => |K| * (1 + R) ^ m * (P.weight i * |π.1 i|), π.2.mul_left _,
      fun i w hw x => ?_⟩
    rw [show (fun x => π.1 i • P.grad i A a x) = π.1 i • P.grad i A a from rfl,
      e.iteratedDeriv_const_smul w _ ((P.isGradient i A hA).1 a).1, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs]
    have h := hK i A 0 R hA (fun _ => ⟨contMDiff_const, fun _ => by simp⟩) hR0 hR
      (hasCBound_zero m) w hw a x
    rw [show derivAlong (P.grad i) 0 A 0 = P.grad i A by funext a x; simp [derivAlong]] at h
    calc |π.1 i| * ‖e.iteratedDeriv w (P.grad i A a) x‖
        ≤ |π.1 i| * (K * P.weight i * (1 + R) ^ m) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ |π.1 i| * (|K| * P.weight i * (1 + R) ^ m) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le) ?_) (abs_nonneg _)
          positivity
      _ = |K| * (1 + R) ^ m * (P.weight i * |π.1 i|) := by ring
  · let re : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change re (∑' i, π.1 i • P.grad i A a x) = 0
    rw [re.map_tsum (P.summable_gradient π hA a x)]
    refine (tsum_congr fun i => ?_).trans tsum_zero
    rw [map_smul, show re (P.grad i A a x) = 0 from ((P.isGradient i A hA).1 a).2 x, smul_zero]

omit π in
/-- The derivative of one cylinder function along a line is the inner product with the gradient
there. -/
theorem hasDerivAt_data_eval (i : ℕ) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (s : ℝ) : HasDerivAt (fun r : ℝ => (P.data i).eval e (A + r • b))
      (l2Inner e (P.grad i (A + s • b)) b) s := by
  have := P.compactSpace
  have h := (P.isGradient i _ (hA.add (hb.smul s))).2 b hb fun _ => .of_compactSpace _
  rw [← sub_self s] at h
  have h' := h.comp_sub_const s s
  simp only [add_assoc, ← add_smul, add_sub_cancel, sub_self] at h'
  simpa using h'

/-- **The gradient of a perturbation is the `L²` gradient of the function it stands for.** -/
theorem isGradient_gradient {A : Form M} (hA : IsConnection A) :
    IsGradient e (P.eval π) A (P.gradient π A) := by
  have := P.compactSpace
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨P.isConnection_gradient π hA, fun b hb _ => ?_⟩
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := P.exists_norm_grad_le
  have hterm : ∀ i B, IsConnection B → ∀ x,
      ‖π.1 i * ∑ a, ⟪P.grad i B a x, b a x⟫‖ ≤ 3 * K * R * (P.weight i * |π.1 i|) := by
    intro i B hB x
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ => K * P.weight i * R) fun a _ =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hK i B hB a x) (hbR a x) (norm_nonneg _)
          (mul_nonneg hK0 (P.weight_pos i).le)))) (abs_nonneg _)).trans_eq ?_
    simp
    ring
  set V := (Manifold.frameVolume e.toFun).real univ with hV
  have hderiv : HasDerivAt (fun s : ℝ => ∑' i, π.1 i * (P.data i).eval e (A + s • b))
      (∑' i, π.1 i * l2Inner e (P.grad i (A + (0 : ℝ) • b)) b) 0 := by
    refine hasDerivAt_tsum (u := fun i => 3 * K * R * (P.weight i * |π.1 i|) * V)
      ((π.2.mul_left _).mul_right _)
      (g' := fun i s => π.1 i * l2Inner e (P.grad i (A + s • b)) b)
      (fun i s => (P.hasDerivAt_data_eval i hA hb s).const_mul _) (fun i s => ?_) (y₀ := (0 : ℝ))
      (P.summable_eval π (hA.add (hb.smul 0))) 0
    rw [l2Inner, ← integral_const_mul]
    exact norm_integral_le_of_norm_le_const
      (ae_of_all _ (hterm i _ (hA.add (hb.smul s))))
  simp only [zero_smul, add_zero] at hderiv
  refine hderiv.congr_deriv ?_
  simp only [l2Inner, ← integral_const_mul]
  refine (hasSum_integral_of_dominated_convergence
    (fun i _ => 3 * K * R * (P.weight i * |π.1 i|))
    (fun i => (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((P.isGradient i A hA).1 a).1.continuous.inner (hb a).1.continuous)).aestronglyMeasurable)
    (fun i => ae_of_all _ (hterm i A hA)) (ae_of_all _ fun _ => π.2.mul_left _)
    (integrable_const _) (ae_of_all _ fun x => ?_)).tsum_eq
  simp only [Finset.mul_sum]
  refine hasSum_sum fun a _ => ?_
  simpa [real_inner_smul_right, real_inner_comm (b a x), gradient] using
    (P.summable_gradient π hA a x).hasSum.mapL (innerSL ℝ (b a x))

end PerturbationFamily

end InstantonFloer.Closed
