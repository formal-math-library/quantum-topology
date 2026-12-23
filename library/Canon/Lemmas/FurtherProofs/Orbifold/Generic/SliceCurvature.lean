/-
The curvature of connections on a slice, tested with a smooth form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Curl
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# The curvature tested with smooth forms

Over a closed orbifold of dimension three the curvature of a connection is a one-form.  Its inner
product with a smooth one-form is locally Lipschitz in the connection for the norm of `L²`: by
integration by parts no derivative of the connection is needed.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_abs_integral_starCurvature_sub_le`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The curvature of a sum differs from the curvature and the curl by products. -/
private theorem norm_starCurvature_add_sub_le (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a)
    (x : X) : ‖F.starCurvature (A + a) x - F.starCurvature A x - F.curl a x‖ ≤
      8 * ((‖A x‖ + ‖a x‖) * ‖a x‖) := by
  have h1 (i : Fin 3) : ‖(F.starCurvature (A + a) x - F.starCurvature A x - F.curl a x) i‖ ≤
      4 * ((‖A x‖ + ‖a x‖) * ‖a x‖) := by
    have h2 : (F.starCurvature (A + a) x - F.starCurvature A x - F.curl a x) i =
        ⁅A x (i + 1), a x (i + 2)⁆ - ⁅A x (i + 2), a x (i + 1)⁆ + ⁅a x (i + 1), a x (i + 2)⁆ := by
      have h3 := curvature_add (hA.isDiffAt x) (ha.isDiffAt x) (i + 1) (i + 2)
      show F.curvature (fun y => A y + a y) (i + 1) (i + 2) x - F.curvature A (i + 1) (i + 2) x -
        F.extDeriv a (i + 1) (i + 2) x = _
      rw [h3, covExtDeriv]
      abel
    have h4 (p q : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (j k : Fin 3) :
        ‖⁅p x j, q x k⁆‖ ≤ 2 * (‖p x‖ * ‖q x‖) :=
      (PropertyP.Local.norm_lie_le _ _).trans (by gcongr <;> exact PiLp.norm_apply_le _ _)
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    nlinarith [h4 A a (i + 1) (i + 2), h4 A a (i + 2) (i + 1), h4 a a (i + 1) (i + 2),
      mul_nonneg (norm_nonneg (a x)) (norm_nonneg (a x))]
  refine (InstantonKnot.MetricBundle.norm_le_of_forall (by positivity) h1).trans ?_
  have h5 : √((3 : ℕ) : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  nlinarith [mul_nonneg (add_nonneg (norm_nonneg (A x)) (norm_nonneg (a x))) (norm_nonneg (a x))]

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The integral of the product of the lengths of two sections. -/
private theorem integral_norm_mul_norm_le (u v : SmoothSection F.forms) :
    ∫ x, ‖u x‖ * ‖v x‖ ∂T.volume ≤ ‖u‖ * ‖v‖ := by
  have h1 (u : SmoothSection F.forms) : MemLp u (ENNReal.ofReal 2) T.volume := by
    refine ⟨u.isSmooth.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [ENNReal.ofReal_ofNat, u.eLpNorm_eq]
    exact enorm_lt_top
  have h2 (u : SmoothSection F.forms) : (∫ x, ‖u x‖ ^ (2 : ℝ) ∂T.volume) ^ (1 / 2 : ℝ) = ‖u‖ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg u), ← real_inner_self_eq_norm_sq,
      SmoothSection.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.rpow_two]
  exact (integral_mul_norm_le_Lp_mul_Lq .two_two (h1 u) (h1 v)).trans_eq
    (congrArg₂ (· * ·) (h2 u) (h2 v))

/-- **The curvature tested with a smooth form** is locally Lipschitz in `L²`. -/
theorem exists_abs_integral_starCurvature_sub_le [T2Space X] (F : QuaternionBundle T)
    (w : SmoothSection F.forms) : ∃ C : ℝ≥0, ∀ A B : SmoothSection F.forms,
      F.IsConnection A → F.IsConnection B →
        |∫ x, ⟪F.starCurvature B x - F.starCurvature A x, w x⟫ ∂T.volume| ≤
          C * ((1 + ‖A‖ + ‖B‖) * ‖B - A‖) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    w.isSmooth.continuous_norm.continuousOn
  have hK' (x : X) : ‖w x‖ ≤ K := by simpa using hK x (mem_univ x)
  refine ⟨‖F.curlOperator w‖₊ + 16 * K.toNNReal, fun A B hA hB => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, B = A + a := ⟨B - A, by abel⟩
  rw [add_sub_cancel_left]
  -- the curl and the products
  let s : SmoothSection F.forms := .mk F.forms (F.starCurvature (A + a) - F.starCurvature A)
    ((isConnection_starCurvature hB).1.sub (isConnection_starCurvature hA).1)
  let r : SmoothSection F.forms := s - F.curlOperator a
  have h1 : ∫ x, ⟪F.starCurvature (A + a) x - F.starCurvature A x, w x⟫ ∂T.volume =
      ⟪a, F.curlOperator w⟫ + ⟪r, w⟫ := by
    rw [← F.isSymmetric_curlOperator a w, ← inner_add_left, add_sub_cancel,
      SmoothSection.inner_def]
    rfl
  have h2 (x : X) : ‖⟪r x, w x⟫‖ ≤ 8 * K.toNNReal * (‖A x‖ * ‖a x‖ + ‖a x‖ * ‖a x‖) := by
    have h3 := norm_starCurvature_add_sub_le A.isSmooth a.isSmooth x
    have h4 : r x = F.starCurvature (A + a) x - F.starCurvature A x - F.curl a x :=
      congrArg (_ - ·) (F.curlOperator_apply a x)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h4]
    refine (mul_le_mul h3 ((hK' x).trans (Real.le_coe_toNNReal K)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have h3 (u : SmoothSection F.forms) : Integrable (fun x => ‖u x‖ * ‖a x‖) T.volume :=
    (u.isSmooth.continuous_norm.mul a.isSmooth.continuous_norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h4 : |⟪r, w⟫| ≤ 8 * K.toNNReal * (‖A‖ * ‖a‖ + ‖a‖ * ‖a‖) := by
    rw [SmoothSection.inner_def]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun x => norm_nonneg _) (((h3 A).add (h3 a)).const_mul _)
        (.of_forall h2)).trans ?_)
    rw [integral_const_mul]
    gcongr
    exact (integral_add (h3 A) (h3 a)).trans_le
      (add_le_add (integral_norm_mul_norm_le A a) (integral_norm_mul_norm_le a a))
  have h5 : ‖a‖ ≤ ‖A‖ + ‖A + a‖ := by
    simpa [add_comm] using norm_sub_le (A + a) A
  have h6 := abs_real_inner_le_norm a (F.curlOperator w)
  rw [SmoothSection.coe_add, h1]
  refine (abs_add_le _ _).trans ((add_le_add h6 h4).trans ?_)
  have h7 := mul_nonneg (norm_nonneg (F.curlOperator w))
    (mul_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg (A + a))) (norm_nonneg a))
  have h8 := mul_nonneg K.toNNReal.coe_nonneg (norm_nonneg a)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h5 h8, mul_nonneg h8 (norm_nonneg A),
    mul_nonneg h8 (norm_nonneg (A + a))]

end FurtherProofs.Orbifold.QuaternionBundle
