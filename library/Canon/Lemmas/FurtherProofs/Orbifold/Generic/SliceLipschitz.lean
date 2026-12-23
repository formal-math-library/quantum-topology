/-
Slice terms as Lipschitz functions of the connection for the norm of `L²`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Kernels

/-!
# Slice terms in `L²` of a slice

Over a closed orbifold of dimension three the gradient of a slice term is Lipschitz in the
connection for the norm of `L²`.  So is the extended Hessian at a fixed smooth pair, also in a real
factor of the slice term.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.norm_gradientPair_sub_le_mul`: the gradient.
* `FurtherProofs.Orbifold.SliceTerm.exists_norm_smul_hessian_sub_le`: the Hessian.
-/

open scoped Manifold Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (hessianBracket)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Bilinear maps are bounded. -/
private theorem exists_norm_apply_apply_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →ₗ[ℝ] Y →ₗ[ℝ] Z) :
    ∃ K : ℝ≥0, ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖ :=
  ⟨‖B.toContinuousBilinearMap‖₊, B.toContinuousBilinearMap.le_opNorm₂⟩

/-- Differences of sums with a factor. -/
private theorem norm_add_smul_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b c d : X} {p q r K C D M : ℝ} (hab : ‖b - a‖ ≤ C * r) (hcd : ‖d - c‖ ≤ D * r)
    (hc : ‖c‖ ≤ M) (hq : |q| ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r) :
    ‖b + q • d - (a + p • c)‖ ≤ (C + K * D + M) * (|q - p| + r) := by
  have hK := (abs_nonneg q).trans hq
  have hM := (norm_nonneg c).trans hc
  have h1 : b + q • d - (a + p • c) = b - a + (q • (d - c) + (q - p) • c) := by
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖q • (d - c)‖ ≤ K * (D * r) := by
    rw [norm_smul]
    exact mul_le_mul hq hcd (norm_nonneg _) hK
  have h3 : ‖(q - p) • c‖ ≤ |q - p| * M := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add hab ((norm_add_le _ _).trans
    (add_le_add h2 h3))).trans ?_)
  nlinarith [mul_nonneg hC (abs_nonneg (q - p)), mul_nonneg (mul_nonneg hK hD) (abs_nonneg (q - p)),
    mul_nonneg hM hr]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N] in
/-- A smooth pair is bounded. -/
private theorem exists_norm_le (u : SmoothSection F.imaginaryPairs) :
    ∃ K : ℝ≥0, ∀ x, ‖u x‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    u.isSmooth.continuous_norm.continuousOn
  exact ⟨K.toNNReal, fun x => ((by simpa using hK x (mem_univ x) : ‖u x‖ ≤ K)).trans
    (Real.le_coe_toNNReal K)⟩

/-- A smooth pair which at every point is smaller than a smooth form. -/
private theorem norm_le_of_forall_norm_le {u : SmoothSection F.imaginaryPairs}
    {v : SmoothSection F.forms} {c : ℝ≥0} (h : ∀ x, ‖u x‖ ≤ c * ‖v x‖) : ‖u‖ ≤ c * ‖v‖ := by
  have h1 := u.eLpNorm_eq.symm.trans_le (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (μ := T.volume)
    (c := c) (g := v) (ae_of_all _ fun x => (enorm_le_coe.2
      (h x : ‖u x‖ ≤ (c * ‖v x‖₊ : ℝ≥0))).trans_eq (ENNReal.coe_mul _ _)) 2)
  rw [v.eLpNorm_eq] at h1
  exact enorm_le_coe.1 (h1.trans_eq (ENNReal.coe_mul _ _).symm)

/-- The Hessian of the Chern-Simons function at a fixed pair. -/
private theorem exists_norm_zero_hessian_sub_le (u : SmoothSection F.imaginaryPairs) : ∃ C : ℝ≥0,
    ∀ {A B : SmoothSection F.forms},
      ‖F.hessian B.isSmooth u - F.hessian A.isSmooth u‖ ≤ C * ‖B - A‖ := by
  obtain ⟨K, hK⟩ := exists_norm_le u
  obtain ⟨L, hL⟩ := exists_norm_apply_apply_le hessianBracket
  refine ⟨L * K, fun {A B} => norm_le_of_forall_norm_le fun x => ?_⟩
  have h1 : ((F.hessian B.isSmooth u - F.hessian A.isSmooth u) x).1 =
      hessianBracket ((B - A) x) (u x).1 := by
    have h2 : ((F.hessian B.isSmooth u - F.hessian A.isSmooth u) x).1 =
        (F.hessian B.isSmooth u x).1 - (F.hessian A.isSmooth u x).1 := rfl
    rw [h2, QuaternionBundle.coe_hessian, QuaternionBundle.coe_hessian, add_sub_add_left_eq_sub,
      SmoothSection.coe_sub, Pi.sub_apply, map_sub, LinearMap.sub_apply]
  refine (congrArg norm h1).trans_le ((hL _ _).trans ?_)
  push_cast
  rw [mul_right_comm]
  gcongr
  exact hK x

namespace SliceTerm

variable (S : SliceTerm F) {A B : SmoothSection F.forms}

/-- A smooth pair which at every point is at most an average of a smooth form. -/
private theorem norm_le_of_enorm_le {u : SmoothSection F.imaginaryPairs} {v : SmoothSection F.forms}
    {c : ℝ≥0} (h : ∀ x, ‖u x‖ₑ ≤ c * S.majorant.toFun (fun y => ‖v y‖ₑ) x) :
    ‖u‖ ≤ c * (S.majorant.bound * ‖v‖) := by
  have h1 := u.eLpNorm_eq.symm.trans_le (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (μ := T.volume)
    (c := c) (g := S.majorant.toFun fun y => ‖v y‖ₑ)
      (ae_of_all _ fun x => (h x).trans_eq (by simp)) 2)
  have h2 := S.majorant.eLpNorm_le v.isSmooth.stronglyMeasurable.enorm one_le_two
  rw [eLpNorm_enorm, v.eLpNorm_eq] at h2
  have h3 : ‖u‖ₑ ≤ (c * (S.majorant.bound * ‖v‖₊) : ℝ≥0) := by
    push_cast
    exact h1.trans (mul_le_mul_right h2 _)
  exact enorm_le_coe.1 h3

/-- **The gradient of a slice term is Lipschitz** in `L²`. -/
theorem norm_gradientPair_sub_le_mul (hA : F.IsConnection A) (hB : F.IsConnection B) :
    ‖S.gradientPair hB - S.gradientPair hA‖ ≤ S.majorant.bound * ‖B - A‖ := by
  refine (S.norm_le_of_enorm_le (c := 1) (v := B - A) fun x => ?_).trans_eq (one_mul _)
  have h1 := S.enorm_toFun_add_sub_le hA (hB.sub hA) x
  rw [add_sub_cancel] at h1
  have h2 : ((S.gradientPair hB - S.gradientPair hA) x).1 =
      WithLp.toLp 2 (0, S.toFun B x - S.toFun A x) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_zero 0) rfl)
  rw [ENNReal.coe_one, one_mul]
  exact (congrArg enorm h2).trans_le ((enorm_le_iff_norm_le.2
    (WithLp.norm_toLp_snd 2 _ _ _).le).trans h1)

/-- The derivative of the gradient at a fixed pair. -/
private theorem exists_norm_hessianTerm_sub_le (u : SmoothSection F.imaginaryPairs) : ∃ C : ℝ≥0,
    ∀ {A B : SmoothSection F.forms} (hA : F.IsConnection A) (hB : F.IsConnection B),
      ‖S.hessianTerm hB u - S.hessianTerm hA u‖ ≤ C * ‖B - A‖ := by
  obtain ⟨K, hK⟩ := exists_norm_le u
  refine ⟨K * S.bound * S.majorant.bound, fun {A B} hA hB => ?_⟩
  refine (S.norm_le_of_enorm_le (c := K * S.bound) (v := B - A) fun x => ?_).trans_eq
    (by push_cast; ring)
  have h1 := S.enorm_deriv_sub_le x hA (isConnection_snd u) (hB.sub hA)
  rw [add_sub_cancel, mul_comm] at h1
  have h2 : ((S.hessianTerm hB u - S.hessianTerm hA u) x).1 = WithLp.toLp 2
      (0, S.deriv B (fun y => (u y).1.snd) x - S.deriv A (fun y => (u y).1.snd) x) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_zero 0) rfl)
  have h3 := S.majorant_le (fun y => (WithLp.enorm_snd_le _ (u y).1).trans
    (enorm_le_coe.2 (hK y))) x
  rw [ENNReal.coe_mul]
  exact (congrArg enorm h2).trans_le ((enorm_le_iff_norm_le.2
    (WithLp.norm_toLp_snd 2 _ _ _).le).trans (h1.trans (mul_le_mul_left h3 _)))

/-- The Hessian for a multiple of the slice term. -/
private theorem smul_hessian (r : ℝ) (hA : F.IsConnection A) (u : SmoothSection F.imaginaryPairs) :
    (r • S).hessian hA u = F.hessian hA.1 u + r • S.hessianTerm hA u := by
  have h : (r • S).hessianTerm hA u = r • S.hessianTerm hA u := DFunLike.ext _ _ fun x =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (smul_zero r).symm rfl))
  exact congrArg (F.hessian hA.1 u + ·) h

/-- **The extended Hessian at a fixed pair is Lipschitz** in `L²` and in a factor of the slice
term. -/
theorem exists_norm_smul_hessian_sub_le (u : SmoothSection F.imaginaryPairs) (K : ℝ) : ∃ C : ℝ,
    ∀ {A B : SmoothSection F.forms} (hA : F.IsConnection A) (hB : F.IsConnection B) {p q : ℝ},
      |p| ≤ K → |q| ≤ K →
        ‖(q • S).hessian hB u - (p • S).hessian hA u‖ ≤ C * (|q - p| + ‖B - A‖) := by
  obtain ⟨C, hC⟩ := exists_norm_zero_hessian_sub_le u
  obtain ⟨D, hD⟩ := S.exists_norm_hessianTerm_sub_le u
  refine ⟨C + K * D + S.majorant.bound * ‖u‖, fun hA hB _ _ _ hq => ?_⟩
  rw [smul_hessian, smul_hessian]
  exact norm_add_smul_sub_le hC (hD hA hB) (S.norm_hessianTerm_le hA u) hq C.2 D.2 (norm_nonneg _)

end SliceTerm

end FurtherProofs.Orbifold
