/-
The linearised equation of anti-self-duality in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution

/-!
# The linearised equation in gauge directions

The variation of a connection `A` by gauge transformations near `1` is `d_A f`, for sections `f`
with imaginary values.  The curvature and the terms of a perturbation vary by brackets with `f`, so
the linearised equation vanishes on these directions at a solution.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.deriv_covForm`: the variation of a perturbation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution.deformation_covForm_add`: the
  linearised equation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function with an error of the second order is differentiable. -/
private theorem hasDerivAt_of_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ → V} {X : V} {K : ℝ} (h : ∀ s, ‖R s - R 0 - s • X‖ ≤ s ^ 2 * K) :
    HasDerivAt R X 0 := by
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun s => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_id one_lt_two |>.congr_right fun s => (sub_zero s).symm)
  simpa [mul_comm K] using h s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The covariant derivative of an imaginary section is a form with imaginary values. -/
theorem QuaternionBundle.IsConnection.covForm {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]}
    (hA : F.IsConnection A) (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0) :
    F.IsConnection (F.covForm A f) := by
  refine ⟨?_, fun x i => QuaternionBundle.re_covForm A (hf.isDiffAt x) h0 i⟩
  have h1 := (MetricBundle.isSmooth_gradient hf).sub
    (F.isParallelPairing_lie.forms.flip.isSmooth hA.1 hf)
  convert h1 using 1
  funext x
  ext i : 1
  show F.deriv i f x + ⁅A x i, f x⁆ = F.deriv i f x - (f x * A x i - A x i * f x)
  rw [Ring.lie_def]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {f : M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [BoundarylessManifold I M] in
/-- The error of `1 + s f` in the intertwining relation of a connection and its variation. -/
private theorem defect_eq (hf : F.IsSmooth f) (s : ℝ) (y : M) :
    (WithLp.toLp 2 fun i => F.deriv i (fun y => 1 + s • f y) y + A y i * (1 + s • f y) -
      (1 + s • f y) * (A + s • F.covForm A f) y i : FormSpace) =
      (-s ^ 2) • WithLp.toLp 2 fun i => f y * F.covForm A f y i := by
  ext i : 1
  have h1 : F.deriv i (fun y => 1 + s • f y) y = s • F.deriv i f y := by
    rw [MetricBundle.deriv_add (QuaternionBundle.isSmooth_one.isDiffAt y)
      ((hf.const_smul s).isDiffAt y), QuaternionBundle.deriv_one, zero_add,
      MetricBundle.deriv_const_smul (hf.isDiffAt y)]
  have h2 : (A + s • F.covForm A f) y i = A y i + s • (F.deriv i f y + ⁅A y i, f y⁆) := rfl
  rw [PiLp.toLp_apply, h1, h2]
  show _ = (-s ^ 2) • (f y * (F.deriv i f y + ⁅A y i, f y⁆))
  simp only [Ring.lie_def, mul_add, add_mul, mul_one, one_mul, mul_sub, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, neg_smul, sq, mul_smul]
  abel

/-- The averages of a smooth section with compact support are finite almost everywhere. -/
private theorem ae_ne_top (J : PropertyP.Majorant T.volume) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : M → V}
    (hw : F.IsSmooth w) (hc : HasCompactSupport w) :
    ∀ᵐ x ∂T.volume, J.toFun (fun y => ‖w y‖ₑ) x ≠ ⊤ := by
  have h1 : Measurable fun y => ‖w y‖ₑ := by
    simpa only [ofReal_norm] using hw.continuous_norm.measurable.ennreal_ofReal
  have h2 := (J.eLpNorm_le h1 le_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    ((eLpNorm_enorm w).trans_lt (hw.memLp 1 hc).2))
  rw [eLpNorm_one_eq_lintegral_enorm] at h2
  exact (ae_lt_top (J.measurable h1) h2.ne).mono fun x hx => hx.ne

/-- The first order part of an approximate intertwining relation. -/
private theorem eq_lie_of_forall_le {v X : ℍ[ℝ]} {R : ℝ → ℍ[ℝ]} {K₁ K₂ : ℝ}
    (h1 : ∀ s : ℝ, ‖(1 + s • v) * R s - R 0 * (1 + s • v)‖ ≤ s ^ 2 * K₁)
    (h2 : ∀ s : ℝ, ‖R s - R 0 - s • X‖ ≤ s ^ 2 * K₂) : X = ⁅R 0, v⁆ := by
  have h3 : HasDerivAt (fun s : ℝ => 1 + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add 1
  have h4 := (h3.mul (hasDerivAt_of_norm_le h2)).sub (h3.const_mul (R 0))
  have h5 : HasDerivAt (fun s => (1 + s • v) * R s - R 0 * (1 + s • v)) 0 0 :=
    hasDerivAt_of_norm_le fun s => by simpa using h1 s
  have h6 := h4.unique h5
  rw [zero_smul, add_zero, one_mul, sub_eq_zero] at h6
  rw [Ring.lie_def, ← h6]
  abel

/-- **A perturbation varies by brackets along gauge orbits.** -/
theorem Perturbation.deriv_covForm (P : Perturbation F) (hA : F.IsConnection A)
    (hf : F.IsTest f) (x : M) (i : Fin 4) :
    P.deriv A (F.covForm A f) x i = ⁅P.toFun A x i, f x⁆ := by
  set a := F.covForm A f
  have ha : F.IsConnection a := hA.covForm hf.isSmooth hf.re_eq_zero
  have hs : F.values.IsSmooth fun x => P.deriv A a x -
      WithLp.toLp 2 fun i => ⁅P.toFun A x i, f x⁆ := (P.isSmooth_deriv hA ha).sub
    ((F.isParallelPairing_lie.tensor T.values).isSmooth (P.isSmooth hA) hf.isSmooth)
  have key : ∀ᵐ x ∂T.volume, P.deriv A a x = WithLp.toLp 2 fun i => ⁅P.toFun A x i, f x⁆ := by
    set b : M → FormSpace := fun y => WithLp.toLp 2 fun i => f y * a y i
    have hb : F.forms.IsSmooth b := F.isParallelPairing_mul.forms.isSmooth hf.isSmooth ha.1
    have hac : HasCompactSupport a := hf.hasCompactSupport.mono' fun x hx => by
      by_contra h
      exact hx (QuaternionBundle.covForm_eq_zero_of_notMem_tsupport A h)
    have hbc : HasCompactSupport b := hac.mono fun x hx h => hx (by
      ext i : 1
      show f x * a x i = 0
      rw [h]
      exact mul_zero _)
    have hB (s : ℝ) : F.IsConnection (s • a) :=
      ⟨ha.1.const_smul s, fun x i => by
        rw [Pi.smul_apply, PiLp.smul_apply, Quaternion.re_smul, ha.2, smul_zero]⟩
    have hm {w : M → FormSpace} (hw : F.forms.IsSmooth w) : Measurable fun y => ‖w y‖ₑ := by
      simpa only [ofReal_norm] using hw.continuous_norm.measurable.ennreal_ofReal
    have hx {w : FormSpace} {s : ℝ} {r : ℝ≥0∞} (hr : r ≠ ⊤) (h : ‖w‖ₑ ≤ ‖s ^ 2‖ₑ * r) (i : Fin 4) :
        ‖w i‖ ≤ s ^ 2 * r.toReal := by
      refine (PiLp.norm_apply_le w i).trans ?_
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hr) h
      rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (sq_nonneg s)] at h1
    have h0 : A + (0 : ℝ) • a = A := by rw [zero_smul, add_zero]
    filter_upwards [ae_ne_top P.majorant ha.1 hac, ae_ne_top P.majorant hb hbc] with x h1 h2
    ext i : 1
    have h3 (s : ℝ) := P.enorm_mul_sub_le (f := fun y => 1 + s • f y) x hA
      (B := A + s • a) ⟨hA.1.add (hB s).1, fun x i => by
        rw [Pi.add_apply, PiLp.add_apply, Quaternion.re_add, hA.2, (hB s).2, add_zero]⟩
      (QuaternionBundle.isSmooth_one.add (hf.isSmooth.const_smul s))
    have h4 (s : ℝ) := P.enorm_sub_le x hA (hB s)
    refine (eq_lie_of_forall_le (v := f x) (R := fun s => P.toFun (A + s • a) x i)
      (K₁ := (P.majorant.toFun (fun y => ‖b y‖ₑ) x).toReal)
      (K₂ := (P.majorant.toFun (fun y => ‖a y‖ₑ) x ^ 2).toReal) (fun s => ?_) fun s => ?_).trans ?_
    · rw [h0]
      refine hx h2 ((h3 s).trans_eq ?_) i
      simp only [a, defect_eq hf.isSmooth, enorm_smul, enorm_neg]
      exact congrFun (P.majorant.smul ‖s ^ 2‖₊ (hm hb)) x
    · rw [h0]
      have h5 := h4 s
      rw [P.deriv_smul s hA ha] at h5
      refine hx (ENNReal.pow_ne_top h1) (h5.trans_eq ?_) i
      simp only [Pi.smul_apply, enorm_smul]
      rw [show P.majorant.toFun (fun y => ‖s‖ₑ * ‖a y‖ₑ) x = _ from
        congrFun (P.majorant.smul ‖s‖₊ (hm ha.1)) x, mul_pow, enorm_pow]
      rfl
    · rw [h0]
  have h1 := congrFun ((hs.continuous_norm.ae_eq_iff_eq T.volume continuous_const).1
    (key.mono fun x hx => norm_eq_zero.2 (sub_eq_zero.2 hx))) x
  exact congrArg (fun v : FormSpace => v i) (sub_eq_zero.1 (norm_eq_zero.1 h1))

/-- **The linearised equation vanishes on gauge directions** at a solution. -/
theorem QuaternionBundle.IsSolution.deformation_covForm_add {P : Perturbation F}
    (hA : F.IsSolution P.toFun A) (hf : F.IsTest f) (i : Fin 3) (x : M) :
    F.deformation A (F.covForm A f) x i.succ + P.deriv A (F.covForm A f) x i.succ = 0 := by
  rw [QuaternionBundle.deformation_covForm (hA.isConnection.1.isDiffAt x)
    (hf.isSmooth.isSmoothAt x), P.deriv_covForm hA.isConnection hf,
    eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), Ring.lie_def, Ring.lie_def,
    neg_mul, mul_neg]
  abel

end FurtherProofs.InstantonKnot
