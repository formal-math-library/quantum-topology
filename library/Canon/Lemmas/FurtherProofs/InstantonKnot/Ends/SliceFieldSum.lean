/-
Sums and multiples of fields that depend on a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum

/-!
# Sums of fields

The sum of two fields of one-forms that depend on a connection, and the multiples of one by real
numbers, satisfy the same estimates.

## Main definitions

* The instances `Zero`, `Add` and `SMul ℝ` on `FurtherProofs.InstantonKnot.SliceField F` and on
  `FurtherProofs.InstantonKnot.SliceTerm F`.
* `FurtherProofs.InstantonKnot.SliceTerm.ofField`: slice terms from fields that are gradients.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

section Path

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A B : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

theorem QuaternionBundle.IsConnectionPath.add (hA : F.IsConnectionPath A)
    (hB : F.IsConnectionPath B) : F.IsConnectionPath fun t => A t + B t :=
  ⟨hA.isSmooth.add hB.isSmooth, fun t x i => by simp [hA.re_eq_zero, hB.re_eq_zero]⟩

theorem QuaternionBundle.IsConnectionPath.const_smul (c : ℝ) (hA : F.IsConnectionPath A) :
    F.IsConnectionPath fun t => c • A t :=
  ⟨hA.isSmooth.const_smul c, fun t x i => by simp [hA.re_eq_zero]⟩

theorem QuaternionBundle.isConnectionPath_zero : F.IsConnectionPath fun _ => 0 :=
  F.isConnection_zero.path

end Path

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceField

/-- The field zero. -/
instance : Zero (SliceField F) where
  zero :=
    have h0 (p : ℝ × N) : p ∉ tsupport fun _ : ℝ × N => (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) := by
      simp [tsupport]
    { toFun := fun _ => 0
      deriv := fun _ _ => 0
      majorant := 0
      bound := 0
      isConnectionPath := fun _ => QuaternionBundle.isConnectionPath_zero
      isConnectionPath_deriv := fun _ _ => QuaternionBundle.isConnectionPath_zero
      hasDerivAt := fun t x _ => hasDerivAt_const t _
      deriv_add := fun _ _ _ => (add_zero 0).symm
      deriv_smul := fun c _ _ => (smul_zero c).symm
      enorm_le := fun x _ => by simp
      enorm_mul_sub_le := fun {_ _ f} x _ _ _ => by
        have h : (WithLp.toLp 2 fun _ : Fin 3 => f x * 0 - 0 * f x) = 0 := PiLp.ext fun i => by simp
        exact (congrArg enorm h).trans_le (by simp)
      enorm_deriv_le := fun x _ _ => by simp
      enorm_deriv_sub_le := fun x _ _ _ => by simp
      enorm_secondDifference_le := fun x _ _ _ _ => by simp
      measurable_majorant := fun _ => measurable_const
      majorant_one_le := fun x => le_rfl
      eLpNorm_six_le := fun _ => by simp [show (0 : Majorant T.volume).toFun _ = 0 from rfl]
      orderSize_le := fun m => ⟨0, fun _ t x _ _ _ _ => by
        refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h0 (t, x))).trans_le zero_le⟩
      orderSize_deriv_le := fun m => ⟨0, fun _ _ t x _ _ _ _ _ _ _ => by
        refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h0 (t, x))).trans_le zero_le⟩ }

/-- The norm of a one-form on the cylinder is measurable. -/
private theorem measurable_enorm {n : ℕ} {a : ℝ × N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : Continuous fun p => ‖a p‖) : Measurable fun p => ‖a p‖ₑ := by
  simpa only [ofReal_norm] using ha.measurable.ennreal_ofReal

/-- **Sums of fields.** -/
instance : Add (SliceField F) where
  add P Q :=
    { toFun := fun A => P.toFun A + Q.toFun A
      deriv := fun A a => P.deriv A a + Q.deriv A a
      majorant := P.majorant + Q.majorant
      bound := P.bound + Q.bound
      isConnectionPath := fun hA => (P.isConnectionPath hA).add (Q.isConnectionPath hA)
      isConnectionPath_deriv := fun hA ha =>
        (P.isConnectionPath_deriv hA ha).add (Q.isConnectionPath_deriv hA ha)
      hasDerivAt := fun t x hA => (P.hasDerivAt t x hA).add (Q.hasDerivAt t x hA)
      deriv_add := fun hA ha hb => by
        rw [P.deriv_add hA ha hb, Q.deriv_add hA ha hb, add_add_add_comm]
      deriv_smul := fun c hA ha => by rw [P.deriv_smul c hA ha, Q.deriv_smul c hA ha, smul_add]
      enorm_le := fun x hA => (enorm_add_le _ _).trans
        (by rw [ENNReal.coe_add]; exact add_le_add (P.enorm_le x hA) (Q.enorm_le x hA))
      enorm_mul_sub_le := fun {A B f} x hA hB hf => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans (add_le_add
          (P.enorm_mul_sub_le x hA hB hf) (Q.enorm_mul_sub_le x hA hB hf)))
        ext i : 1
        simp only [Pi.add_apply, PiLp.add_apply, mul_add, add_mul]
        abel
      enorm_deriv_le := fun x hA ha => (enorm_add_le _ _).trans
        (add_le_add (P.enorm_deriv_le x hA ha) (Q.enorm_deriv_le x hA ha))
      enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_deriv_sub_le x hA ha hb) (Q.enorm_deriv_sub_le x hA ha hb)).trans ?_))
        · simp only [Pi.add_apply]
          abel
        · rw [Majorant.add_toFun, Majorant.add_toFun, add_mul]
          exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      enorm_secondDifference_le := fun {A a b c} x hA ha hb hc => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_secondDifference_le x hA ha hb hc)
            (Q.enorm_secondDifference_le x hA ha hb hc)).trans ?_))
        · simp only [Pi.add_apply]
          abel
        · rw [Majorant.add_toFun, Majorant.add_toFun, Majorant.add_toFun, mul_add]
          exact add_le_add (mul_le_mul_left (mul_le_mul' le_self_add le_self_add) _)
            (mul_le_mul_left (mul_le_mul' le_add_self le_add_self) _)
      measurable_majorant := fun hf => (P.measurable_majorant hf).add (Q.measurable_majorant hf)
      majorant_one_le := fun x => by
        rw [ENNReal.coe_add]
        exact add_le_add (P.majorant_one_le x) (Q.majorant_one_le x)
      eLpNorm_six_le := fun {a} ha => by
        have h1 := measurable_enorm ha.1.continuous_norm
        refine (eLpNorm_add_le (P.measurable_majorant h1).aestronglyMeasurable
          (Q.measurable_majorant h1).aestronglyMeasurable (by norm_num)).trans ?_
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (P.eLpNorm_six_le ha) (Q.eLpNorm_six_le ha)
      orderSize_le := fun m => by
        obtain ⟨C, hC⟩ := P.orderSize_le m
        obtain ⟨D, hD⟩ := Q.orderSize_le m
        refine ⟨C + D, fun A t x R hA hR h => (MetricBundle.orderSize_add_le m
          (P.isConnectionPath hA).isSmooth (Q.isConnectionPath hA).isSmooth (t, x)).trans ?_⟩
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (hC A t x R hA hR fun i h1 h2 => le_self_add.trans (h i h1 h2))
          (hD A t x R hA hR fun i h1 h2 => le_add_self.trans (h i h1 h2))
      orderSize_deriv_le := fun m => by
        obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
        obtain ⟨D, hD⟩ := Q.orderSize_deriv_le m
        refine ⟨C + D, fun A a t x R B hA ha hR h h' => (MetricBundle.orderSize_add_le m
          (P.isConnectionPath_deriv hA ha).isSmooth
            (Q.isConnectionPath_deriv hA ha).isSmooth (t, x)).trans ?_⟩
        rw [ENNReal.coe_add, add_mul, add_mul]
        exact add_le_add (hC A a t x R B hA ha hR (fun i h1 h2 => le_self_add.trans (h i h1 h2))
            fun i hi => le_self_add.trans (h' i hi))
          (hD A a t x R B hA ha hR (fun i h1 h2 => le_add_self.trans (h i h1 h2))
            fun i hi => le_add_self.trans (h' i hi)) }

/-- **Multiples of fields.** -/
instance : SMul ℝ (SliceField F) where
  smul c P :=
    have hc : ‖c‖ₑ ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact le_add_self
    have hc1 : 1 ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact le_self_add
    have hc2 : ‖c‖ₑ ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) * ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) :=
      hc.trans (le_mul_of_one_le_left' hc1)
    have hc3 : ‖c‖ₑ ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) * ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) *
        ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) :=
      hc2.trans (le_mul_of_one_le_right' hc1)
    { toFun := fun A => c • P.toFun A
      deriv := fun A a => c • P.deriv A a
      majorant := (1 + ‖c‖₊ : ℝ≥0) • P.majorant
      bound := (1 + ‖c‖₊) * P.bound
      isConnectionPath := fun hA => (P.isConnectionPath hA).const_smul c
      isConnectionPath_deriv := fun hA ha => (P.isConnectionPath_deriv hA ha).const_smul c
      hasDerivAt := fun t x hA => (P.hasDerivAt t x hA).const_smul c
      deriv_add := fun hA ha hb => by rw [P.deriv_add hA ha hb, smul_add]
      deriv_smul := fun r hA ha => by rw [P.deriv_smul r hA ha, smul_comm]
      enorm_le := fun x hA => by
        rw [Pi.smul_apply, enorm_smul, ENNReal.coe_mul]
        exact mul_le_mul' hc (P.enorm_le x hA)
      enorm_mul_sub_le := fun {A B f} x hA hB hf => by
        refine le_trans (le_of_eq ?_) (mul_le_mul' hc (P.enorm_mul_sub_le x hA hB hf))
        rw [← enorm_smul]
        refine congrArg _ ?_
        ext i : 1
        simp only [Pi.smul_apply, PiLp.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
      enorm_deriv_le := fun x hA ha => by
        rw [Pi.smul_apply, enorm_smul]
        exact mul_le_mul' hc (P.enorm_deriv_le x hA ha)
      enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
        simp only [Pi.smul_apply]
        rw [← smul_sub, enorm_smul, Majorant.smul_toFun, Majorant.smul_toFun, mul_mul_mul_comm]
        exact mul_le_mul' hc2 (P.enorm_deriv_sub_le x hA ha hb)
      enorm_secondDifference_le := fun {A a b d} x hA ha hb hd => by
        simp only [Pi.smul_apply]
        rw [← smul_sub, ← smul_sub, ← smul_add, enorm_smul, Majorant.smul_toFun,
          Majorant.smul_toFun, Majorant.smul_toFun]
        exact (mul_le_mul' hc3 (P.enorm_secondDifference_le x hA ha hb hd)).trans_eq (by ring)
      measurable_majorant := fun hf => (P.measurable_majorant hf).const_mul _
      majorant_one_le := fun x => by
        rw [ENNReal.coe_mul]
        exact mul_le_mul_right (P.majorant_one_le x) _
      eLpNorm_six_le := fun {a} ha => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := 1 + ‖c‖₊)
          (g := fun p : ℝ × N => P.majorant.toFun (fun y => ‖a (p.1, y)‖ₑ) p.2)
            (ae_of_all _ fun x => le_rfl) 6).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (P.eLpNorm_six_le ha) _
      orderSize_le := fun m => by
        obtain ⟨C, hC⟩ := P.orderSize_le m
        refine ⟨‖c‖₊ * C, fun A t x R hA hR h => ?_⟩
        refine (MetricBundle.orderSize_const_smul m (P.isConnectionPath hA).isSmooth c
          (t, x)).trans_le ?_
        rw [ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (hC A t x R hA hR fun i h1 h2 =>
          (le_mul_of_one_le_left' hc1).trans (h i h1 h2)) _
      orderSize_deriv_le := fun m => by
        obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
        refine ⟨‖c‖₊ * C, fun A a t x R B hA ha hR h h' => ?_⟩
        refine (MetricBundle.orderSize_const_smul m (P.isConnectionPath_deriv hA ha).isSmooth c
          (t, x)).trans_le ?_
        rw [ENNReal.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (C : ℝ≥0∞)]
        exact mul_le_mul_right (hC A a t x R B hA ha hR (fun i h1 h2 =>
          (le_mul_of_one_le_left' hc1).trans (h i h1 h2)) fun i hi =>
            (le_mul_of_one_le_left' hc1).trans (h' i hi)) _ }

variable (P Q : SliceField F) (c : ℝ) (A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])

@[simp]
theorem add_toFun : (P + Q).toFun A = P.toFun A + Q.toFun A := rfl

@[simp]
theorem smul_toFun : (c • P).toFun A = c • P.toFun A := rfl

@[simp]
theorem zero_toFun : (0 : SliceField F).toFun A = 0 := rfl

variable {A a} in
/-- The pairings of the field with one-forms are integrable. -/
theorem integrable_inner [BoundarylessManifold I N] [CompactSpace N] (hA : F.IsConnection A)
    (ha : F.IsConnection a) : Integrable (fun x => ⟪P.toFun A x, a x⟫) T.volume :=
  (((P.isConnectionPath hA.path).isConnection 0).1.contMDiff_inner
    ha.1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SliceField

/-- **A field which is the gradient** of a bounded invariant function of the connections. -/
def SliceTerm.ofField (P : SliceField F) (φ : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℝ) (C : ℝ≥0)
    (h : ∀ A, F.IsConnection A → |φ A| ≤ C)
    (hgauge : ∀ A, F.IsConnection A → ∀ u ∈ F.gaugeGroup, φ (F.gaugeTransform u A) = φ A)
    (hderiv : ∀ A, F.IsConnectionPath A → ∀ t, HasDerivAt (fun s => φ (A s))
      (∫ x, ⟪P.toFun (A t) x, deriv (fun s => A s x) t⟫ ∂T.volume) t) : SliceTerm F :=
  have hle : (P.bound : ℝ≥0∞) ≤ ((P.bound + C : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 le_self_add
  { P with
    bound := P.bound + C
    enorm_le := fun x hA => (P.enorm_le x hA).trans hle
    majorant_one_le := fun x => (P.majorant_one_le x).trans hle
    eLpNorm_six_le := fun ha => (P.eLpNorm_six_le ha).trans (mul_le_mul_left hle _)
    function := φ
    abs_function_le := fun hA => (h _ hA).trans (NNReal.coe_le_coe.2 le_add_self)
    function_gaugeTransform := fun hA hu => hgauge _ hA _ hu
    hasDerivAt_function := fun t hA => hderiv _ hA t }

namespace SliceTerm

/-- The term zero. -/
instance : Zero (SliceTerm F) where
  zero := ofField 0 (fun _ => 0) 0 (fun _ _ => by simp) (fun _ _ _ _ => rfl) fun _ _ t => by
    simpa using hasDerivAt_const t (0 : ℝ)

/-- **Multiples of terms.** -/
instance : SMul ℝ (SliceTerm F) where
  smul c P := ofField (c • P.toSliceField) (fun A => c * P.function A) (‖c‖₊ * P.bound)
    (fun A hA => by
      rw [abs_mul, NNReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (P.abs_function_le hA) (abs_nonneg c))
    (fun A hA u hu => by rw [P.function_gaugeTransform hA hu]) fun A hA t => by
      simp only [SliceField.smul_toFun, Pi.smul_apply, real_inner_smul_left]
      rw [integral_const_mul]
      exact (P.hasDerivAt_function t hA).const_mul c

variable [BoundarylessManifold I N] [CompactSpace N]

/-- **Sums of terms.** -/
instance : Add (SliceTerm F) where
  add P Q := ofField (P.toSliceField + Q.toSliceField) (fun A => P.function A + Q.function A)
    (P.bound + Q.bound)
    (fun A hA => (abs_add_le _ _).trans (by
      rw [NNReal.coe_add]
      exact add_le_add (P.abs_function_le hA) (Q.abs_function_le hA)))
    (fun A hA u hu => by rw [P.function_gaugeTransform hA hu, Q.function_gaugeTransform hA hu])
    fun A hA t => by
      have ha : F.IsConnection fun x => deriv (fun s => A s x) t := hA.velocity.isConnection t
      simp only [SliceField.add_toFun, Pi.add_apply, inner_add_left]
      rw [integral_add (P.integrable_inner (hA.isConnection t) ha)
        (Q.integrable_inner (hA.isConnection t) ha)]
      exact (P.hasDerivAt_function t hA).add (Q.hasDerivAt_function t hA)

variable (P Q : SliceTerm F) (c : ℝ) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])

theorem add_toFun : (P + Q).toFun A = P.toFun A + Q.toFun A := rfl

theorem add_function : (P + Q).function A = P.function A + Q.function A := rfl

omit [BoundarylessManifold I N] [CompactSpace N] in
theorem smul_toFun : (c • P).toFun A = c • P.toFun A := rfl

omit [BoundarylessManifold I N] [CompactSpace N] in
theorem smul_function : (c • P).function A = c * P.function A := rfl

omit [BoundarylessManifold I N] [CompactSpace N] in
theorem zero_toFun : (0 : SliceTerm F).toFun A = 0 := rfl

omit [BoundarylessManifold I N] [CompactSpace N] in
theorem zero_function : (0 : SliceTerm F).function A = 0 := rfl

end SliceTerm

end FurtherProofs.InstantonKnot
