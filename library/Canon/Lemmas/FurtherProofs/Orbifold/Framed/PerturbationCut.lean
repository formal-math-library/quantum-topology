/-
Perturbations of the equation of anti-self-duality over an orbifold which are cut off.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.StripSize

/-!
# Perturbations over orbifolds which are cut off

The product of a perturbation of the equation of anti-self-duality and a smooth function with
compact support is a perturbation.  It depends on the connection on a compact set.

## Main result

* `FurtherProofs.Orbifold.Perturbation.exists_cut`: the product.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The averages at the points of a measurable set. -/
private def Majorant.restrict {M : Type*} [MeasurableSpace M] {μ : Measure M} (J : Majorant μ)
    {K : Set M} (hK : MeasurableSet K) : Majorant μ where
  toFun f := K.indicator (J.toFun f)
  bound := J.bound
  mono h _ := indicator_le_indicator (J.mono h _)
  add_le hf hh x := by
    rw [← indicator_add']
    exact indicator_le_indicator (J.add_le hf hh x)
  smul c f hf := by
    rw [J.smul c hf]
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  measurable hf := (J.measurable hf).indicator hK
  eLpNorm_le hf hp := (eLpNorm_indicator_le _).trans (J.eLpNorm_le hf hp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless]

/-- The derivatives of a function with compact support are bounded. -/
private theorem exists_tensorDeriv_le {T : MetricFrame I M 4} {χ : M → ℝ}
    (hχ : IsSmoothFunction I χ) (hc : HasCompactSupport χ) : ∃ t : ℝ≥0, 1 ≤ t ∧
      ∀ x, ‖χ x‖ₑ + ‖T.tensorDeriv FormSpace χ x‖ₑ ≤ t := by
  obtain ⟨C, hC⟩ := (MetricBundle.isSmooth_trivial.2 hχ).exists_orderSize_le_of_isCompact
    (T := T) (V := ℝ) hc 1
  refine ⟨1 + (C + 2 * C), le_self_add, fun x => ?_⟩
  have h1 : ‖χ x‖ₑ + ‖(MetricBundle.trivial T ℝ).gradient χ x‖ₑ ≤ C := by
    by_cases hx : x ∈ tsupport χ
    · exact hC x hx
    · exact (MetricBundle.orderSize_eq_zero_of_notMem_tsupport
        (F := MetricBundle.trivial T ℝ) 1 hx).trans_le zero_le
  have h2 : ‖(MetricBundle.trivial T ℝ).gradient χ x‖ ≤ C := by
    have h3 := le_add_self.trans h1
    rwa [enorm_eq_nnnorm, ENNReal.coe_le_coe] at h3
  have h3 : ‖T.tensorDeriv FormSpace χ x‖ ≤ 2 * C := by
    refine (T.norm_tensorDeriv_le C.2 fun i => ?_).trans_eq ?_
    · rw [← MetricBundle.deriv_trivial, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ((MetricBundle.trivial T ℝ).gradient χ x) i).trans h2
    · norm_num
  refine le_trans ?_ (ENNReal.coe_le_coe.2 (le_add_self (a := C + 2 * C) (b := 1)))
  rw [ENNReal.coe_add]
  refine add_le_add (le_self_add.trans h1) ?_
  rw [enorm_eq_nnnorm, ENNReal.coe_le_coe]
  exact h3

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Perturbations which are cut off.** -/
theorem Perturbation.exists_cut (P : Perturbation F) {χ : M → ℝ} (hχ : IsSmoothFunction I χ)
    (hc : HasCompactSupport χ) : ∃ Q : Perturbation F,
      (∀ A x, Q.toFun A x = χ x • P.toFun A x) ∧ (∀ A a x, Q.deriv A a x = χ x • P.deriv A a x) ∧
        Q.support = P.support ∩ tsupport χ ∧ Q.HasCompactDomain ∧
          ∀ {f h x}, P.majorant.toFun f x = P.majorant.toFun h x →
            Q.majorant.toFun f x = Q.majorant.toFun h x := by
  obtain ⟨t, ht1, ht⟩ := exists_tensorDeriv_le (T := T) hχ hc
  have hK : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have h0 {x : M} (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h0' {V : Type} [AddCommGroup V] [Module ℝ V] {x : M} (hx : x ∉ tsupport χ) (f : M → V) :
      (fun y => χ y • f y) =ᶠ[𝓝 x] 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hy]
  have ht' (x : M) : ‖χ x‖ₑ ≤ t := le_self_add.trans (ht x)
  have ht2 : (t : ℝ≥0∞) ≤ t * t := by exact_mod_cast le_mul_of_one_le_left' ht1
  have ht3 : (t : ℝ≥0∞) ≤ t * t * t := ht2.trans (by exact_mod_cast le_mul_of_one_le_right' ht1)
  -- the averages
  let J : Majorant T.volume := t • Majorant.restrict P.majorant hK
  have hJ {x : M} (hx : x ∈ tsupport χ) (f : M → ℝ≥0∞) :
      J.toFun f x = t * P.majorant.toFun f x := congrArg (_ * ·) (indicator_of_mem hx _)
  have hJc {x : M} {f h : M → ℝ≥0∞}
      (hfh : x ∈ tsupport χ → P.majorant.toFun f x = P.majorant.toFun h x) :
      J.toFun f x = J.toFun h x := by
    refine congrArg (_ * ·) ?_
    by_cases hx : x ∈ tsupport χ
    · exact (indicator_of_mem hx _).trans ((hfh hx).trans (indicator_of_mem hx _).symm)
    · exact (indicator_of_notMem hx _).trans (indicator_of_notMem hx _).symm
  have hJ0 (x : M) (f : M → ℝ≥0∞) : J.toFun f x ≤ t * P.majorant.toFun f x :=
    mul_le_mul' le_rfl (indicator_le_self _ _ x)
  have hJ1 {x : M} (hx : x ∈ tsupport χ) (f : M → ℝ≥0∞) : P.majorant.toFun f x ≤ J.toFun f x := by
    rw [hJ hx]
    exact le_mul_of_one_le_left' (by exact_mod_cast ht1)
  have k1 (x : M) (f : M → ℝ≥0∞) : ‖χ x‖ₑ * P.majorant.toFun f x ≤ J.toFun f x := by
    by_cases hx : x ∈ tsupport χ
    · rw [hJ hx]
      exact mul_le_mul' (ht' x) le_rfl
    · simp [h0 hx]
  have k2 (x : M) (f h : M → ℝ≥0∞) : ‖χ x‖ₑ * (P.majorant.toFun f x * P.majorant.toFun h x) ≤
      J.toFun f x * J.toFun h x := by
    by_cases hx : x ∈ tsupport χ
    · rw [hJ hx, hJ hx, mul_mul_mul_comm]
      exact mul_le_mul' ((ht' x).trans ht2) le_rfl
    · simp [h0 hx]
  have k3 (x : M) (f h g : M → ℝ≥0∞) :
      ‖χ x‖ₑ * (P.majorant.toFun f x * P.majorant.toFun h x * P.majorant.toFun g x) ≤
        J.toFun f x * J.toFun h x * J.toFun g x := by
    by_cases hx : x ∈ tsupport χ
    · rw [hJ hx, hJ hx, hJ hx]
      exact (mul_le_mul' ((ht' x).trans ht3) le_rfl).trans_eq (by ring)
    · simp [h0 hx]
  have hg {f : M → FormSpace} (hf : F.values.IsSmooth f) (x : M) :
      ‖F.values.gradient (fun y => χ y • f y) x‖ₑ ≤
        ‖χ x‖ₑ * ‖F.values.gradient f x‖ₑ + ‖T.tensorDeriv FormSpace χ x‖ₑ * ‖f x‖ₑ := by
    rw [MetricBundle.gradient_smul (hχ.isDiffFunctionAt _) (hf.isDiffAt x), ← enorm_smul]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    simp only [enorm_eq_nnnorm]
    exact_mod_cast (T.tensorDeriv FormSpace χ x).le_opNNNorm (f x)
  -- the derivatives of higher order
  have ho (m : ℕ) : ∃ C : ℝ≥0, ∀ (x : M) (R B : ℝ≥0), 1 ≤ R → ∀ f, F.values.IsSmooth f →
      (x ∈ tsupport χ → ∀ i ≤ m, F.values.orderSize i f x ≤ B * R ^ i) →
        F.values.orderSize m (fun y => χ y • f y) x ≤ C * B * R ^ m := by
    obtain ⟨C, hC⟩ := F.values.isParallelPairing_smul.exists_orderSize_le m
    obtain ⟨D, hD⟩ := (MetricBundle.isSmooth_trivial.2 hχ).exists_orderSize_le_of_isCompact
      (T := T) (V := ℝ) hc m
    refine ⟨C * D, fun x R B hR f hf h => ?_⟩
    by_cases hx : x ∈ tsupport χ
    swap
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 (h0' hx f))]
      exact zero_le
    have hR' : (1 : ℝ≥0∞) ≤ R := by exact_mod_cast hR
    exact hC χ f (MetricBundle.isSmooth_trivial.2 hχ) hf x R D B hR' (fun i hi =>
      (MetricBundle.orderSize_le_orderSize hi).trans ((hD x hx).trans
        (le_mul_of_one_le_right' (one_le_pow₀ hR')))) (h hx)
  choose D hD using P.exists_isOrderBound
  let B (m : ℕ) : ℝ≥0 := ∑ i ∈ Finset.range (m + 1), D i
  have hB {i m : ℕ} (hi : i ≤ m) : (D i : ℝ≥0∞) ≤ B m := ENNReal.coe_le_coe.2
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  let Q : Perturbation F :=
    { toFun := fun A x => χ x • P.toFun A x
      deriv := fun A a x => χ x • P.deriv A a x
      majorant := J
      bound := t * P.bound
      support := P.support ∩ tsupport χ
      isSmooth := fun hA => (P.isSmooth hA).smul hχ
      apply_zero := fun x hA => by simp [P.apply_zero x hA]
      re_eq_zero := fun x i hA => by simp [P.re_eq_zero x i hA]
      eq_zero := fun {A x} hx => by
        by_cases hx' : x ∈ tsupport χ
        · rw [P.eq_zero fun h => hx ⟨h, hx'⟩, smul_zero]
        · rw [h0 hx', zero_smul]
      enorm_mul_sub_le := fun {A B f} x hA hB hf => by
        refine le_trans ?_ ((mul_le_mul_right (P.enorm_mul_sub_le x hA hB hf) ‖χ x‖ₑ).trans
          (k1 x _))
        rw [← enorm_smul]
        refine (congrArg _ ?_).le
        ext i : 1
        simp only [PiLp.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
      enorm_le := fun x hA => by
        rw [enorm_smul, ENNReal.coe_mul]
        exact mul_le_mul' (ht' x) (P.enorm_le x hA)
      enorm_gradient_le := fun {A} x hA => by
        refine (hg (P.isSmooth hA) x).trans ((add_le_add (mul_le_mul' le_rfl
          (P.enorm_gradient_le x hA)) (mul_le_mul' le_rfl (P.enorm_le x hA))).trans ?_)
        rw [mul_add, add_right_comm, ← add_mul, ENNReal.coe_mul]
        exact add_le_add (mul_le_mul' (ht x) le_rfl) (k1 x _)
      isSmooth_deriv := fun hA ha => (P.isSmooth_deriv hA ha).smul hχ
      deriv_add := fun hA ha hb => funext fun x => by
        rw [P.deriv_add hA ha hb, Pi.add_apply, smul_add, Pi.add_apply]
      deriv_smul := fun r hA ha => funext fun x => by
        rw [P.deriv_smul r hA ha, Pi.smul_apply, smul_comm, Pi.smul_apply]
      enorm_deriv_le := fun x hA ha => by
        rw [enorm_smul]
        exact (mul_le_mul' le_rfl (P.enorm_deriv_le x hA ha)).trans (k1 x _)
      enorm_sub_le := fun {A a} x hA ha => by
        rw [← smul_sub, ← smul_sub, enorm_smul, sq]
        refine (mul_le_mul' le_rfl (P.enorm_sub_le x hA ha)).trans ?_
        rw [sq]
        exact k2 x _ _
      enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
        rw [← smul_sub, enorm_smul]
        exact (mul_le_mul' le_rfl (P.enorm_deriv_sub_le x hA ha hb)).trans (k2 x _ _)
      enorm_gradient_deriv_le := fun {A a} x hA ha => by
        by_cases hx : x ∈ tsupport χ
        swap
        · have h1 : x ∉ tsupport fun y => χ y • P.deriv A a y :=
            notMem_tsupport_iff_eventuallyEq.2 (h0' hx _)
          rw [F.values.gradient_eq_zero_of_notMem_tsupport h1]
          simp
        refine (hg (P.isSmooth_deriv hA ha) x).trans ((add_le_add (mul_le_mul' le_rfl
          (P.enorm_gradient_deriv_le x hA ha)) (mul_le_mul' le_rfl ((P.enorm_deriv_le x hA ha).trans
            (P.majorant.mono (fun y => F.forms.enorm_le_orderSize 1 a y) x)))).trans ?_)
        rw [mul_add, add_right_comm, ← add_mul]
        exact add_le_add ((mul_le_mul' (ht x) le_rfl).trans_eq (hJ hx _).symm) (k2 x _ _)
      enorm_secondDifference_le := fun {A a b d} x hA ha hb hd => by
        rw [← smul_sub, ← smul_sub, ← smul_add, enorm_smul]
        exact (mul_le_mul' le_rfl (P.enorm_secondDifference_le x hA ha hb hd)).trans (k3 x _ _ _)
      exists_isCompact := fun hK' => by
        obtain ⟨L, hL, hP⟩ := P.exists_isCompact hK'
        exact ⟨L, hL, fun f h hfh x hx => hJc fun _ => hP f h hfh hx⟩
      eLpNorm_six_le := fun {a} ha => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := t)
          (g := P.majorant.toFun fun y => ‖a y‖ₑ) (ae_of_all _ fun x => hJ0 x _) 6).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (P.eLpNorm_six_le ha) _
      orderSize_le := fun m => by
        obtain ⟨C, hC⟩ := ho m
        refine ⟨C * B m, fun A x R hA hR h => ?_⟩
        rw [ENNReal.coe_mul]
        refine hC x R (B m) hR _ (P.isSmooth hA) fun hx i hi => ?_
        exact ((hD i).orderSize_le hA hR fun j hj hji =>
          (hJ1 hx _).trans (h j hj (hji.trans hi))).trans (mul_le_mul' (hB hi) le_rfl)
      orderSize_deriv_le := fun m => by
        obtain ⟨C, hC⟩ := ho m
        refine ⟨C * B m, fun A a x R b hA ha hR h h' => ?_⟩
        rw [ENNReal.coe_mul, mul_assoc (C : ℝ≥0∞), ← ENNReal.coe_mul]
        refine hC x R (B m * b) hR _ (P.isSmooth_deriv hA ha) fun hx i hi => ?_
        rw [ENNReal.coe_mul]
        exact ((hD i).orderSize_deriv_le hA ha hR (fun j hj hji =>
          (hJ1 hx _).trans (h j hj (hji.trans hi))) fun j hji =>
            (hJ1 hx _).trans (h' j (hji.trans hi))).trans
              (mul_le_mul' (mul_le_mul' (hB hi) le_rfl) le_rfl) }
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact hc
  exact ⟨Q, fun _ _ => rfl, fun _ _ _ => rfl, rfl, ⟨L, hL, fun f h hfh => funext fun x =>
    hJc fun hx => hPL f h hfh hx⟩, fun h => hJc fun _ => h⟩

end FurtherProofs.Orbifold
