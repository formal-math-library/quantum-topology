/-
Small multiples of smooth perturbations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum

/-!
# Small multiples of perturbations

A perturbation on the slices is multiplied by a number which is at most `t`, `t²` and `t³`.  Then
the averages in its estimates may be multiplied by `t`, so the bounds of small multiples are small.

## Main definition

* `FurtherProofs.Orbifold.SliceField.rescale`: a multiple, with averages multiplied by `t`.

## Main results

* `FurtherProofs.Orbifold.SliceField.isBound_rescale`: its bounds.
* `FurtherProofs.Orbifold.SliceTerm.exists_rescale`: multiples of perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} [I.Boundaryless]

namespace SliceField

section Order

variable {P : SliceField F} (c : ℝ) {t : ℝ≥0} (ht : 0 < t) {m : ℕ} {C R : ℝ≥0}
  {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (s : ℝ) (x : N)
include ht

omit [I.Boundaryless] in
private theorem le_inv_mul {y z : ℝ≥0∞} (h : t * y ≤ z) : y ≤ (t⁻¹ : ℝ≥0) * z := by
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
  rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ht.ne', ENNReal.coe_one, one_mul]

/-- The derivatives of a multiple of the field along a path. -/
private theorem orderSize_smul_toFun_le (hA : F.IsConnectionPath A) (hR : 1 ≤ R)
    (hC : ∀ R : ℝ≥0, 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m → P.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (s, y)) x ≤ R ^ i) →
        F.forms.cylinder.orderSize m (fun p => P.toFun (A p.1) p.2) (s, x) ≤ C * R ^ m)
    (h : ∀ i, 1 ≤ i → i ≤ m → t * P.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (s, y)) x ≤ R ^ i) :
    F.forms.cylinder.orderSize m (fun p => c • P.toFun (A p.1) p.2) (s, x) ≤
      (‖c‖₊ * C * (1 + t⁻¹) ^ m : ℝ≥0) * R ^ m := by
  have h1 := hC ((1 + t⁻¹) * R) (one_le_mul le_self_add hR) fun i h1 hi => by
    refine (le_inv_mul ht (h i h1 hi)).trans ?_
    rw [ENNReal.coe_mul, mul_pow]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast (le_add_self (a := t⁻¹) (b := 1)).trans
      (le_self_pow₀ (a := 1 + t⁻¹) le_self_add (by omega))
  rw [MetricBundle.orderSize_const_smul m (P.isConnectionPath hA).isSmooth c (s, x)]
  refine (mul_le_mul' le_rfl h1).trans_eq ?_
  rw [ENNReal.coe_mul, mul_pow]
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, enorm_eq_nnnorm]
  ring

private theorem orderSize_smul_deriv_le {B : ℝ≥0} (hA : F.IsConnectionPath A)
    (ha : F.IsConnectionPath a) (hR : 1 ≤ R)
    (hC : ∀ R B : ℝ≥0, 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m → P.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (s, y)) x ≤ R ^ i) →
      (∀ i ≤ m, P.majorant.toFun
        (fun y => F.forms.cylinder.orderSize i (fun p => a p.1 p.2) (s, y)) x ≤ B * R ^ i) →
        F.forms.cylinder.orderSize m (fun p => P.deriv (A p.1) (a p.1) p.2) (s, x) ≤
          C * B * R ^ m)
    (h : ∀ i, 1 ≤ i → i ≤ m → t * P.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (s, y)) x ≤ R ^ i)
    (h' : ∀ i ≤ m, t * P.majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => a p.1 p.2) (s, y)) x ≤ B * R ^ i) :
    F.forms.cylinder.orderSize m (fun p => c • P.deriv (A p.1) (a p.1) p.2) (s, x) ≤
      (‖c‖₊ * C * (1 + t⁻¹) ^ (m + 1) : ℝ≥0) * B * R ^ m := by
  have h1 := hC ((1 + t⁻¹) * R) ((1 + t⁻¹) * B) (one_le_mul le_self_add hR) (fun i h1 hi => by
    refine (le_inv_mul ht (h i h1 hi)).trans ?_
    rw [ENNReal.coe_mul, mul_pow]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast (le_add_self (a := t⁻¹) (b := 1)).trans
      (le_self_pow₀ (a := 1 + t⁻¹) le_self_add (by omega))) fun i hi => by
    refine (le_inv_mul ht (h' i hi)).trans ?_
    rw [← mul_assoc, ENNReal.coe_mul]
    refine mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl)
      (pow_le_pow_left' (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_self_add)) i)
  rw [MetricBundle.orderSize_const_smul m (P.isConnectionPath_deriv hA ha).isSmooth c (s, x)]
  refine (mul_le_mul' le_rfl h1).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, enorm_eq_nnnorm, mul_pow, pow_succ]
  ring

end Order

variable (P : SliceField F) (c : ℝ) {t : ℝ≥0} (ht : 0 < t)

/-- **Multiples by small numbers**, with averages multiplied by `t`. -/
def rescale (h1 : ‖c‖₊ ≤ t) (h2 : ‖c‖₊ ≤ t ^ 2) (h3 : ‖c‖₊ ≤ t ^ 3) : SliceField F :=
  have hc1 : ‖c‖ₑ ≤ t := ENNReal.coe_le_coe.2 h1
  have hc2 : ‖c‖ₑ ≤ t * t := by
    rw [← sq]
    exact_mod_cast ENNReal.coe_le_coe.2 h2
  have hc3 : ‖c‖ₑ ≤ t * t * t := by
    rw [← sq, ← pow_succ]
    exact_mod_cast ENNReal.coe_le_coe.2 h3
  { toFun := fun A => c • P.toFun A
    deriv := fun A a => c • P.deriv A a
    majorant := t • P.majorant
    bound := t * P.bound
    isConnectionPath := fun hA => (P.isConnectionPath hA).const_smul c
    isConnectionPath_deriv := fun hA ha => (P.isConnectionPath_deriv hA ha).const_smul c
    hasDerivAt := fun t x hA => (P.hasDerivAt t x hA).const_smul c
    deriv_add := fun hA ha hb => by rw [P.deriv_add hA ha hb, smul_add]
    deriv_smul := fun r hA ha => by rw [P.deriv_smul r hA ha, smul_comm]
    enorm_le := fun x hA => by
      rw [Pi.smul_apply, enorm_smul, ENNReal.coe_mul]
      exact mul_le_mul' hc1 (P.enorm_le x hA)
    enorm_mul_sub_le := fun {A B f} x hA hB hf => by
      refine le_trans (le_of_eq ?_) (mul_le_mul' hc1 (P.enorm_mul_sub_le x hA hB hf))
      rw [← enorm_smul]
      refine congrArg _ ?_
      ext i : 1
      simp only [Pi.smul_apply, PiLp.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
    enorm_deriv_le := fun x hA ha => by
      rw [Pi.smul_apply, enorm_smul]
      exact mul_le_mul' hc1 (P.enorm_deriv_le x hA ha)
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
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := t)
        (g := fun p : ℝ × N => P.majorant.toFun (fun y => ‖a (p.1, y)‖ₑ) p.2)
          (ae_of_all _ fun x => le_rfl) 6).trans ?_
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_right (P.eLpNorm_six_le ha) _
    orderSize_le := fun m => by
      obtain ⟨C, hC⟩ := P.orderSize_le m
      exact ⟨_, fun A s x R hA hR h => orderSize_smul_toFun_le c ht s x hA hR
        (fun R hR h => hC A s x R hA hR h) h⟩
    orderSize_deriv_le := fun m => by
      obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
      exact ⟨_, fun A a s x R B hA ha hR h h' => orderSize_smul_deriv_le c ht s x hA ha hR
        (fun R B hR h h' => hC A a s x R B hA ha hR h h') h h'⟩ }

variable {P c} (h1 : ‖c‖₊ ≤ t) (h2 : ‖c‖₊ ≤ t ^ 2) (h3 : ‖c‖₊ ≤ t ^ 3) (hP : P.IsSmoothTerm)
include hP

/-- **Bounds of small multiples.** -/
theorem isBound_rescale {m : ℕ} {B C : ℝ≥0} (hB : P.IsBound 0 B) (hC : P.IsBound m C) :
    (P.rescale c ht h1 h2 h3).IsBound m (t * B + ‖c‖₊ * C * (1 + t⁻¹) ^ (m + 2)) := by
  have hu : 1 ≤ 1 + t⁻¹ := le_self_add
  have hle {j : ℕ} (hj : j ≤ m + 2) : ((‖c‖₊ * C * (1 + t⁻¹) ^ j : ℝ≥0) : ℝ≥0∞) ≤
      (t * B + ‖c‖₊ * C * (1 + t⁻¹) ^ (m + 2) : ℝ≥0) :=
    ENNReal.coe_le_coe.2 ((mul_le_mul' le_rfl (pow_le_pow_right₀ hu hj)).trans le_add_self)
  have hmaj (f : N → ℝ≥0∞) (x : N) : P.majorant.toFun f x ≤
      (1 + t⁻¹ : ℝ≥0) * (P.rescale c ht h1 h2 h3).majorant.toFun f x :=
    (le_inv_mul ht le_rfl).trans (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl)
  refine
    { majorant_bound_le := (mul_le_mul' le_rfl hB.majorant_bound_le).trans le_self_add
      bound_le := (mul_le_mul' le_rfl hB.bound_le).trans le_self_add
      majorant_le := fun {a} p ha => ?_
      orderSize_le := fun s x _ hA hR h => (orderSize_smul_toFun_le c ht s x hA hR
        (fun R hR h => hC.orderSize_le s x hA hR h) h).trans (mul_le_mul' (hle (by omega)) le_rfl)
      orderSize_deriv_le := fun s x _ _ hA ha hR h h' => (orderSize_smul_deriv_le c ht s x hA ha hR
        (fun R B hR h h' => hC.orderSize_deriv_le s x hA ha hR h h') h h').trans
          (mul_le_mul' (mul_le_mul' (hle (by omega)) le_rfl) le_rfl)
      iteratedDeriv_le := fun {A a} x hA ha => ?_
      gradient_iteratedDeriv_le := fun {A a} s x hA ha => ?_ }
  · have h := mul_le_mul' (le_refl (t : ℝ≥0∞)) (hB.majorant_le p ha)
    rw [← mul_assoc, ← ENNReal.coe_mul] at h
    exact h.trans (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl)
  · have h := hC.iteratedDeriv_le x hA ha
    show ‖iteratedDeriv (m + 1) (fun s : ℝ => c • P.toFun (A + s • a) x) 0‖ₑ ≤ _
    rw [iteratedDeriv_fun_const_smul_field, enorm_smul]
    refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl
      (pow_le_pow_left' (hmaj _ x) _)))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul' (hle (j := m + 1) (by omega)) le_rfl)
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, enorm_eq_nnnorm, mul_pow]
    ring
  · have h := hC.gradient_iteratedDeriv_le s x hA ha
    show ‖F.forms.cylinder.gradient (fun p : ℝ × N => iteratedDeriv (m + 1)
      (fun s : ℝ => c • P.toFun (A p.1 + s • a p.1) p.2) 0) (s, x)‖ₑ ≤ _
    simp only [iteratedDeriv_fun_const_smul_field]
    rw [MetricBundle.gradient_const_smul ((hP.isSmooth_iteratedDeriv hA ha _).isDiffAt _),
      enorm_smul]
    refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' (mul_le_mul' le_rfl
      (pow_le_pow_left' (hmaj _ x) _)) (add_le_add ((hmaj _ x).trans (le_mul_of_one_le_left'
        (ENNReal.one_le_coe_iff.2 hu))) (mul_le_mul' (hmaj _ x) (hmaj _ x)))))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul' (mul_le_mul' (hle le_rfl) le_rfl) le_rfl)
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, enorm_eq_nnnorm, mul_pow]
    ring

/-- **Small multiples** of smooth fields are smooth. -/
theorem isSmoothTerm_rescale : (P.rescale c ht h1 h2 h3).IsSmoothTerm := by
  obtain ⟨B, hB⟩ := hP.exists_isBound 0
  have h (m : ℕ) : ∃ C, (P.rescale c ht h1 h2 h3).IsBound m C :=
    let ⟨C, hC⟩ := hP.exists_isBound m
    ⟨_, isBound_rescale ht h1 h2 h3 hP hB hC⟩
  exact
    { isSmoothFamily := fun hA h => (hP.isSmoothFamily hA h).const_smul c
      exists_iteratedDeriv_le := fun m =>
        let ⟨C, hC⟩ := h m
        ⟨C, fun _ _ x hA ha => hC.iteratedDeriv_le x hA ha⟩
      exists_gradient_iteratedDeriv_le := fun m =>
        let ⟨C, hC⟩ := h m
        ⟨C, fun _ _ s x hA ha => hC.gradient_iteratedDeriv_le s x hA ha⟩
      exists_majorant_le :=
        let ⟨C, hC⟩ := h 0
        ⟨C, fun _ p ha => hC.majorant_le p ha⟩ }

end SliceField

namespace SliceTerm

/-- **Multiples by small numbers** have small constants. -/
theorem exists_rescale {Q : SliceTerm F} (hQ : Q.IsSmoothTerm) {c : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (h1 : ‖c‖₊ ≤ t) (h2 : ‖c‖₊ ≤ t ^ 2) (h3 : ‖c‖₊ ≤ t ^ 3) :
    ∃ W : SliceTerm F, W.IsSmoothTerm ∧
      (∀ m B C, Q.IsBound 0 B → Q.IsBound m C →
        W.IsBound m (t * B + ‖c‖₊ * C * (1 + t⁻¹) ^ (m + 2))) ∧
      (∀ K : Set N, DependsOn Q.majorant.toFun K → DependsOn W.majorant.toFun K) ∧
      W.function = c • Q.function ∧ W.toFun = c • Q.toFun ∧ W.deriv = c • Q.deriv := by
  refine ⟨{ Q.toSliceField.rescale c ht h1 h2 h3 with
      function := c • Q.function
      abs_function_le := fun {A} hA => ?_
      function_gaugeTransform := fun hA hu => congrArg (c * ·) (Q.function_gaugeTransform hA hu)
      hasDerivAt_function := fun {A} s hA => ?_ },
    SliceField.isSmoothTerm_rescale ht h1 h2 h3 hQ,
    fun m B C hB hC => SliceField.isBound_rescale ht h1 h2 h3 hQ hB hC,
    fun K hK f g hfg => funext fun x => congrArg ((t : ℝ≥0∞) * ·) (congrFun (hK hfg) x),
    rfl, rfl, rfl⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul (NNReal.coe_le_coe.2 h1) (Q.abs_function_le hA) (abs_nonneg _) t.coe_nonneg
  · have h := (Q.hasDerivAt_function s hA).const_mul c
    rw [← integral_const_mul] at h
    simp only [← real_inner_smul_left] at h
    exact h

end SliceTerm

end FurtherProofs.Orbifold
