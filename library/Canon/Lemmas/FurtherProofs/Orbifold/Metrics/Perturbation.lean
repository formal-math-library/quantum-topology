/-
A perturbation of the equation of anti-self-duality over an orbifold for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Perturbation

/-!
# Perturbations over an orbifold for another metric

Let a Riemannian metric on an orbifold be changed on a compact set.  Then a perturbation of the
equation of anti-self-duality for the old metric is one for the new metric, too.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.stretch`: the perturbation for the new metric.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.Stretch.exists_enorm_components_le`: the size of the
  components of one-forms.
* `FurtherProofs.Orbifold.Perturbation.stretch_toFun`: the term is the same.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {G : T.Stretch}

namespace MetricFrame.Stretch

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]

variable {n : ℕ} {T : MetricFrame I X n} (G : T.Stretch) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (a b : X → PiLp 2 fun _ : Fin n => V)

/-- The components of a sum of one-forms. -/
theorem components_add : G.components (a + b) = G.components a + G.components b := by
  funext x
  ext i : 1
  simp [components_apply, Finset.sum_add_distrib]

/-- The components of a multiple of a one-form. -/
theorem components_smul (c : ℝ) : G.components (c • a) = c • G.components a := by
  funext x
  ext i : 1
  simp [components_apply, Finset.smul_sum, smul_comm c]

/-- Where the metrics agree the components are the same. -/
theorem components_of_eq_one {x : X} (h : G.toFun x = 1) : G.components a x = a x := by
  ext i : 1
  rw [components_apply, h]
  simp [Matrix.one_apply]

/-- **The size of the components** for metrics which are equal off a compact set. -/
theorem exists_enorm_components_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set X} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C : ℝ≥0, ∀ (a : X → PiLp 2 fun _ : Fin n => V) (x : X), ‖G.components a x‖ₑ ≤ C * ‖a x‖ₑ := by
  obtain ⟨B, hB⟩ := G.exists_abs_le hK
  refine ⟨1 + (√n * (n * |B|)).toNNReal, fun a x => ?_⟩
  by_cases hx : x ∈ K
  · rw [← G.componentMap_apply]
    refine ((G.componentMap V x).le_opENorm (a x)).trans (mul_le_mul_left ?_ _)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (G.norm_componentMap_le (abs_nonneg B) fun i j =>
      (hB x hx i j).trans (le_abs_self B))).trans (ENNReal.coe_le_coe.2 le_add_self)
  · rw [G.components_of_eq_one a (h x hx)]
    exact le_mul_of_one_le_left zero_le (ENNReal.coe_le_coe.2 le_self_add)

end MetricFrame.Stretch

/-- The estimates for another metric. -/
private structure IsComparison (F : QuaternionBundle T) (G : T.Stretch) (c κ : ℝ≥0) : Prop where
  one_le : 1 ≤ c
  eq : 2 * (c * c) = κ
  enorm_components_le (a : X → FormSpace) (x : X) : ‖G.components a x‖ₑ ≤ c * ‖a x‖ₑ
  enorm_inv_le (a : X → FormSpace) (x : X) : ‖G.inv.components a x‖ₑ ≤ c * ‖a x‖ₑ
  enorm_gradient_le {b : X → FormSpace} (x : X) : F.values.IsSmooth b →
    ‖(F.stretch G).values.gradient b x‖ₑ ≤ c * (‖b x‖ₑ + ‖F.values.gradient b x‖ₑ)
  orderSize_one_le {a : X → FormSpace} (x : X) : (F.stretch G).forms.IsSmooth a →
    F.forms.orderSize 1 (G.inv.components a) x ≤ c * (F.stretch G).forms.orderSize 1 a x
  orderSize_values_le (m : ℕ) : ∃ C : ℝ≥0, ∀ b, F.values.IsSmooth b → ∀ x,
    (F.stretch G).values.orderSize m b x ≤ C * F.values.orderSize m b x
  orderSize_forms_le (m : ℕ) : ∃ C : ℝ≥0, ∀ a, (F.stretch G).forms.IsSmooth a → ∀ x,
    F.forms.orderSize m (G.inv.components a) x ≤ C * (F.stretch G).forms.orderSize m a x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- The constants for another metric. -/
private theorem exists_isComparison (F : QuaternionBundle T) [T2Space X] {K : Set X}
    (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) : ∃ c κ, IsComparison F G c κ := by
  have hD := fun m => F.toMetricBundle.exists_orderSize_values_le hK h m
  have hC (m) : ∃ C : ℝ≥0, ∀ a, (F.stretch G).forms.IsSmooth a → ∀ x,
      F.forms.orderSize m (G.inv.components a) x ≤ C * (F.stretch G).forms.orderSize m a x := by
    obtain ⟨C, hC⟩ := F.toMetricBundle.exists_orderSize_le_components hK h m
    refine ⟨C, fun a ha x => ?_⟩
    have h1 := hC (G.inv.components a) ((F.isSmooth_components G).1
      (by rwa [G.components_components_inv])) x
    rwa [G.components_components_inv] at h1
  obtain ⟨B, hB⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h
  obtain ⟨B', hB'⟩ := G.inv.exists_enorm_components_le ℍ[ℝ] hK fun x hx => by
    show (G.toFun x)⁻¹ = 1
    rw [h x hx, inv_one]
  obtain ⟨C, hC1⟩ := hC 1
  obtain ⟨D, hD1⟩ := hD 1
  obtain ⟨c, hc, hc1, hc2, hc3, hc4⟩ : ∃ c : ℝ≥0, 1 ≤ c ∧ B ≤ c ∧ B' ≤ c ∧ C ≤ c ∧ D ≤ c :=
    ⟨max 1 (max (max B B') (max C D)), by simp⟩
  exact ⟨c, _, {
    one_le := hc
    eq := rfl
    enorm_components_le := fun a x => (hB a x).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 hc1) _)
    enorm_inv_le := fun a x => (hB' a x).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hc2) _)
    enorm_gradient_le := fun x hb => le_add_self.trans
      ((hD1 _ hb x).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hc4) _))
    orderSize_one_le := fun x ha => (hC1 _ ha x).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 hc3) _)
    orderSize_values_le := hD
    orderSize_forms_le := hC }⟩

omit [I.Boundaryless] in
/-- Averages of functions which are bounded by multiples of others. -/
private theorem majorant_le_mul (J : Majorant T.volume) {u v : X → ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ y, u y ≤ C * v y) (hv : Measurable v) (x : X) : J.toFun u x ≤ C * J.toFun v x :=
  (J.mono h x).trans_eq (congrFun (J.smul C hv) x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- Connections for the first metric. -/
private theorem isConnection_inv {A : X → FormSpace} (hA : (F.stretch G).IsConnection A) :
    F.IsConnection (G.inv.components A) :=
  (F.isConnection_components G).1 (by rwa [G.components_components_inv])

namespace IsComparison

variable {P : Perturbation F} {c κ : ℝ≥0} {A B a : X → FormSpace} (h : IsComparison F G c κ) (x : X)
include h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
private theorem mul_le : (c : ℝ≥0∞) * c ≤ κ := by
  rw [← h.eq]
  push_cast
  rw [two_mul]
  exact le_self_add

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
private theorem le : (c : ℝ≥0∞) ≤ κ :=
  (le_mul_of_one_le_left' (by exact_mod_cast h.one_le)).trans h.mul_le

/-- The averages of a one-form. -/
private theorem majorant_enorm_le (ha : StronglyMeasurable a) :
    P.majorant.toFun (fun y => ‖G.inv.components a y‖ₑ) x ≤
      c * P.majorant.toFun (fun y => ‖a y‖ₑ) x :=
  majorant_le_mul _ (h.enorm_inv_le a) ha.enorm x

/-- The averages of a one-form with its derivatives. -/
private theorem majorant_orderSize_le (ha : (F.stretch G).IsConnection a) :
    P.majorant.toFun (F.forms.orderSize 1 (G.inv.components a)) x ≤
      c * P.majorant.toFun ((F.stretch G).forms.orderSize 1 a) x :=
  majorant_le_mul _ (fun y => h.orderSize_one_le y ha.1)
    (MetricBundle.measurable_orderSize 1 ha.1) x

/-- The averages of a one-form with the greater constant. -/
private theorem majorant_le (ha : StronglyMeasurable a) :
    P.majorant.toFun (fun y => ‖G.inv.components a y‖ₑ) x ≤
      κ * P.majorant.toFun (fun y => ‖a y‖ₑ) x :=
  (h.majorant_enorm_le x ha).trans (mul_le_mul_left h.le _)

/-- The gradient of a term. -/
private theorem gradient_le (hA : (F.stretch G).IsConnection A) :
    ‖(F.stretch G).values.gradient (P.toFun (G.inv.components A)) x‖ₑ ≤
      2 * c * P.bound + κ * P.majorant.toFun ((F.stretch G).forms.orderSize 1 A) x := by
  have hA' := isConnection_inv hA
  refine (h.enorm_gradient_le x (P.isSmooth hA')).trans ((mul_le_mul_right (add_le_add
    (P.enorm_le x hA') ((P.enorm_gradient_le x hA').trans (add_le_add le_rfl
      (h.majorant_orderSize_le x hA)))) _).trans ?_)
  rw [← add_assoc, ← two_mul, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (c : ℝ≥0∞) 2]
  exact add_le_add le_rfl (mul_le_mul_left h.mul_le _)

/-- The gradient of the derivative. -/
private theorem gradient_deriv_le (hA : (F.stretch G).IsConnection A)
    (ha : (F.stretch G).IsConnection a) : ‖(F.stretch G).values.gradient
      (P.deriv (G.inv.components A) (G.inv.components a)) x‖ₑ ≤
        κ * P.majorant.toFun ((F.stretch G).forms.orderSize 1 a) x +
          κ * P.majorant.toFun ((F.stretch G).forms.orderSize 1 A) x *
            (κ * P.majorant.toFun (fun y => ‖a y‖ₑ) x) := by
  have hA' := isConnection_inv hA
  have ha' := isConnection_inv ha
  have h1 := h.majorant_enorm_le (P := P) x ha.1.stronglyMeasurable
  have h2 : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≤
      P.majorant.toFun ((F.stretch G).forms.orderSize 1 a) x :=
    P.majorant.mono (fun y => le_self_add) x
  refine (h.enorm_gradient_le x (P.isSmooth_deriv hA' ha')).trans ((mul_le_mul_right (add_le_add
    ((P.enorm_deriv_le x hA' ha').trans (h1.trans (mul_le_mul_right h2 _)))
    ((P.enorm_gradient_deriv_le x hA' ha').trans (add_le_add
      (h.majorant_orderSize_le x ha)
      (mul_le_mul' (h.majorant_orderSize_le x hA) h1)))) _).trans ?_)
  rw [← add_assoc, ← two_mul, mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← h.eq]
    push_cast
    ring
  · calc _ = c * c * P.majorant.toFun ((F.stretch G).forms.orderSize 1 A) x *
          (c * P.majorant.toFun (fun y => ‖a y‖ₑ) x) := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul_left h.mul_le _) (mul_le_mul_left h.le _)

/-- The error of a section which intertwines two connections. -/
private theorem mul_sub_le {f : X → ℍ[ℝ]} (hA : (F.stretch G).IsConnection A)
    (hB : (F.stretch G).IsConnection B) (hf : (F.stretch G).IsSmooth f) :
    ‖WithLp.toLp 2 fun i => f x * P.toFun (G.inv.components B) x i -
        P.toFun (G.inv.components A) x i * f x‖ₑ ≤
      κ * P.majorant.toFun (fun y => ‖WithLp.toLp 2 fun i =>
        (F.stretch G).deriv i f y + A y i * f y - f y * B y i‖ₑ) x := by
  refine (P.enorm_mul_sub_le x (isConnection_inv hA) (isConnection_inv hB) hf).trans ?_
  have h1 : (fun y => WithLp.toLp 2 fun i => F.deriv i f y + G.inv.components A y i * f y -
      f y * G.inv.components B y i) = G.inv.components fun y => WithLp.toLp 2 fun i =>
        (F.stretch G).deriv i f y + A y i * f y - f y * B y i := by
    funext y
    ext i : 1
    have h2 : ∑ j, G.inv.toFun y i j • (F.stretch G).deriv j f y = F.deriv i f y := by
      have h3 := congrFun (G.components_inv (F.gradient f)) y
      rw [← F.gradient_stretch G] at h3
      exact congrArg (fun a : FormSpace => a i) h3
    simp only [G.inv.components_apply, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, h2, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have h2 (y : X) := congrArg (‖·‖ₑ) (congrFun h1 y)
  simp only at h2
  simp only [h2]
  refine h.majorant_le x ?_
  have hm {u : X → FormSpace} (hu : StronglyMeasurable u) (i) : StronglyMeasurable fun y => u y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_stronglyMeasurable hu
  have hf' := hf.stronglyMeasurable
  borelize ℍ[ℝ]
  have h3 : Measurable fun y (i : Fin 4) => (F.stretch G).deriv i f y + A y i * f y - f y * B y i :=
    measurable_pi_lambda _ fun i => (((hf.stronglyMeasurable_deriv i).add
      ((hm hA.1.stronglyMeasurable i).mul hf')).sub
        (hf'.mul (hm hB.1.stronglyMeasurable i))).measurable
  exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable h3.stronglyMeasurable

omit x in
/-- The averages of the derivatives with one constant for all orders. -/
private theorem exists_le (m : ℕ) : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ i ≤ m, ∀ (a : X → FormSpace) (x : X)
    (r : ℝ≥0), (F.stretch G).IsConnection a →
      κ * P.majorant.toFun ((F.stretch G).forms.orderSize i a) x ≤ r →
        P.majorant.toFun (F.forms.orderSize i (G.inv.components a)) x ≤ (C * r : ℝ≥0) := by
  choose C hC using h.orderSize_forms_le
  have h0 : (1 : ℝ≥0∞) ≤ κ := (show (1 : ℝ≥0∞) ≤ c by exact_mod_cast h.one_le).trans h.le
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), C i, le_self_add, fun i hi a x r ha hr => ?_⟩
  refine (majorant_le_mul _ (hC i a ha.1) (MetricBundle.measurable_orderSize i ha.1) x).trans ?_
  rw [ENNReal.coe_mul]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_left (Finset.single_le_sum (f := C)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))) ?_
  exact (le_mul_of_one_le_left' h0).trans hr

omit x in
/-- The sizes of a term. -/
private theorem exists_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : X → FormSpace) (x : X) (R : ℝ≥0),
    (F.stretch G).IsConnection A → 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m →
      κ * P.majorant.toFun ((F.stretch G).forms.orderSize i A) x ≤ R ^ i) →
        (F.stretch G).values.orderSize m (P.toFun (G.inv.components A)) x ≤ C * R ^ m := by
  obtain ⟨C, hC⟩ := P.orderSize_le m
  obtain ⟨D, hD⟩ := h.orderSize_values_le m
  obtain ⟨Q, hQ, hQ'⟩ := h.exists_le m
  refine ⟨D * (C * Q ^ m), fun A x R hA hR hx =>
    (hD _ (P.isSmooth (isConnection_inv hA)) x).trans ?_⟩
  refine (mul_le_mul_right (hC _ x (Q * R) (isConnection_inv hA) (one_le_mul hQ hR)
    fun i h1 h2 => ?_) _).trans (le_of_eq ?_)
  · refine (hQ' i h2 A x (R ^ i) hA (by exact_mod_cast hx i h1 h2)).trans ?_
    rw [← ENNReal.coe_pow, mul_pow]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_self_pow₀ hQ (by lia)) _)
  · push_cast
    ring

omit x in
/-- The sizes of the derivative. -/
private theorem exists_orderSize_deriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : X → FormSpace) (x : X)
    (R B : ℝ≥0), (F.stretch G).IsConnection A → (F.stretch G).IsConnection a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m →
      κ * P.majorant.toFun ((F.stretch G).forms.orderSize i A) x ≤ R ^ i) →
    (∀ i ≤ m, κ * P.majorant.toFun ((F.stretch G).forms.orderSize i a) x ≤ B * R ^ i) →
      (F.stretch G).values.orderSize m (P.deriv (G.inv.components A) (G.inv.components a)) x ≤
        C * B * R ^ m := by
  obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
  obtain ⟨D, hD⟩ := h.orderSize_values_le m
  obtain ⟨Q, hQ, hQ'⟩ := h.exists_le m
  refine ⟨D * (C * Q * Q ^ m), fun A a x R B hA ha hR hx hx' => (hD _
    (P.isSmooth_deriv (isConnection_inv hA) (isConnection_inv ha)) x).trans ?_⟩
  refine (mul_le_mul_right (hC _ _ x (Q * R) (Q * B) (isConnection_inv hA) (isConnection_inv ha)
    (one_le_mul hQ hR) (fun i h1 h2 => ?_) fun i h1 => ?_) _).trans (le_of_eq ?_)
  · refine (hQ' i h2 A x (R ^ i) hA (by exact_mod_cast hx i h1 h2)).trans ?_
    rw [← ENNReal.coe_pow, mul_pow]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_self_pow₀ hQ (by lia)) _)
  · refine (hQ' i h1 a x (B * R ^ i) ha (by exact_mod_cast hx' i h1)).trans ?_
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, mul_pow, ← mul_assoc]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_right (le_mul_of_one_le_left' (one_le_pow₀ hQ)) _)
  · push_cast
    ring

end IsComparison

/-- The perturbation for the other metric. -/
private def IsComparison.perturbation {c κ : ℝ≥0} (h : IsComparison F G c κ)
    (P : Perturbation F) {v : ℝ≥0} (hv : 1 ≤ v)
    (hν : (T.stretch G).volume ≤ (v : ℝ≥0∞) • T.volume)
    (hμ : T.volume ≤ (v : ℝ≥0∞) • (T.stretch G).volume) : Perturbation (F.stretch G) where
  toFun A := P.toFun (G.inv.components A)
  deriv A a := P.deriv (G.inv.components A) (G.inv.components a)
  majorant := κ • P.majorant.change hν hμ hv hv
  bound := 2 * c * P.bound + κ * c * (v * (P.bound * (c * v)))
  support := P.support
  isSmooth hA := P.isSmooth (isConnection_inv hA)
  apply_zero x hA := P.apply_zero x (isConnection_inv hA)
  re_eq_zero x i hA := P.re_eq_zero x i (isConnection_inv hA)
  eq_zero hx := P.eq_zero hx
  enorm_mul_sub_le x hA hB hf := h.mul_sub_le x hA hB hf
  enorm_le x hA := by
    refine (P.enorm_le x (isConnection_inv hA)).trans (ENNReal.coe_le_coe.2 ?_)
    refine le_trans ?_ le_self_add
    exact le_mul_of_one_le_left' (by simpa using mul_le_mul' one_le_two h.one_le)
  enorm_gradient_le x hA := by
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
    exact (h.gradient_le x hA).trans (add_le_add le_self_add le_rfl)
  isSmooth_deriv hA ha := P.isSmooth_deriv (isConnection_inv hA) (isConnection_inv ha)
  deriv_add hA ha hb := by
    rw [G.inv.components_add, P.deriv_add (isConnection_inv hA) (isConnection_inv ha)
      (isConnection_inv hb)]
  deriv_smul r hA ha := by
    rw [G.inv.components_smul, P.deriv_smul r (isConnection_inv hA) (isConnection_inv ha)]
  enorm_deriv_le x hA ha := (P.enorm_deriv_le x (isConnection_inv hA) (isConnection_inv ha)).trans
    (h.majorant_le x ha.1.stronglyMeasurable)
  enorm_sub_le x hA ha := by
    rw [G.inv.components_add]
    exact (P.enorm_sub_le x (isConnection_inv hA) (isConnection_inv ha)).trans
      (pow_le_pow_left' (h.majorant_le x ha.1.stronglyMeasurable) 2)
  enorm_deriv_sub_le x hA ha hb := by
    rw [G.inv.components_add]
    exact (P.enorm_deriv_sub_le x (isConnection_inv hA) (isConnection_inv ha)
      (isConnection_inv hb)).trans (mul_le_mul' (h.majorant_le x hb.1.stronglyMeasurable)
        (h.majorant_le x ha.1.stronglyMeasurable))
  enorm_gradient_deriv_le x hA ha := h.gradient_deriv_le x hA ha
  enorm_secondDifference_le x hA ha hb hc := by
    simp only [G.inv.components_add]
    exact (P.enorm_secondDifference_le x (isConnection_inv hA) (isConnection_inv ha)
      (isConnection_inv hb) (isConnection_inv hc)).trans (mul_le_mul' (mul_le_mul'
        (h.majorant_le x hb.1.stronglyMeasurable) (h.majorant_le x hc.1.stronglyMeasurable))
          (h.majorant_le x ha.1.stronglyMeasurable))
  exists_isCompact hK := by
    obtain ⟨L, hL, h⟩ := P.exists_isCompact hK
    refine ⟨L, hL, fun g g' hg x hx => ?_⟩
    show (κ : ℝ≥0∞) * P.majorant.toFun g x = κ * P.majorant.toFun g' x
    rw [h g g' hg hx]
  eLpNorm_six_le {a} ha := by
    have ha' := isConnection_inv ha
    have h1 (x : X) : ‖P.majorant.toFun (fun y => ‖a y‖ₑ) x‖ₑ ≤
        c * ‖P.majorant.toFun (fun y => ‖G.inv.components a y‖ₑ) x‖ₑ := by
      refine majorant_le_mul _ (fun y => ?_) ha'.1.stronglyMeasurable.enorm x
      simpa only [G.components_components_inv] using h.enorm_components_le (G.inv.components a) y
    have h2 : eLpNorm (F.forms.orderSize 1 (G.inv.components a)) 2 T.volume ≤
        c * (v * eLpNorm ((F.stretch G).forms.orderSize 1 a) 2 (T.stretch G).volume) := by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := c)
        (g := (F.stretch G).forms.orderSize 1 a) (ae_of_all _ fun x =>
          h.orderSize_one_le x ha.1) 2).trans ?_
      rw [ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hμ hv (by norm_num) _) _
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := κ * c)
      (g := P.majorant.toFun fun y => ‖G.inv.components a y‖ₑ) (ae_of_all _ fun x => ?_) 6).trans ?_
    · rw [ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_right (h1 x) _
    rw [ENNReal.smul_def, smul_eq_mul]
    refine (mul_le_mul_right ((PropertyP.eLpNorm_le_mul_of_le_smul hν hv (by norm_num) _).trans
      (mul_le_mul_right ((P.eLpNorm_six_le ha').trans (mul_le_mul_right h2 _)) _)) _).trans ?_
    push_cast
    rw [add_mul]
    exact (le_of_eq (by ring)).trans le_add_self
  orderSize_le m := h.exists_orderSize_le (P := P) m
  orderSize_deriv_le m := h.exists_orderSize_deriv_le (P := P) m

namespace Perturbation

variable [T2Space X] (P : Perturbation F) {K : Set X} (hK : IsCompact K)
  (h : ∀ x ∉ K, G.toFun x = 1)

/-- **A perturbation for another metric** which is the same off a compact set. -/
def stretch : Perturbation (F.stretch G) :=
  (exists_isComparison F hK h).choose_spec.choose_spec.perturbation P
    (G.exists_volume_le hK h).choose_spec.1 (G.exists_volume_le hK h).choose_spec.2.1
      (G.exists_volume_le hK h).choose_spec.2.2

/-- The term is the same. -/
theorem stretch_toFun (A : X → FormSpace) :
    (P.stretch hK h).toFun (G.components A) = P.toFun A :=
  congrArg P.toFun (G.components_inv A)

/-- The derivative is the same. -/
theorem stretch_deriv (A a : X → FormSpace) :
    (P.stretch hK h).deriv (G.components A) (G.components a) = P.deriv A a :=
  congrArg₂ P.deriv (G.components_inv A) (G.components_inv a)

/-- The terms vanish outside the same set. -/
theorem stretch_support : (P.stretch hK h).support = P.support := rfl

variable {P} in
/-- The terms depend on the connection on the same set. -/
theorem HasCompactDomain.stretch (hP : P.HasCompactDomain) : (P.stretch hK h).HasCompactDomain := by
  obtain ⟨L, hL, h'⟩ := hP
  exact ⟨L, hL, fun f g hfg => funext fun x => congrArg
    ((exists_isComparison F hK h).choose_spec.choose * · : ℝ≥0∞ → ℝ≥0∞) (congrFun (h' f g hfg) x)⟩

end Perturbation

end FurtherProofs.Orbifold
