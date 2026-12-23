/-
Sums and multiples of terms of the equation of critical points.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# Sums of terms

The sum of two gradients of invariant functions of the connections on a closed manifold is the
gradient of the sum of the functions, and so for multiples.

## Main definitions

* The instances `Zero`, `Add` and `SMul ℝ` on `FurtherProofs.PropertyP.SliceTerm he q`, and
  `FurtherProofs.PropertyP.SliceTerm.sum`: the sum of finitely many terms.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

theorem IsConnectionPath.zero {ι : Type*} :
    IsConnectionPath I q fun _ => (0 : ι → N → ℍ[ℝ]) :=
  ⟨fun _ _ => ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩, fun _ => contMDiff_const⟩

theorem IsConnectionPath.add {ι : Type*} {A B : ℝ → ι → N → ℍ[ℝ]} (hA : IsConnectionPath I q A)
    (hB : IsConnectionPath I q B) : IsConnectionPath I q fun t => A t + B t :=
  ⟨fun t i => ⟨(hA.isConnection t i).1.add (hB.isConnection t i).1, fun x => by
      simp [(hA.isConnection t i).2.1 x, (hB.isConnection t i).2.1 x],
    (hA.isConnection t i).2.2.add (hB.isConnection t i).2.2⟩,
    fun i => (hA.contMDiff i).add (hB.contMDiff i)⟩

theorem IsConnectionPath.smul {ι : Type*} (c : ℝ) {A : ℝ → ι → N → ℍ[ℝ]}
    (hA : IsConnectionPath I q A) : IsConnectionPath I q fun t => c • A t :=
  ⟨fun t i => ⟨(c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hA.isConnection t i).1,
      fun x => by simp [(hA.isConnection t i).2.1 x], fun g x => by
        simp [(hA.isConnection t i).2.2 g x]⟩,
    fun i => (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hA.contMDiff i)⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [IsManifold I ∞ N] {e : Fin 3 → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

namespace SliceTerm

/-- The term zero. -/
instance : Zero (SliceTerm he q) where
  zero :=
    { toFun := fun _ => 0
      deriv := fun _ _ => 0
      majorant := 0
      bound := 0
      isConnectionPath := fun _ => .zero
      isConnectionPath_deriv := fun _ _ => .zero
      hasDerivAt := fun t _ _ _ => hasDerivAt_const t _
      deriv_add := fun _ _ _ => (add_zero 0).symm
      deriv_smul := fun c _ _ => (smul_zero c).symm
      formSize_le := fun _ _ => by simp [formSize]
      formSize_deriv_le := fun _ _ _ => by simp [formSize]
      formSize_deriv_sub_le := fun _ _ _ _ => by simp [formSize]
      formSize_mul_sub_le := fun _ _ _ _ _ => by simp [formSize]
      integral_inner_deriv := fun _ _ _ => by simp
      covDivergence_eq_zero := fun x _ => by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h : frameDeriv e i ((0 : Fin 3 → N → ℍ[ℝ]) i) x = 0 :=
          frameDeriv_fun_const e i (0 : ℍ[ℝ]) x
        rw [h]
        simp [Ring.lie_def] }

variable [CompactSpace N]

theorem integrable_inner_deriv (P : SliceTerm he q) {A a b : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) (ha : IsConnection I q a) (hb : IsConnection I q b) :
    Integrable (fun x => ∑ i, ⟪P.deriv A a i x, b i x⟫) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (continuous_finsetSum _ fun i _ => (P.isConnection_deriv hA ha i).1.continuous.inner
    (hb i).1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace N] [BorelSpace N] in
private theorem covDivergence_add (A : Fin 3 → N → ℍ[ℝ]) {a b : Fin 3 → N → ℍ[ℝ]}
    (ha : IsConnection I q a) (hb : IsConnection I q b) (x : N) :
    covDivergence he A (a + b) x = covDivergence he A a x + covDivergence he A b x := by
  rw [covDivergence, covDivergence, covDivergence, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : frameDeriv e i ((a + b) i) x = frameDeriv e i (a i) x + frameDeriv e i (b i) x :=
    frameDeriv_fun_add e i ((ha i).1.mdifferentiable (by simp) x)
      ((hb i).1.mdifferentiable (by simp) x)
  rw [h, Pi.add_apply, Pi.add_apply, smul_add, Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

omit [CompactSpace N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace N] [BorelSpace N] in
private theorem covDivergence_smul (A : Fin 3 → N → ℍ[ℝ]) (c : ℝ) {a : Fin 3 → N → ℍ[ℝ]}
    (ha : IsConnection I q a) (x : N) :
    covDivergence he A (c • a) x = c • covDivergence he A a x := by
  rw [covDivergence, covDivergence, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : frameDeriv e i ((c • a) i) x = c • frameDeriv e i (a i) x :=
    frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((ha i).1.mdifferentiable (by simp) x)
  rw [h, Pi.smul_apply, Pi.smul_apply, Ring.lie_def, Ring.lie_def]
  simp only [smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_comm c]

/-- Sums of terms. -/
instance : Add (SliceTerm he q) where
  add P Q :=
    { toFun := fun A => P.toFun A + Q.toFun A
      deriv := fun A a => P.deriv A a + Q.deriv A a
      majorant := P.majorant + Q.majorant
      bound := P.bound + Q.bound
      isConnectionPath := fun hA => (P.isConnectionPath hA).add (Q.isConnectionPath hA)
      isConnectionPath_deriv := fun hA ha =>
        (P.isConnectionPath_deriv hA ha).add (Q.isConnectionPath_deriv hA ha)
      hasDerivAt := fun t i x hA => (P.hasDerivAt t i x hA).add (Q.hasDerivAt t i x hA)
      deriv_add := fun hA ha hb => by
        rw [P.deriv_add hA ha hb, Q.deriv_add hA ha hb, add_add_add_comm]
      deriv_smul := fun c hA ha => by
        rw [P.deriv_smul c hA ha, Q.deriv_smul c hA ha, smul_add]
      formSize_le := fun x hA => (formSize_add_le _ _ x).trans
        ((add_le_add (P.formSize_le x hA) (Q.formSize_le x hA)).trans_eq
          (ENNReal.coe_add _ _).symm)
      formSize_deriv_le := fun x hA ha => (formSize_add_le _ _ x).trans
        (add_le_add (P.formSize_deriv_le x hA ha) (Q.formSize_deriv_le x hA ha))
      formSize_deriv_sub_le := fun {A a b} x hA ha hb => by
        rw [add_sub_add_comm]
        refine (formSize_add_le _ _ x).trans ((add_le_add (P.formSize_deriv_sub_le x hA ha hb)
          (Q.formSize_deriv_sub_le x hA ha hb)).trans ?_)
        rw [Majorant.add_toFun, Majorant.add_toFun, add_mul]
        exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      formSize_mul_sub_le := fun {A B f} x hA hB hf hft => by
        have h : (fun i y => f y * (P.toFun B + Q.toFun B) i y -
            (P.toFun A + Q.toFun A) i y * f y) =
              (fun i y => f y * P.toFun B i y - P.toFun A i y * f y) +
                fun i y => f y * Q.toFun B i y - Q.toFun A i y * f y :=
          funext fun i => funext fun y => by
            simp only [Pi.add_apply]
            noncomm_ring
        rw [h]
        exact (formSize_add_le _ _ x).trans (add_le_add (P.formSize_mul_sub_le x hA hB hf hft)
          (Q.formSize_mul_sub_le x hA hB hf hft))
      integral_inner_deriv := fun {A a b} hA ha hb => by
        have h1 := Q.integrable_inner_deriv hA hb ha
        have h2 := P.integrable_inner_deriv hA hb ha
        simp only [real_inner_comm _ (a _ _)]
        simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
        rw [integral_add (P.integrable_inner_deriv hA ha hb) (Q.integrable_inner_deriv hA ha hb),
          integral_add h2 h1, P.integral_inner_deriv hA ha hb, Q.integral_inner_deriv hA ha hb]
        simp only [real_inner_comm _ (a _ _)]
      covDivergence_eq_zero := fun {A} x hA => by
        rw [covDivergence_add A (P.isConnection hA) (Q.isConnection hA),
          P.covDivergence_eq_zero x hA, Q.covDivergence_eq_zero x hA, add_zero] }

/-- Multiples of terms. -/
instance : SMul ℝ (SliceTerm he q) where
  smul c P :=
    { toFun := fun A => c • P.toFun A
      deriv := fun A a => c • P.deriv A a
      majorant := (‖c‖₊ + 1) • P.majorant
      bound := ‖c‖₊ * P.bound
      isConnectionPath := fun hA => (P.isConnectionPath hA).smul c
      isConnectionPath_deriv := fun hA ha => (P.isConnectionPath_deriv hA ha).smul c
      hasDerivAt := fun t i x hA => (P.hasDerivAt t i x hA).const_smul c
      deriv_add := fun hA ha hb => by rw [P.deriv_add hA ha hb, smul_add]
      deriv_smul := fun r hA ha => by rw [P.deriv_smul r hA ha, smul_comm]
      formSize_le := fun x hA => by
        rw [formSize_smul, ENNReal.coe_mul]
        exact mul_le_mul_right (P.formSize_le x hA) _
      formSize_deriv_le := fun x hA ha => by
        rw [formSize_smul, Majorant.smul_toFun, ENNReal.coe_add]
        exact mul_le_mul' le_self_add (P.formSize_deriv_le x hA ha)
      formSize_deriv_sub_le := fun {A a b} x hA ha hb => by
        rw [← smul_sub, formSize_smul, Majorant.smul_toFun, Majorant.smul_toFun, ENNReal.coe_add]
        refine (mul_le_mul_right (P.formSize_deriv_sub_le x hA ha hb) _).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul' (mul_le_mul' le_self_add le_rfl)
          ((one_mul _).symm.trans_le (mul_le_mul' le_add_self le_rfl))
      formSize_mul_sub_le := fun {A B f} x hA hB hf hft => by
        have h : (fun i y => f y * (c • P.toFun B) i y - (c • P.toFun A) i y * f y) =
            c • fun i y => f y * P.toFun B i y - P.toFun A i y * f y :=
          funext fun i => funext fun y => by
            simp only [Pi.smul_apply, smul_sub, mul_smul_comm, smul_mul_assoc]
        rw [h, formSize_smul, Majorant.smul_toFun, ENNReal.coe_add]
        exact mul_le_mul' le_self_add (P.formSize_mul_sub_le x hA hB hf hft)
      integral_inner_deriv := fun {A a b} hA ha hb => by
        simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum]
        rw [integral_const_mul, integral_const_mul, P.integral_inner_deriv hA ha hb]
      covDivergence_eq_zero := fun {A} x hA => by
        rw [covDivergence_smul A c (P.isConnection hA), P.covDivergence_eq_zero x hA, smul_zero] }

theorem add_toFun (P Q : SliceTerm he q) (A : Fin 3 → N → ℍ[ℝ]) :
    (P + Q).toFun A = P.toFun A + Q.toFun A := rfl

theorem add_deriv (P Q : SliceTerm he q) (A a : Fin 3 → N → ℍ[ℝ]) :
    (P + Q).deriv A a = P.deriv A a + Q.deriv A a := rfl

omit [CompactSpace N] in
theorem smul_toFun (c : ℝ) (P : SliceTerm he q) (A : Fin 3 → N → ℍ[ℝ]) :
    (c • P).toFun A = c • P.toFun A := rfl

omit [CompactSpace N] in
theorem smul_deriv (c : ℝ) (P : SliceTerm he q) (A a : Fin 3 → N → ℍ[ℝ]) :
    (c • P).deriv A a = c • P.deriv A a := rfl

/-- The sum of finitely many terms. -/
def sum {κ : Type*} (s : Finset κ) (P : κ → SliceTerm he q) : SliceTerm he q :=
  (s.toList.map P).sum

theorem sum_toFun {κ : Type*} (s : Finset κ) (P : κ → SliceTerm he q) (A : Fin 3 → N → ℍ[ℝ]) :
    (sum s P).toFun A = ∑ k ∈ s, (P k).toFun A := by
  have h : ∀ l : List κ, (l.map P).sum.toFun A = (l.map fun k => (P k).toFun A).sum := fun l => by
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.map_cons, List.sum_cons, add_toFun, ih, List.map_cons, List.sum_cons]
  rw [sum, h, Finset.sum_map_toList]

theorem sum_deriv {κ : Type*} (s : Finset κ) (P : κ → SliceTerm he q) (A a : Fin 3 → N → ℍ[ℝ]) :
    (sum s P).deriv A a = ∑ k ∈ s, (P k).deriv A a := by
  have h : ∀ l : List κ, (l.map P).sum.deriv A a = (l.map fun k => (P k).deriv A a).sum :=
    fun l => by
      induction l with
      | nil => rfl
      | cons k l ih =>
        rw [List.map_cons, List.sum_cons, add_deriv, ih, List.map_cons, List.sum_cons]
  rw [sum, h, Finset.sum_map_toList]

end SliceTerm

end FurtherProofs.PropertyP
