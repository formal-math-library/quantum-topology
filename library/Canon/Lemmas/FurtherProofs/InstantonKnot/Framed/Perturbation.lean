/-
Perturbations of the equation of anti-self-duality on a four-manifold with a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Perturbations of the equation of anti-self-duality

A perturbation adds to the self-dual curvature of a connection `A` a term `P A` which depends on
the values of `A` along paths.  Such a term is bounded, and its variation at a point is bounded by
averages of the variation of `A`.  The averages are kept as one operator `J` on functions to
`[0, ∞]`, the majorant of the perturbation, which is bounded on all Lebesgue spaces; so every
estimate of the perturbation in a norm follows from a pointwise one.  That the term is equivariant
is also asked in the form of an estimate: a section `f` that intertwines two connections up to the
error `∇f + A f - f B` intertwines the terms up to the averages of the error.

The values are pairs of a section, which is zero, and a self-dual two-form.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation F`: a perturbation with its derivative, a majorant
  and the pointwise estimates.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.toFun_gaugeTransform`: the term at a gauge transform.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (FormSpace Majorant)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}

/-- A perturbation `P` of the equation `F⁺ = 0` on the connections of the bundle, with its
derivative and the estimates which the analysis uses. -/
structure Perturbation (F : QuaternionBundle T) where
  /-- The term added to the self-dual curvature. -/
  toFun : (M → FormSpace) → M → FormSpace
  /-- Its derivative at the first form in the direction of the second. -/
  deriv : (M → FormSpace) → (M → FormSpace) → M → FormSpace
  /-- The averages along the paths. -/
  majorant : Majorant T.volume
  /-- A bound of the term. -/
  bound : ℝ≥0
  /-- The set outside of which the term vanishes. -/
  support : Set M
  isSmooth {A : M → FormSpace} : F.IsConnection A → F.values.IsSmooth (toFun A)
  apply_zero {A : M → FormSpace} (x : M) : F.IsConnection A → toFun A x 0 = 0
  re_eq_zero {A : M → FormSpace} (x : M) (i : Fin 4) : F.IsConnection A → (toFun A x i).re = 0
  eq_zero {A : M → FormSpace} {x : M} : x ∉ support → toFun A x = 0
  enorm_mul_sub_le {A B : M → FormSpace} {f : M → ℍ[ℝ]} (x : M) :
    F.IsConnection A → F.IsConnection B → F.IsSmooth f →
      ‖WithLp.toLp 2 fun i => f x * toFun B x i - toFun A x i * f x‖ₑ ≤
        majorant.toFun (fun y => ‖WithLp.toLp 2 fun i =>
          F.deriv i f y + A y i * f y - f y * B y i‖ₑ) x
  enorm_le {A : M → FormSpace} (x : M) : F.IsConnection A → ‖toFun A x‖ₑ ≤ bound
  enorm_gradient_le {A : M → FormSpace} (x : M) : F.IsConnection A →
    ‖F.values.gradient (toFun A) x‖ₑ ≤ bound + majorant.toFun (F.forms.orderSize 1 A) x
  isSmooth_deriv {A a : M → FormSpace} : F.IsConnection A → F.IsConnection a →
    F.values.IsSmooth (deriv A a)
  deriv_add {A a b : M → FormSpace} : F.IsConnection A → F.IsConnection a → F.IsConnection b →
    deriv A (a + b) = deriv A a + deriv A b
  deriv_smul {A a : M → FormSpace} (c : ℝ) : F.IsConnection A → F.IsConnection a →
    deriv A (c • a) = c • deriv A a
  enorm_deriv_le {A a : M → FormSpace} (x : M) : F.IsConnection A → F.IsConnection a →
    ‖deriv A a x‖ₑ ≤ majorant.toFun (fun y => ‖a y‖ₑ) x
  enorm_sub_le {A a : M → FormSpace} (x : M) : F.IsConnection A → F.IsConnection a →
    ‖toFun (A + a) x - toFun A x - deriv A a x‖ₑ ≤ majorant.toFun (fun y => ‖a y‖ₑ) x ^ 2
  enorm_deriv_sub_le {A a b : M → FormSpace} (x : M) : F.IsConnection A → F.IsConnection a →
    F.IsConnection b → ‖deriv (A + b) a x - deriv A a x‖ₑ ≤
      majorant.toFun (fun y => ‖b y‖ₑ) x * majorant.toFun (fun y => ‖a y‖ₑ) x
  enorm_gradient_deriv_le {A a : M → FormSpace} (x : M) : F.IsConnection A → F.IsConnection a →
    ‖F.values.gradient (deriv A a) x‖ₑ ≤ majorant.toFun (F.forms.orderSize 1 a) x +
      majorant.toFun (F.forms.orderSize 1 A) x * majorant.toFun (fun y => ‖a y‖ₑ) x
  enorm_secondDifference_le {A a b c : M → FormSpace} (x : M) : F.IsConnection A →
    F.IsConnection a → F.IsConnection b → F.IsConnection c →
      ‖deriv (A + b + c) a x - deriv (A + b) a x - deriv (A + c) a x + deriv A a x‖ₑ ≤
        majorant.toFun (fun y => ‖b y‖ₑ) x * majorant.toFun (fun y => ‖c y‖ₑ) x *
          majorant.toFun (fun y => ‖a y‖ₑ) x
  exists_isCompact {K : Set M} : IsCompact K → ∃ L : Set M, IsCompact L ∧
    ∀ f h : M → ℝ≥0∞, EqOn f h L → EqOn (majorant.toFun f) (majorant.toFun h) K
  eLpNorm_six_le {a : M → FormSpace} : F.IsConnection a →
    eLpNorm (majorant.toFun fun y => ‖a y‖ₑ) 6 T.volume ≤
      bound * eLpNorm (F.forms.orderSize 1 a) 2 T.volume
  orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : M → FormSpace) (x : M) (R : ℝ≥0),
    F.IsConnection A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → majorant.toFun (F.forms.orderSize i A) x ≤ R ^ i) →
      F.values.orderSize m (toFun A) x ≤ C * R ^ m
  orderSize_deriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : M → FormSpace) (x : M) (R B : ℝ≥0),
    F.IsConnection A → F.IsConnection a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → majorant.toFun (F.forms.orderSize i A) x ≤ R ^ i) →
    (∀ i ≤ m, majorant.toFun (F.forms.orderSize i a) x ≤ B * R ^ i) →
      F.values.orderSize m (deriv A a) x ≤ C * B * R ^ m

namespace Perturbation

variable {F : QuaternionBundle T} (P : Perturbation F) {A a : M → FormSpace}

/-- The terms depend only on the connection on a compact set. -/
def HasCompactDomain : Prop :=
  ∃ L : Set M, IsCompact L ∧ ∀ f h : M → ℝ≥0∞, EqOn f h L →
    P.majorant.toFun f = P.majorant.toFun h

variable {P} in
/-- **The term at a gauge transform.** -/
theorem toFun_gaugeTransform [BoundarylessManifold I M] [T2Space M] {u : M → ℍ[ℝ]}
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (x : M) (i : Fin 4) :
    P.toFun (F.gaugeTransform u A) x i = (u x)⁻¹ * P.toFun A x i * u x := by
  have hu0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu
  have h1 := P.enorm_mul_sub_le x hA (hA.gaugeTransform hu) hu.1
  have h2 : (fun y => ‖WithLp.toLp 2 fun i : Fin 4 =>
      F.deriv i u y + A y i * u y - u y * F.gaugeTransform u A y i‖ₑ) = fun _ => 0 := by
    funext y
    rw [enorm_eq_zero]
    ext i : 1
    show F.deriv i u y + A y i * u y - u y * F.gaugeTransform u A y i = 0
    rw [QuaternionBundle.gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (hu0 y), one_mul, one_mul, add_comm, sub_self]
  have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  rw [h2, h3, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  have h4 : u x * P.toFun (F.gaugeTransform u A) x i - P.toFun A x i * u x = 0 :=
    congrArg (fun a : FormSpace => a i) h1
  rw [mul_assoc, ← sub_eq_zero.1 h4, ← mul_assoc, inv_mul_cancel₀ (hu0 x), one_mul]

/-- The perturbation zero. -/
instance : Zero (Perturbation F) where
  zero :=
    have h0 (x : M) : x ∉ tsupport (0 : M → FormSpace) := by simp
    { toFun := fun _ => 0
      deriv := fun _ _ => 0
      majorant := 0
      bound := 0
      support := ∅
      isSmooth := fun _ => MetricBundle.isSmooth_zero
      apply_zero := fun _ _ => rfl
      re_eq_zero := fun _ _ _ => rfl
      eq_zero := fun _ => rfl
      enorm_mul_sub_le := fun {_ _ f} x _ _ _ => by
        have h : (WithLp.toLp 2 fun _ : Fin 4 => f x * 0 - 0 * f x) = (0 : FormSpace) :=
          PiLp.ext fun i => by simp
        exact (congrArg enorm h).trans_le (by simp)
      enorm_le := fun _ _ => by simp
      enorm_gradient_le := fun x _ => by
        rw [F.values.gradient_eq_zero_of_notMem_tsupport (h0 x)]
        simp
      isSmooth_deriv := fun _ _ => MetricBundle.isSmooth_zero
      deriv_add := fun _ _ _ => by simp
      deriv_smul := fun _ _ _ => by simp
      enorm_deriv_le := fun _ _ _ => by simp
      enorm_sub_le := fun _ _ _ => by simp
      enorm_deriv_sub_le := fun _ _ _ _ => by simp
      enorm_gradient_deriv_le := fun x _ _ => by
        rw [F.values.gradient_eq_zero_of_notMem_tsupport (h0 x)]
        simp
      enorm_secondDifference_le := fun _ _ _ _ _ => by simp
      exists_isCompact := fun _ => ⟨∅, isCompact_empty, fun _ _ _ _ _ => rfl⟩
      eLpNorm_six_le := fun _ => by simp [show (0 : Majorant T.volume).toFun _ = 0 from rfl]
      orderSize_le := fun m => ⟨0, fun _ x _ _ _ _ => by
        rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h0 x)]
        exact zero_le⟩
      orderSize_deriv_le := fun m => ⟨0, fun _ _ x _ _ _ _ _ _ _ => by
        rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (h0 x)]
        exact zero_le⟩ }

theorem hasCompactDomain_zero : (0 : Perturbation F).HasCompactDomain :=
  ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

end Perturbation

end FurtherProofs.InstantonKnot
