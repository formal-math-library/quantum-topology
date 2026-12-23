/-
Definitions and first lemmas: perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Perturbations of the equation of anti-self-duality: definitions and first lemmas

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation F`: a perturbation with its derivative, a majorant
  and the pointwise estimates.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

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

end FurtherProofs.InstantonKnot
