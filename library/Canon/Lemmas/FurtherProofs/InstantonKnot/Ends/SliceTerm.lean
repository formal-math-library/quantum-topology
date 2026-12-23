/-
Terms of the equation of critical points on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Perturbations on the slices of a cylinder

On the cylinder over a closed three-manifold the equation of anti-self-duality is the gradient
equation of the Chern-Simons function on the slices.  A perturbation which does not depend on the
time adds a bounded invariant function of the connections on the slice.  This function, its
gradient, the derivative of the gradient and the estimates which the analysis uses are a slice term.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnectionPath F A`: smooth paths of
  connections.
* `FurtherProofs.InstantonKnot.SliceField F`: fields of one-forms that depend on a connection.
* `FurtherProofs.InstantonKnot.SliceTerm F`: perturbations of the Chern-Simons function.
* `FurtherProofs.InstantonKnot.SliceTerm.IsCritical`: the critical points.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.toFun_gaugeTransform`: the gradient at a gauge transform.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

section Path

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}

variable (F) in
/-- The connections `A t` are a smooth path. -/
structure QuaternionBundle.IsConnectionPath (A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  isSmooth : F.forms.cylinder.IsSmooth fun p : ℝ × N => A p.1 p.2
  re_eq_zero (t : ℝ) (x : N) (i : Fin n) : (A t x i).re = 0

/-- The connections of a path. -/
theorem QuaternionBundle.IsConnectionPath.isConnection {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (t : ℝ) : F.IsConnection (A t) :=
  ⟨hA.isSmooth.slice t, hA.re_eq_zero t⟩

/-- A constant path. -/
theorem QuaternionBundle.IsConnection.path {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) : F.IsConnectionPath fun _ => A :=
  ⟨fun k => (hA.1 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp, fun _ => hA.2⟩

/-- The straight line through a connection in the direction of a one-form. -/
theorem QuaternionBundle.IsConnection.line {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) (ha : F.IsConnection a) : F.IsConnectionPath fun s => A + s • a :=
  ⟨hA.path.isSmooth.add (ha.path.isSmooth.smul contMDiff_fst), fun t x i => by
    simp [hA.2 x i, ha.2 x i]⟩

end Path

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3}

/-- A field of one-forms that depends on a connection, with its derivative and the estimates which
the analysis uses. -/
structure SliceField (F : QuaternionBundle T) where
  /-- The field. -/
  toFun : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  /-- The derivative of the field at the first form in the direction of the second. -/
  deriv : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
    N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  /-- The averages along the loops. -/
  majorant : PropertyP.Majorant T.volume
  /-- A bound of the field. -/
  bound : ℝ≥0
  isConnectionPath {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnectionPath A →
    F.IsConnectionPath fun t => toFun (A t)
  isConnectionPath_deriv {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnectionPath A →
    F.IsConnectionPath a → F.IsConnectionPath fun t => deriv (A t) (a t)
  hasDerivAt {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (x : N) : F.IsConnectionPath A →
    HasDerivAt (fun s => toFun (A s) x)
      (deriv (A t) (fun y => _root_.deriv (fun s => A s y) t) x) t
  deriv_add {A a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection A → F.IsConnection a →
    F.IsConnection b → deriv A (a + b) = deriv A a + deriv A b
  deriv_smul {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (c : ℝ) : F.IsConnection A →
    F.IsConnection a → deriv A (c • a) = c • deriv A a
  enorm_le {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) : F.IsConnection A →
    ‖toFun A x‖ₑ ≤ bound
  enorm_mul_sub_le {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {f : N → ℍ[ℝ]} (x : N) :
    F.IsConnection A → F.IsConnection B → F.IsSmooth f →
      ‖WithLp.toLp 2 fun i => f x * toFun B x i - toFun A x i * f x‖ₑ ≤
        majorant.toFun (fun y => ‖WithLp.toLp 2 fun i =>
          F.deriv i f y + A y i * f y - f y * B y i‖ₑ) x
  enorm_deriv_le {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) : F.IsConnection A →
    F.IsConnection a → ‖deriv A a x‖ₑ ≤ majorant.toFun (fun y => ‖a y‖ₑ) x
  enorm_deriv_sub_le {A a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) : F.IsConnection A →
    F.IsConnection a → F.IsConnection b → ‖deriv (A + b) a x - deriv A a x‖ₑ ≤
      majorant.toFun (fun y => ‖b y‖ₑ) x * majorant.toFun (fun y => ‖a y‖ₑ) x
  enorm_secondDifference_le {A a b c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N) :
    F.IsConnection A → F.IsConnection a → F.IsConnection b → F.IsConnection c →
      ‖deriv (A + b + c) a x - deriv (A + b) a x - deriv (A + c) a x + deriv A a x‖ₑ ≤
        majorant.toFun (fun y => ‖b y‖ₑ) x * majorant.toFun (fun y => ‖c y‖ₑ) x *
          majorant.toFun (fun y => ‖a y‖ₑ) x
  measurable_majorant {f : ℝ × N → ℝ≥0∞} : Measurable f →
    Measurable fun p : ℝ × N => majorant.toFun (fun y => f (p.1, y)) p.2
  majorant_one_le (x : N) : majorant.toFun (fun _ => 1) x ≤ bound
  eLpNorm_six_le {a : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} : F.cylinder.IsConnection a →
    eLpNorm (fun p : ℝ × N => majorant.toFun (fun y => ‖a (p.1, y)‖ₑ) p.2) 6 T.cylinder.volume ≤
      bound * eLpNorm (F.cylinder.forms.orderSize 1 a) 2 T.cylinder.volume
  orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ) (x : N)
    (R : ℝ≥0), F.IsConnectionPath A → 1 ≤ R → (∀ i, 1 ≤ i → i ≤ m → majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i) →
      F.forms.cylinder.orderSize m (fun p => toFun (A p.1) p.2) (t, x) ≤ C * R ^ m
  orderSize_deriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ)
    (x : N) (R B : ℝ≥0), F.IsConnectionPath A → F.IsConnectionPath a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i) →
    (∀ i ≤ m, majorant.toFun
      (fun y => F.forms.cylinder.orderSize i (fun p => a p.1 p.2) (t, y)) x ≤ B * R ^ i) →
      F.forms.cylinder.orderSize m (fun p => deriv (A p.1) (a p.1) p.2) (t, x) ≤ C * B * R ^ m

/-- A perturbation of the Chern-Simons function: a bounded invariant function of the connections,
with its gradient and the derivative of the gradient. -/
structure SliceTerm (F : QuaternionBundle T) extends SliceField F where
  /-- The function. -/
  function : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℝ
  abs_function_le {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection A →
    |function A| ≤ bound
  function_gaugeTransform {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]} :
    F.IsConnection A → u ∈ F.gaugeGroup → function (F.gaugeTransform u A) = function A
  hasDerivAt_function {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) : F.IsConnectionPath A →
    HasDerivAt (fun s => function (A s))
      (∫ x, ⟪toFun (A t) x, _root_.deriv (fun s => A s x) t⟫ ∂T.volume) t

namespace SliceTerm

variable {F : QuaternionBundle T} (S : SliceTerm F) {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable {S} in
theorem isConnection (hA : F.IsConnection A) : F.IsConnection (S.toFun A) :=
  (S.isConnectionPath hA.path).isConnection 0

variable {S} in
theorem isConnection_deriv (hA : F.IsConnection A) (ha : F.IsConnection a) :
    F.IsConnection (S.deriv A a) :=
  (S.isConnectionPath_deriv hA.path ha.path).isConnection 0

/-- The connection `A` is a critical point of the perturbed Chern-Simons function. -/
def IsCritical (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
  F.IsConnection A ∧ ∀ i x, F.curvature A (i + 1) (i + 2) x + S.toFun A x i = 0

/-- **The gradient at a gauge transform.** -/
theorem toFun_gaugeTransform [BoundarylessManifold I N] [T2Space N] {u : N → ℍ[ℝ]}
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (x : N) (i : Fin 3) :
    S.toFun (F.gaugeTransform u A) x i = (u x)⁻¹ * S.toFun A x i * u x := by
  have hu0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu
  have h1 := S.enorm_mul_sub_le x hA (hA.gaugeTransform hu) hu.1
  have h2 : (fun y => ‖WithLp.toLp 2 fun i : Fin 3 =>
      F.deriv i u y + A y i * u y - u y * F.gaugeTransform u A y i‖ₑ) = fun _ => 0 := by
    funext y
    rw [enorm_eq_zero]
    ext i : 1
    show F.deriv i u y + A y i * u y - u y * F.gaugeTransform u A y i = 0
    rw [QuaternionBundle.gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (hu0 y), one_mul, one_mul, add_comm, sub_self]
  have h3 : S.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (S.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  rw [h2, h3, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  have h4 : u x * S.toFun (F.gaugeTransform u A) x i - S.toFun A x i * u x = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1
  rw [mul_assoc, ← sub_eq_zero.1 h4, ← mul_assoc, inv_mul_cancel₀ (hu0 x), one_mul]

end SliceTerm

end FurtherProofs.InstantonKnot
