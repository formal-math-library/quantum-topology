/-
Terms of the equation of critical points on a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Perturbations on the slices of a product

On the product of an interval and a closed three-manifold the equation of anti-self-duality is the
gradient equation of the Chern-Simons function on the slices.  A perturbation which does not depend
on the time adds to it the gradient of an invariant function of the connections on the slice.  This
gradient, its derivative and the estimates which the analysis uses are a slice term.

## Main definitions

* `FurtherProofs.PropertyP.IsConnectionPath I q A`: smooth paths of connections.
* `FurtherProofs.PropertyP.SliceTerm he q`: gradients of invariant functions.
* `FurtherProofs.PropertyP.SliceTerm.IsCritical`, `FurtherProofs.PropertyP.SliceTerm.IsRegular`:
  critical points, and those at which the linearised equation has no solution.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.toFun_gaugeTransform`: the term of a gauge transform.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} {G : Type*} [Group G] [MulAction G N]

variable (I) in
/-- The connections `A t` are a smooth path. -/
structure IsConnectionPath (q : G → ℍ[ℝ]) (A : ℝ → ι → N → ℍ[ℝ]) : Prop where
  isConnection (t : ℝ) : IsConnection I q (A t)
  contMDiff (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : ℝ × N => A z.1 i z.2

/-- A constant path. -/
theorem IsConnection.path {q : G → ℍ[ℝ]} {A : ι → N → ℍ[ℝ]} (hA : IsConnection I q A) :
    IsConnectionPath I q fun _ => A :=
  ⟨fun _ => hA, fun i => (hA i).1.comp contMDiff_snd⟩

/-- The straight line through a connection in the direction of a one-form. -/
theorem IsConnection.line {q : G → ℍ[ℝ]} {A a : ι → N → ℍ[ℝ]} (hA : IsConnection I q A)
    (ha : IsConnection I q a) : IsConnectionPath I q fun s => A + s • a where
  isConnection s i := ⟨(hA i).1.add ((contDiff_const_smul s).comp_contMDiff (ha i).1), fun x => by
    simp [(hA i).2.1 x, (ha i).2.1 x], fun g x => by
    simp [(hA i).2.2 g x, (ha i).2.2 g x, mul_add, add_mul]⟩
  contMDiff i := ((hA i).1.comp contMDiff_snd).add
    ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I)).smul ((ha i).1.comp contMDiff_snd))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [IsManifold I ∞ N] {e : Fin 3 → (x : N) → TangentSpace I x}

/-- The gradient `toFun` of an invariant function of the connections of the twisted bundle, with its
derivative. -/
structure SliceTerm (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) where
  /-- The gradient. -/
  toFun : (Fin 3 → N → ℍ[ℝ]) → Fin 3 → N → ℍ[ℝ]
  /-- Its derivative at the first form in the direction of the second. -/
  deriv : (Fin 3 → N → ℍ[ℝ]) → (Fin 3 → N → ℍ[ℝ]) → Fin 3 → N → ℍ[ℝ]
  /-- The averages along the loops. -/
  majorant : Majorant (frameVolume e)
  /-- A bound of the gradient. -/
  bound : ℝ≥0
  isConnectionPath {A : ℝ → Fin 3 → N → ℍ[ℝ]} : IsConnectionPath I q A →
    IsConnectionPath I q fun t => toFun (A t)
  isConnectionPath_deriv {A a : ℝ → Fin 3 → N → ℍ[ℝ]} : IsConnectionPath I q A →
    IsConnectionPath I q a → IsConnectionPath I q fun t => deriv (A t) (a t)
  hasDerivAt {A : ℝ → Fin 3 → N → ℍ[ℝ]} (t : ℝ) (i : Fin 3) (x : N) : IsConnectionPath I q A →
    HasDerivAt (fun s => toFun (A s) i x)
      (deriv (A t) (fun j y => _root_.deriv (fun s => A s j y) t) i x) t
  deriv_add {A a b : Fin 3 → N → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    IsConnection I q b → deriv A (a + b) = deriv A a + deriv A b
  deriv_smul {A a : Fin 3 → N → ℍ[ℝ]} (c : ℝ) : IsConnection I q A → IsConnection I q a →
    deriv A (c • a) = c • deriv A a
  formSize_le {A : Fin 3 → N → ℍ[ℝ]} (x : N) : IsConnection I q A →
    formSize (toFun A) x ≤ bound
  formSize_deriv_le {A a : Fin 3 → N → ℍ[ℝ]} (x : N) : IsConnection I q A → IsConnection I q a →
    formSize (deriv A a) x ≤ majorant.toFun (formSize a) x
  formSize_deriv_sub_le {A a b : Fin 3 → N → ℍ[ℝ]} (x : N) : IsConnection I q A →
    IsConnection I q a → IsConnection I q b →
      formSize (deriv (A + b) a - deriv A a) x ≤
        majorant.toFun (formSize b) x * majorant.toFun (formSize a) x
  formSize_mul_sub_le {A B : Fin 3 → N → ℍ[ℝ]} {f : N → ℍ[ℝ]} (x : N) :
    IsConnection I q A → IsConnection I q B → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → IsTwisted q f →
      formSize (fun i y => f y * toFun B i y - toFun A i y * f y) x ≤
        majorant.toFun (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * B i y) x
  integral_inner_deriv {A a b : Fin 3 → N → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    IsConnection I q b →
      ∫ x, ∑ i, ⟪deriv A a i x, b i x⟫ ∂frameVolume e =
        ∫ x, ∑ i, ⟪a i x, deriv A b i x⟫ ∂frameVolume e
  covDivergence_eq_zero {A : Fin 3 → N → ℍ[ℝ]} (x : N) : IsConnection I q A →
    covDivergence he A (toFun A) x = 0

namespace SliceTerm

variable {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} (P : SliceTerm he q)
  {A a : Fin 3 → N → ℍ[ℝ]}

variable {P} in
theorem isConnection (hA : IsConnection I q A) : IsConnection I q (P.toFun A) :=
  (P.isConnectionPath hA.path).isConnection 0

variable {P} in
theorem isConnection_deriv (hA : IsConnection I q A) (ha : IsConnection I q a) :
    IsConnection I q (P.deriv A a) :=
  (P.isConnectionPath_deriv hA.path ha.path).isConnection 0

/-- The connection `A` is a critical point of the sum of the Chern-Simons function and the function
with the gradient `P`. -/
def IsCritical (A : Fin 3 → N → ℍ[ℝ]) : Prop :=
  IsConnection I q A ∧ ∀ i x, curvature he A (i + 1) (i + 2) x + P.toFun A i x = 0

/-- The linearised equation at `A`, with the gauge fixing, has only the solution zero. -/
def IsRegular (A : Fin 3 → N → ℍ[ℝ]) : Prop :=
  ∀ (f : N → ℍ[ℝ]) (a : Fin 3 → N → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ x, (f x).re = 0) →
    IsTwisted q f → IsConnection I q a → (∀ x, covDivergence he A a x = 0) →
    (∀ i x, covExtDeriv he A a (i + 1) (i + 2) x + P.deriv A a i x = covDeriv e A f i x) →
      f = 0 ∧ a = 0

/-- **The term of a gauge transform.** -/
theorem toFun_gaugeTransform [BoundarylessManifold I N] (ht : IsTwist e q) {u : N → ℍ[ℝ]}
    (hA : IsConnection I q A) (hu : u ∈ gaugeGroup I q) (i : Fin 3) (x : N) :
    P.toFun (gaugeTransform e u A) i x = (u x)⁻¹ * P.toFun A i x * u x := by
  have hu0 : ∀ y, u y ≠ 0 := ne_zero_of_mem_gaugeGroup hu
  have h1 := P.formSize_mul_sub_le x hA (hA.gaugeTransform ht he hu) hu.1
    (isTwisted_of_mem_gaugeGroup ht hu)
  have h2 : (formSize fun i y => frameDeriv e i u y + A i y * u y -
      u y * gaugeTransform e u A i y) = fun _ => 0 := funext fun y =>
    Finset.sum_eq_zero fun j _ => by
      have h : frameDeriv e j u y + A j y * u y - u y * gaugeTransform e u A j y = 0 := by
        rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (hu0 y), one_mul, one_mul, add_comm, sub_self]
      exact enorm_eq_zero.2 h
  have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  rw [h2, h3, nonpos_iff_eq_zero] at h1
  have h4 := Finset.sum_eq_zero_iff.1 h1 i (Finset.mem_univ i)
  rw [enorm_eq_zero, sub_eq_zero] at h4
  rw [mul_assoc, ← h4, ← mul_assoc, inv_mul_cancel₀ (hu0 x), one_mul]

end SliceTerm

end FurtherProofs.PropertyP
