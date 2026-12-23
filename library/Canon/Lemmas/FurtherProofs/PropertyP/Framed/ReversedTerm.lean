/-
The terms of the equation of critical points for the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum

/-!
# Terms for the opposite frame

With the opposite frame a three-manifold has the opposite orientation.  The form `-A` in it is the
form `A` in the given frame, and the gradient of minus a function has there the same components as
the gradient of the function here, since these are the components of a two-form.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.reverse S hf'`: the term for the opposite frame.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.reverse_toFun_neg`,
  `FurtherProofs.PropertyP.SliceTerm.reverse_deriv_neg`: its values.
* `FurtherProofs.PropertyP.SliceTerm.IsRegular.neg`: regular critical points.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The opposite of a path of connections. -/
theorem IsConnectionPath.neg {ι : Type*} {A : ℝ → ι → N → ℍ[ℝ]} (hA : IsConnectionPath I q A) :
    IsConnectionPath I q fun t => -A t := by
  simpa using hA.smul (-1)

/-- The opposite of the form of a connection is the form of a connection. -/
theorem IsConnection.neg {ι : Type*} {A : ι → N → ℍ[ℝ]} (hA : IsConnection I q A) :
    IsConnection I q (-A) :=
  hA.path.neg.isConnection 0

omit [TopologicalSpace N] in
/-- The size of the opposite form. -/
theorem formSize_neg {ι : Type*} [Fintype ι] (a : ι → N → ℍ[ℝ]) : formSize (-a) = formSize a :=
  funext fun x => by simp [formSize]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [IsManifold I ∞ N] {f : Fin 3 → (x : N) → TangentSpace I x}
  {hf : IsLocalFrameOn I E ∞ f univ}

/-- A majorant for an equal measure. -/
private def Majorant.copy {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (m : Majorant μ)
    (h : ν = μ) : Majorant ν where
  toFun := m.toFun
  bound := m.bound
  mono := m.mono
  add_le := m.add_le
  smul := m.smul
  measurable := m.measurable
  eLpNorm_le hf hp := by
    rw [h]
    exact m.eLpNorm_le hf hp

namespace SliceTerm

/-- **The term for the opposite frame.** -/
def reverse (S : SliceTerm hf q) (hf' : IsLocalFrameOn I E ∞ (fun i y => -f i y) univ) :
    SliceTerm hf' q where
  toFun A := S.toFun (-A)
  deriv A a := S.deriv (-A) (-a)
  majorant := S.majorant.copy (frameVolume_neg_frame hf)
  bound := S.bound
  isConnectionPath hA := S.isConnectionPath hA.neg
  isConnectionPath_deriv hA ha := S.isConnectionPath_deriv hA.neg ha.neg
  hasDerivAt {A} t i x hA := by
    have h : (fun j y => _root_.deriv (fun s => (-A s) j y) t) =
        -fun j y => _root_.deriv (fun s => A s j y) t :=
      funext fun j => funext fun y => deriv.fun_neg
    rw [← h]
    exact S.hasDerivAt t i x hA.neg
  deriv_add hA ha hb := by
    rw [neg_add, S.deriv_add hA.neg ha.neg hb.neg]
  deriv_smul c hA ha := by
    rw [← smul_neg, S.deriv_smul c hA.neg ha.neg]
  formSize_le x hA := S.formSize_le x hA.neg
  formSize_deriv_le {A a} x hA ha := by
    rw [← formSize_neg a]
    exact S.formSize_deriv_le x hA.neg ha.neg
  formSize_deriv_sub_le {A a b} x hA ha hb := by
    rw [neg_add, ← formSize_neg a, ← formSize_neg b]
    exact S.formSize_deriv_sub_le x hA.neg ha.neg hb.neg
  formSize_mul_sub_le {A B φ} x hA hB hφ hφq := by
    have h : (fun i y => frameDeriv (fun i y => -f i y) i φ y + A i y * φ y - φ y * B i y) =
        -fun i y => frameDeriv f i φ y + (-A) i y * φ y - φ y * (-B) i y := by
      funext i y
      simp only [frameDeriv_neg_frame, Pi.neg_apply, neg_mul, mul_neg]
      abel
    rw [h, formSize_neg]
    exact S.formSize_mul_sub_le x hA.neg hB.neg hφ hφq
  integral_inner_deriv {A a b} hA ha hb := by
    have h := S.integral_inner_deriv hA.neg ha.neg hb.neg
    simp only [Pi.neg_apply, inner_neg_left, inner_neg_right, Finset.sum_neg_distrib,
      integral_neg, neg_inj] at h
    rw [frameVolume_neg_frame hf]
    exact h
  covDivergence_eq_zero {A} x hA := by
    have := FiniteDimensional.complete ℝ E
    have h := covDivergence_neg_frame hf hf' (-A) (S.toFun (-A)) x
    rwa [neg_neg, S.covDivergence_eq_zero x hA.neg, neg_zero] at h

variable {S : SliceTerm hf q} {hf' : IsLocalFrameOn I E ∞ (fun i y => -f i y) univ}
  {S' : SliceTerm hf' q} {A : Fin 3 → N → ℍ[ℝ]}

/-- The gradient for the opposite frame. -/
theorem reverse_toFun_neg (A : Fin 3 → N → ℍ[ℝ]) : (S.reverse hf').toFun (-A) = S.toFun A :=
  congrArg S.toFun (neg_neg A)

/-- Its derivative. -/
theorem reverse_deriv_neg (A a : Fin 3 → N → ℍ[ℝ]) :
    (S.reverse hf').deriv (-A) (-a) = S.deriv A a :=
  congrArg₂ S.deriv (neg_neg A) (neg_neg a)

/-- **Critical points** for the opposite frame. -/
theorem IsCritical.neg (h : S.IsCritical A) (hS : ∀ A, S'.toFun (-A) = S.toFun A) :
    S'.IsCritical (-A) := by
  have := FiniteDimensional.complete ℝ E
  refine ⟨h.1.neg, fun i x => ?_⟩
  rw [curvature_neg_frame hf hf', hS]
  exact h.2 i x

/-- **Regular critical points** for the opposite frame. -/
theorem IsRegular.neg (h : S.IsRegular A) (hA : IsConnection I q A)
    (hS : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a) : S'.IsRegular (-A) := by
  have := FiniteDimensional.complete ℝ E
  refine fun φ a hφ hφr hφq ha hd h0 => h φ a hφ hφr hφq ha (fun x => ?_) fun i x => ?_
  · have h1 := hd x
    rwa [covDivergence_neg_frame hf hf', neg_eq_zero] at h1
  · have h1 := h0 i x
    have h2 := hS A (-a)
    have h3 := S.deriv_smul (-1) hA ha
    rw [neg_one_smul, neg_one_smul] at h3
    rw [neg_neg, h3] at h2
    rw [covExtDeriv_neg_frame hf hf', covDeriv_neg_frame, h2] at h1
    exact neg_inj.1 ((neg_add _ _).trans h1)

end SliceTerm

end FurtherProofs.PropertyP
