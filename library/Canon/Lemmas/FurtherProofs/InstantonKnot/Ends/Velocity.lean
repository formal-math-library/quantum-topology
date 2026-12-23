/-
The velocity of gradient lines of the perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.SmoothSection

/-!
# The velocity of a gradient line

The velocity of a gradient line of the perturbed Chern-Simons function solves a linear equation, the
derivative of the gradient equation.  It is orthogonal to the orbits of the gauge group.  So as a
one-form on the cylinder it solves the linearised equation of anti-self-duality with gauge fixing,
up to a term of order zero.

## Main definitions

* `FurtherProofs.InstantonKnot.pathForm`: a path of one-forms as a one-form on the cylinder.
* `FurtherProofs.InstantonKnot.pathVelocity`: the velocity of a path of one-forms.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.hasDerivAt_deriv`: derivatives of paths of
  sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnectionPath.hasDerivAt_curvature`: the
  derivative of the curvature.
* `FurtherProofs.InstantonKnot.SliceTerm.divergence_gradient`: the gradient is orthogonal to the
  gauge orbits.
* `FurtherProofs.InstantonKnot.SliceTerm.IsFlowLine.deformation_velocity`: the equation of the
  velocity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [I.Boundaryless]

section Path

variable {n : ℕ} {T : MetricFrame I N n}

/-- **Covariant derivatives on the slices** commute with the derivative in the direction of the
line. -/
theorem MetricBundle.IsSmooth.hasDerivAt_deriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : ℝ × N → V}
    (hf : F.cylinder.IsSmooth f) (j : Fin n) (t : ℝ) (x : N) :
    HasDerivAt (fun s => F.deriv j (fun y => f (s, y)) x)
      (F.deriv j (fun y => _root_.deriv (fun s => f (s, y)) t) x) t := by
  have h1 := (isSmooth_gradient hf).isDiffAt (t, x)
  have h2 := extDeriv_cylinder_zero h1 j
  rw [extDeriv_gradient (hf.isSmoothAt _), F.curvatureMap_cylinder_zero] at h2
  have h3 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) j).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cylinder (isDiffAt_forms_cylinder h1).2)
  have h4 (s : ℝ) : F.cylinder.gradient f (s, x) j.succ = F.deriv j (fun y => f (s, y)) x :=
    cylinder_deriv_succ (hf.isDiffAt _) j
  have h5 (y : N) : F.cylinder.gradient f (t, y) 0 = _root_.deriv (fun s => f (s, y)) t :=
    MetricBundle.cylinder_deriv_zero (hf.isDiffAt _)
  simp only [h4, h5, zero_apply] at h2
  rw [← sub_eq_zero.1 h2.symm]
  refine (h3.congr_of_eventuallyEq (.of_forall fun s => (h4 s).symm)).differentiableAt.hasDerivAt

variable {F : QuaternionBundle T} {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The derivative of the curvature** along a path of connections. -/
theorem QuaternionBundle.IsConnectionPath.hasDerivAt_curvature (hA : F.IsConnectionPath A)
    (i j : Fin n) (t : ℝ) (x : N) : HasDerivAt (fun s => F.curvature (A s) i j x)
      (F.covExtDeriv (A t) (fun y => _root_.deriv (fun s => A s y) t) i j x) t := by
  set a := fun y => _root_.deriv (fun s => A s y) t
  have h {u : ℝ → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {v : PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      (hu : HasDerivAt u v t) (j : Fin n) : HasDerivAt (fun s => u s j) (v j) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) j).hasFDerivAt.comp_hasDerivAt t hu
  have h1 (i j : Fin n) := h (hA.isSmooth.hasDerivAt_deriv i t x) j
  have h2 (i : Fin n) : HasDerivAt (fun s => A s x i) (a x i) t :=
    h (MetricBundle.hasDerivAt_cylinder
      (hA.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt i
  simp only [QuaternionBundle.curvature_eq ((hA.isConnection _).1.isDiffAt x), Ring.lie_def]
  refine ((((h1 i j).sub (h1 j i)).const_add _).add (((h2 i).mul (h2 j)).sub
    ((h2 j).mul (h2 i)))).congr_deriv ?_
  rw [QuaternionBundle.covExtDeriv, MetricBundle.extDeriv, Ring.lie_def, Ring.lie_def]
  abel

end Path

/-- A path of one-forms on the slice as a one-form on the cylinder. -/
def pathForm {n : ℕ} (a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × N) :
    PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] :=
  WithLp.toLp 2 (Fin.cons 0 (a p.1 p.2))

/-- The velocity of a path of one-forms. -/
def pathVelocity {n : ℕ} (a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (t : ℝ) (y : N) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  _root_.deriv (fun s => a s y) t

omit [I.Boundaryless] in
/-- The velocity of a smooth path of connections is smooth. -/
theorem QuaternionBundle.IsConnectionPath.velocity {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) : F.IsConnectionPath (pathVelocity A) where
  isSmooth := by
    convert hA.isSmooth.cylinder_deriv_zero using 2 with p
    exact (MetricBundle.cylinder_deriv_zero (hA.isSmooth.isDiffAt p)).symm
  re_eq_zero t x i := by
    have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
      (MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt
    have h2 := (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t h1
    have h3 (q : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) q = q.re := by simp [Quaternion.inner_def]
    refine (h3 _).symm.trans (h2.unique ?_)
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => (h3 _).trans (hA.re_eq_zero s x i))

/-- A smooth path of connections is a connection on the cylinder. -/
theorem QuaternionBundle.IsConnectionPath.isConnection_pathForm {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) : F.cylinder.IsConnection (pathForm A) :=
  ⟨MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero, hA.isSmooth⟩,
    fun p => Fin.cases rfl (hA.re_eq_zero p.1 p.2)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable (S : SliceTerm F)

section Closed

variable [T2Space N] [CompactSpace N] {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The gradient of an invariant function has no covariant divergence. -/
theorem divergence_toFun (hA : F.IsConnection A) (x : N) :
    F.divergence (S.toFun A) x + ∑ i, ⁅A x i, S.toFun A x i⁆ = 0 := by
  have hS : (F.recentre hA.1).forms.IsSmooth (S.toFun A) := (S.isConnection hA).1
  set f := (F.recentre hA.1).divergence (S.toFun A)
  have hf : (F.recentre hA.1).IsSmooth f :=
    (F.recentre hA.1).isParallel_traceForm.isSmooth (MetricBundle.isSmooth_gradient hS)
  have h1 := (F.recentre hA.1).integral_inner_divergence hf hS
    (.inl (HasCompactSupport.of_compactSpace _))
  have h2 := S.integral_inner_covForm hA hf
  simp only [QuaternionBundle.gradient_recentre, real_inner_comm (S.toFun A _), h2, neg_zero] at h1
  have h3 : SmoothSection.mk F.toMetricBundle f hf = 0 :=
    inner_self_eq_zero (𝕜 := ℝ).1 ((SmoothSection.inner_def _ _).trans h1)
  rw [← QuaternionBundle.divergence_recentre hA.1]
  exact congrArg (fun u : SmoothSection F.toMetricBundle => u x) h3

/-- **The gradient is orthogonal to the gauge orbits**: it has no covariant divergence. -/
theorem divergence_gradient (hA : F.IsConnection A) (x : N) :
    F.divergence (S.gradient A) x + ∑ i, ⁅A x i, S.gradient A x i⁆ = 0 := by
  have h1 : S.gradient A = fun x => F.starCurvature A x + S.toFun A x := rfl
  have h2 (i : Fin 3) := MetricBundle.deriv_add (F := F.forms) (i := i)
    ((QuaternionBundle.isConnection_starCurvature hA).1.isDiffAt x)
    ((S.isConnection hA).1.isDiffAt x)
  rw [h1, MetricBundle.divergence]
  simp only [h2, PiLp.add_apply, Finset.sum_add_distrib, Ring.lie_def, mul_add, add_mul,
    add_sub_add_comm]
  have h3 := congrArg₂ (· + ·) (QuaternionBundle.divergence_starCurvature hA x)
    (S.divergence_toFun hA x)
  simp only [MetricBundle.divergence, Ring.lie_def, add_zero] at h3
  rw [← h3]
  abel

end Closed

variable {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : Set ℝ} {t : ℝ}

/-- **The derivative of the gradient** along a path of connections. -/
theorem hasDerivAt_gradient (hA : F.IsConnectionPath A) (t : ℝ) (x : N) :
    HasDerivAt (fun s => S.gradient (A s) x) (WithLp.toLp 2 fun i => F.covExtDeriv (A t)
      (fun y => _root_.deriv (fun s => A s y) t) (i + 1) (i + 2) x +
        S.deriv (A t) (fun y => _root_.deriv (fun s => A s y) t) x i) t := by
  have h1 (i : Fin 3) := (hA.hasDerivAt_curvature (i + 1) (i + 2) t x).add
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
      (S.hasDerivAt t x hA))
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h1)

namespace IsFlowLine

variable {S} (h : S.IsFlowLine s A)
include h

omit [I.Boundaryless] in
/-- The velocity of a gradient line. -/
theorem velocity_eq (ht : t ∈ s) (x : N) : pathVelocity A t x = -S.gradient (A t) x :=
  (h.hasDerivAt t ht x).deriv

/-- **The derivative of the velocity** of a gradient line. -/
theorem hasDerivAt_velocity (ht : s ∈ 𝓝 t) (x : N) :
    HasDerivAt (fun s => pathVelocity A s x) (-WithLp.toLp 2 fun i =>
      F.covExtDeriv (A t) (pathVelocity A t) (i + 1) (i + 2) x +
        S.deriv (A t) (pathVelocity A t) x i) t := by
  refine (S.hasDerivAt_gradient h.isConnectionPath t x).neg.congr_of_eventuallyEq ?_
  filter_upwards [ht] with s hs using h.velocity_eq hs x

variable [T2Space N] [CompactSpace N]

/-- The velocity is orthogonal to the gauge orbits. -/
theorem divergence_velocity (ht : t ∈ s) (x : N) :
    F.divergence (pathVelocity A t) x + ∑ i, ⁅A t x i, pathVelocity A t x i⁆ = 0 := by
  have hA := h.isConnectionPath.isConnection t
  have h1 := S.divergence_gradient hA x
  have h2 (i : Fin 3) : F.forms.deriv i (pathVelocity A t) x =
      -F.forms.deriv i (S.gradient (A t)) x := by
    rw [funext (h.velocity_eq ht)]
    exact MetricBundle.deriv_neg ((S.isConnection_gradient hA).1.isDiffAt x)
  rw [h.velocity_eq ht x]
  simp only [MetricBundle.divergence, h2, PiLp.neg_apply, Ring.lie_def, mul_neg, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib] at h1 ⊢
  refine Eq.trans ?_ (neg_eq_zero.2 h1)
  abel

/-- **The equation of the velocity** of a gradient line.  Up to a term of order zero it is the
linearised equation of anti-self-duality with gauge fixing. -/
theorem deformation_velocity (ht : s ∈ 𝓝 t) (x : N) :
    F.cylinder.deformation (pathForm A) (pathForm (pathVelocity A)) (t, x) =
      WithLp.toLp 2 (Fin.cons 0 fun i => -S.deriv (A t) (pathVelocity A t) x i) := by
  have hd := h.isConnectionPath.velocity.isConnection_pathForm.1.isDiffAt (t, x)
  have h0 (i : Fin 3) : F.deriv i (fun _ => 0) x = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
      (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) (by simp))
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · have h1 : F.cylinder.divergence (pathForm (pathVelocity A)) (t, x) =
      _root_.deriv (fun _ : ℝ => (0 : ℍ[ℝ])) t + F.divergence (pathVelocity A t) x :=
      MetricBundle.divergence_cylinder hd
    rw [QuaternionBundle.deformation_apply_zero, h1, Fin.sum_univ_succ]
    show _ + _ + (⁅(0 : ℍ[ℝ]), (0 : ℍ[ℝ])⁆ + ∑ i, ⁅A t x i, pathVelocity A t x i⁆) = 0
    rw [deriv_const, zero_add, Ring.lie_def, zero_mul, sub_zero, zero_add,
      h.divergence_velocity (mem_of_mem_nhds ht)]
  · have h1 : F.cylinder.extDeriv (pathForm (pathVelocity A)) 0 i.succ (t, x) =
      _root_.deriv (fun t => pathVelocity A t x i) t - F.deriv i (fun _ => 0) x :=
      MetricBundle.extDeriv_cylinder_zero hd i
    have h2 : F.cylinder.extDeriv (pathForm (pathVelocity A)) (i + 1).succ (i + 2).succ (t, x) =
      F.extDeriv (pathVelocity A t) (i + 1) (i + 2) x := MetricBundle.extDeriv_cylinder_succ hd _ _
    rw [QuaternionBundle.deformation_apply_succ, PropertyP.selfDual, QuaternionBundle.covExtDeriv,
      QuaternionBundle.covExtDeriv, h1, h2, h0]
    have h4 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt_velocity ht x)).deriv
    rw [show _root_.deriv (fun t => pathVelocity A t x i) t = _ from h4]
    show -(F.covExtDeriv (A t) (pathVelocity A t) (i + 1) (i + 2) x +
      S.deriv (A t) (pathVelocity A t) x i) - 0 + ⁅(0 : ℍ[ℝ]), pathVelocity A t x i⁆ -
        ⁅A t x i, (0 : ℍ[ℝ])⁆ + F.covExtDeriv (A t) (pathVelocity A t) (i + 1) (i + 2) x =
          -S.deriv (A t) (pathVelocity A t) x i
    simp only [Ring.lie_def, zero_mul, mul_zero]
    abel

end IsFlowLine

end SliceTerm

end FurtherProofs.InstantonKnot
