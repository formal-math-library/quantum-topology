/-
Framed manifolds with a twisted symmetry: connections, curvature, gauge transformations and the
deformation operator of the equation of anti-self-duality.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Manifold.FrameCalculus

/-!
# Connections on twisted bundles over framed manifolds

A bundle with structure group `SO(3)` which comes from a representation `g ↦ Ad (q g)` of the
finite group of a covering is given on the total space `M` of the covering: the unit quaternions
`q g` multiply up to sign, and the sections of the bundle are the functions `f` on `M` with values
in the imaginary quaternions and `f (g x) = q g * f x * (q g)⁻¹`.  The metric is that of a frame
which the group preserves.  A one-form is given by its components in the frame.

In dimension four the first field of the frame is the direction of time: on a product `ℝ × Y` the
equation `selfDualCurvature he A = 0` for a form without component along it is `dA/dt = -*F_A`.

## Main definitions

* `FurtherProofs.PropertyP.IsTwist e q`: the group acts freely and preserves the frame, and `q`
  is a representation up to sign by unit quaternions.
* `FurtherProofs.PropertyP.IsTwisted q f`: sections.
* `FurtherProofs.PropertyP.IsConnection q A`, `FurtherProofs.PropertyP.gaugeGroup q`:
  connections and gauge transformations of determinant one.
* `FurtherProofs.PropertyP.curvature he A`, `FurtherProofs.PropertyP.gaugeTransform e g A`.
* `FurtherProofs.PropertyP.selfDualCurvature he A`: the self-dual part of the curvature.
* `FurtherProofs.PropertyP.deformation he A a`: the operator `a ↦ (-d_A^* a, d_A^+ a)`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {G : Type*} [Group G] [MulAction G M]

/-- The group `G` acts on the manifold `M` freely by diffeomorphisms which preserve the fields
`e`, and `q` is a representation of `G` by unit quaternions up to sign. -/
structure IsTwist (e : ι → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) : Prop where
  contMDiff_smul (g : G) : ContMDiff I I ∞ fun x : M => g • x
  eq_one_of_smul_eq (g : G) (x : M) : g • x = x → g = 1
  mfderiv_smul (g : G) (i : ι) (x : M) :
    mfderiv I I (fun x : M => g • x) x (e i x) = e i (g • x)
  norm_eq_one (g : G) : ‖q g‖ = 1
  mul (g h : G) : q (g * h) = q g * q h ∨ q (g * h) = -(q g * q h)

/-- The function `f` on the total space of the covering is a section of the twisted bundle. -/
def IsTwisted (q : G → ℍ[ℝ]) (f : M → ℍ[ℝ]) : Prop :=
  ∀ (g : G) (x : M), f (g • x) = q g * f x * (q g)⁻¹

variable (I) in
/-- The one-form with components `A` is a connection: smooth, with imaginary values, twisted. -/
def IsConnection (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) : Prop :=
  ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) ∧ (∀ x, (A i x).re = 0) ∧ IsTwisted q (A i)

variable (I) in
/-- The gauge transformations of determinant one: smooth twisted functions with values in the unit
quaternions. -/
def gaugeGroup (q : G → ℍ[ℝ]) : Submonoid (M → ℍ[ℝ]) where
  carrier := {u | ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
    ∀ (g : G) (x : M), u (g • x) * q g = q g * u x}
  one_mem' := ⟨contMDiff_const, fun _ => norm_one, fun g x => by simp⟩
  mul_mem' {u v} hu hv :=
    ⟨contDiff_mul.comp_contMDiff (hu.1.prodMk_space hv.1), fun x => by simp [hu.2.1 x, hv.2.1 x],
      fun g x => by
        simp only [Pi.mul_apply]
        rw [mul_assoc, hv.2.2 g x, ← mul_assoc, hu.2.2 g x, mul_assoc]⟩

/-- The transform `u⁻¹ A u + u⁻¹ du` of the one-form `A` by the function `u`. -/
def gaugeTransform (e : ι → (x : M) → TangentSpace I x) (u : M → ℍ[ℝ]) (A : ι → M → ℍ[ℝ])
    (i : ι) (x : M) : ℍ[ℝ] :=
  (u x)⁻¹ * A i x * u x + (u x)⁻¹ * frameDeriv e i u x

/-- The covariant derivative of the function `f` along the `i`-th field. -/
def covDeriv (e : ι → (x : M) → TangentSpace I x) (A : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ])
    (i : ι) (x : M) : ℍ[ℝ] :=
  frameDeriv e i f x + ⁅A i x, f x⁆

variable [IsManifold I ∞ M] [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The exterior derivative of the one-form `a` on the fields `i` and `j`. -/
def extDeriv (he : IsLocalFrameOn I E ∞ e univ) (a : ι → M → ℍ[ℝ]) (i j : ι) (x : M) : ℍ[ℝ] :=
  frameDeriv e i (a j) x - frameDeriv e j (a i) x - ∑ k, structureFunction he i j k x • a k x

/-- The curvature `dA + A ∧ A` of the connection `A` on the fields `i` and `j`. -/
def curvature (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) (i j : ι) (x : M) : ℍ[ℝ] :=
  extDeriv he A i j x + ⁅A i x, A j x⁆

/-- The covariant exterior derivative `d_A a` on the fields `i` and `j`. -/
def covExtDeriv (he : IsLocalFrameOn I E ∞ e univ) (A a : ι → M → ℍ[ℝ]) (i j : ι) (x : M) :
    ℍ[ℝ] :=
  extDeriv he a i j x + ⁅A i x, a j x⁆ - ⁅A j x, a i x⁆

/-- The covariant divergence `-d_A^* a` of the one-form `a`, for the volume of the frame. -/
def covDivergence (he : IsLocalFrameOn I E ∞ e univ) (A a : ι → M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  ∑ i, (frameDeriv e i (a i) x + frameDivergence he i x • a i x + ⁅A i x, a i x⁆)

end FurtherProofs.PropertyP

namespace FurtherProofs.PropertyP

/-- The self-dual part of a two-form in dimension four: the three sums of the component on the
first field and field `i` and that on the other two. -/
def selfDual {V : Type*} [Add V] (F : Fin 4 → Fin 4 → V) (i : Fin 3) : V :=
  F 0 i.succ + F (i + 1).succ (i + 2).succ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The self-dual part of the curvature. -/
def selfDualCurvature (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 3)
    (x : M) : ℍ[ℝ] :=
  selfDual (fun j k => curvature he A j k x) i

/-- The deformation operator `a ↦ (-d_A^* a, d_A^+ a)` of the equation of anti-self-duality with
gauge fixing. -/
def deformation (he : IsLocalFrameOn I E ∞ e univ) (A a : Fin 4 → M → ℍ[ℝ]) :
    Fin 4 → M → ℍ[ℝ] :=
  Fin.cons (covDivergence he A a)
    fun i x => selfDual (fun j k => covExtDeriv he A a j k x) i

end FurtherProofs.PropertyP
