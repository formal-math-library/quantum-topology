/-
Smooth families of sections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient

/-!
# Smooth families of sections over an orbifold

Sections of a bundle over an orbifold may depend on a parameter in an open set of a normed space.
The family is smooth if it is so on the manifold over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily`: smooth families of sections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.fderiv`: partial derivatives in the
  parameter.
* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.gradient`: covariant derivatives.
* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.fderiv_deriv`: both commute.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

namespace MetricBundle

variable {F : MetricBundle T V} {f g : P → X → V} {p : P}

/-- The sections `f p` with parameters in `U` are smooth in the parameter and the point together. -/
def IsSmoothFamily (F : MetricBundle T V) (U : Set P) (f : P → X → V) : Prop :=
  F.cover.IsSmoothFamily U fun p => f p ∘ proj

/-- The members of a smooth family are smooth sections. -/
theorem IsSmoothFamily.isSmooth (hf : F.IsSmoothFamily U f) (hp : p ∈ U) : F.IsSmooth (f p) :=
  InstantonKnot.MetricBundle.IsSmoothFamily.isSmooth (f := fun p => f p ∘ proj) hf hp

/-- A constant family is smooth. -/
theorem IsSmooth.isSmoothFamily {u : X → V} (hu : F.IsSmooth u) :
    F.IsSmoothFamily U fun _ : P => u :=
  InstantonKnot.MetricBundle.IsSmooth.isSmoothFamily hu

theorem IsSmoothFamily.mono {U' : Set P} (hf : F.IsSmoothFamily U f) (h : U' ⊆ U) :
    F.IsSmoothFamily U' f :=
  InstantonKnot.MetricBundle.IsSmoothFamily.mono hf h

theorem IsSmoothFamily.congr (hf : F.IsSmoothFamily U f) (h : ∀ p ∈ U, ∀ x, g p x = f p x) :
    F.IsSmoothFamily U g :=
  InstantonKnot.MetricBundle.IsSmoothFamily.congr hf fun p hp y => h p hp (proj y)

/-- A smooth change of the parameter. -/
theorem IsSmoothFamily.comp_param {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : Set Q}
    {φ : Q → P} (hf : F.IsSmoothFamily U f) (hφ : ContDiffOn ℝ ∞ φ W) (h : MapsTo φ W U) :
    F.IsSmoothFamily W fun q => f (φ q) :=
  InstantonKnot.MetricBundle.IsSmoothFamily.comp_param hf hφ h

theorem IsSmoothFamily.add (hf : F.IsSmoothFamily U f) (hg : F.IsSmoothFamily U g) :
    F.IsSmoothFamily U fun p x => f p x + g p x :=
  InstantonKnot.MetricBundle.IsSmoothFamily.add hf hg

theorem IsSmoothFamily.sub (hf : F.IsSmoothFamily U f) (hg : F.IsSmoothFamily U g) :
    F.IsSmoothFamily U fun p x => f p x - g p x :=
  InstantonKnot.MetricBundle.IsSmoothFamily.sub hf hg

theorem IsSmoothFamily.const_smul (hf : F.IsSmoothFamily U f) (c : ℝ) :
    F.IsSmoothFamily U fun p x => c • f p x :=
  InstantonKnot.MetricBundle.IsSmoothFamily.const_smul hf c

theorem IsSmoothFamily.sum {ι : Type*} {s : Finset ι} {f : ι → P → X → V}
    (hf : ∀ i ∈ s, F.IsSmoothFamily U (f i)) : F.IsSmoothFamily U fun p x => ∑ i ∈ s, f i p x :=
  InstantonKnot.MetricBundle.IsSmoothFamily.sum hf

/-- **The partial derivatives in the parameter form a smooth family.** -/
theorem IsSmoothFamily.fderiv (hU : IsOpen U) (hf : F.IsSmoothFamily U f) (w : P) :
    F.IsSmoothFamily U fun p x => _root_.fderiv ℝ (fun q => f q x) p w :=
  InstantonKnot.MetricBundle.IsSmoothFamily.fderiv hU hf w

/-- A smooth family is differentiable in the parameter at each point. -/
theorem IsSmoothFamily.contDiffOn (hf : F.IsSmoothFamily U f) (x : X) :
    ContDiffOn ℝ ∞ (fun p => f p x) U := by
  have h := InstantonKnot.MetricBundle.IsSmoothFamily.contDiffOn hf (lift x)
  simpa only [Function.comp_apply, proj_lift] using h

/-- **The covariant derivatives of a smooth family** form a smooth family. -/
theorem IsSmoothFamily.gradient [FiniteDimensional ℝ V] [I.Boundaryless] (hU : IsOpen U)
    (hf : F.IsSmoothFamily U f) : F.forms.IsSmoothFamily U fun p => F.gradient (f p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (InstantonKnot.MetricBundle.IsSmoothFamily.gradient hU hf).congr fun p hp y =>
    congrFun (hf.isSmooth hp).gradient_comp_proj y

/-- **The covariant derivative commutes with the partial derivatives in the parameter.** -/
theorem IsSmoothFamily.fderiv_deriv [FiniteDimensional ℝ V] [I.Boundaryless] (hU : IsOpen U)
    (hf : F.IsSmoothFamily U f) (hp : p ∈ U) (w : P) (i : Fin n) (x : X) :
    _root_.fderiv ℝ (fun q => F.deriv i (f q) x) p w =
      F.deriv i (fun y => _root_.fderiv ℝ (fun q => f q y) p w) x :=
  InstantonKnot.MetricBundle.IsSmoothFamily.fderiv_deriv hU hf hp w i (lift x)

end MetricBundle

section Parallel

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {f : P → X → V}

/-- Parallel linear maps carry smooth families to smooth families. -/
theorem IsParallel.isSmoothFamily {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L)
    (hf : F.IsSmoothFamily U f) : F'.IsSmoothFamily U fun p x => L (f p x) :=
  InstantonKnot.IsParallel.isSmoothFamily hL hf

/-- Parallel pairings carry smooth families to smooth families. -/
theorem IsParallelPairing.isSmoothFamily [FiniteDimensional ℝ V'] {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    {g : P → X → V'} (hB : IsParallelPairing F F' F'' B) (hf : F.IsSmoothFamily U f)
    (hg : F'.IsSmoothFamily U g) : F''.IsSmoothFamily U fun p x => B (f p x) (g p x) :=
  InstantonKnot.IsParallelPairing.isSmoothFamily hB hf hg

end Parallel

end FurtherProofs.Orbifold
