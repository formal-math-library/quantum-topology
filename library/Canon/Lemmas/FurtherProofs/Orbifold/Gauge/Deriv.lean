/-
Covariant derivatives of sections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves

/-!
# Covariant derivatives of sections over an orbifold

Differentiability and covariant derivatives of a section at a point are those on the manifold at the
chosen point over it, so they obey the same rules.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.trivial`: the trivial bundle.
* `FurtherProofs.Orbifold.IsParallel`, `FurtherProofs.Orbifold.IsParallelPairing`: linear and
  bilinear maps of the fibres which commute with the gauges and the connections.

## Main result

* `FurtherProofs.Orbifold.IsParallelPairing.deriv`: the Leibniz rule.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']

namespace MetricBundle

variable (F : MetricBundle T V) {f g : X → V} {x : X} {i : Fin n} {φ : X → ℝ}

variable (T V) in
/-- The trivial bundle. -/
@[simps]
def trivial : MetricBundle T V where
  cover := InstantonKnot.MetricBundle.trivial T.cover V
  turn_carry _ _ := rfl
  form_carry _ _ _ := rfl

theorem isSmooth_trivial : (trivial T V).IsSmooth f ↔ IsSmoothFunction I f :=
  InstantonKnot.MetricBundle.isSmooth_trivial

theorem isDiffAt_trivial :
    (trivial T V).IsDiffAt f x ↔ IsDiffFunctionAt I f x := Iff.rfl

theorem deriv_trivial (i : Fin n) (f : X → V) (x : X) :
    (trivial T V).deriv i f x = T.frameDeriv i f x :=
  InstantonKnot.MetricBundle.deriv_trivial _ _ _

variable {F}

theorem IsSmooth.isDiffAt (hf : F.IsSmooth f) (x : X) : F.IsDiffAt f x :=
  (hf.isSmoothAt x).isDiffAt

theorem IsDiffAt.lift (hf : F.IsDiffAt f x) :
    F.cover.IsDiffAt (f ∘ proj) (OrbifoldSpace.lift x) :=
  ContMDiffAt.mdifferentiableAt hf one_ne_zero

theorem isSmooth_zero : F.IsSmooth 0 := InstantonKnot.MetricBundle.isSmooth_zero

theorem IsSmooth.add (hf : F.IsSmooth f) (hg : F.IsSmooth g) : F.IsSmooth fun x => f x + g x :=
  InstantonKnot.MetricBundle.IsSmooth.add hf hg

theorem IsDiffAt.add (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.IsDiffAt (fun x => f x + g x) x :=
  (ContMDiffAt.add hf hg).congr_of_eventuallyEq (.of_forall fun _ => map_add _ _ _)

theorem IsDiffAt.neg (hf : F.IsDiffAt f x) : F.IsDiffAt (fun x => -f x) x :=
  (ContMDiffAt.neg hf).congr_of_eventuallyEq (.of_forall fun _ => map_neg _ _)

theorem IsDiffAt.sub (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.IsDiffAt (fun x => f x - g x) x :=
  (ContMDiffAt.sub hf hg).congr_of_eventuallyEq (.of_forall fun _ => map_sub _ _ _)

theorem deriv_add (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.deriv i (fun y => f y + g y) x = F.deriv i f x + F.deriv i g x :=
  InstantonKnot.MetricBundle.deriv_add hf.lift hg.lift

end MetricBundle

/-- A linear map of the fibres which commutes with the gauges and the connections. -/
def IsParallel (F : MetricBundle T V) (F' : MetricBundle T V') (L : V →ₗ[ℝ] V') : Prop :=
  InstantonKnot.IsParallel F.cover F'.cover L

/-- A bilinear map of the fibres which commutes with the gauges and the connections. -/
def IsParallelPairing (F : MetricBundle T V) (F' : MetricBundle T V') (F'' : MetricBundle T V'')
    (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') : Prop :=
  InstantonKnot.IsParallelPairing F.cover F'.cover F''.cover B

variable {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f : X → V}
  {g : X → V'} {x : X}

/-- The product of a function and a section. -/
theorem MetricBundle.isParallelPairing_smul (F : MetricBundle T V) :
    IsParallelPairing (MetricBundle.trivial T ℝ) F F (LinearMap.lsmul ℝ V) :=
  F.cover.isParallelPairing_smul

/-- The inner product of two sections. -/
theorem MetricBundle.isParallelPairing_inner (F : MetricBundle T V) :
    IsParallelPairing F F (MetricBundle.trivial T ℝ) (innerₗ V) :=
  F.cover.isParallelPairing_inner

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V'']

namespace IsParallel

variable {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L)
include hL

theorem isSmooth (hf : F.IsSmooth f) : F'.IsSmooth fun x => L (f x) :=
  InstantonKnot.IsParallel.isSmooth hL hf

omit [FiniteDimensional ℝ V'] in
theorem isDiffAt (hf : F.IsDiffAt f x) : F'.IsDiffAt (fun x => L (f x)) x :=
  (L.toContinuousLinearMap.contMDiff.contMDiffAt.comp _ hf).congr_of_eventuallyEq
    (InstantonKnot.IsParallel.read_eventuallyEq hL (T.cover.mem_source_index _) _)

omit [FiniteDimensional ℝ V'] in
/-- Parallel linear maps commute with covariant derivatives. -/
theorem deriv (hf : F.IsDiffAt f x) (i : Fin n) :
    F'.deriv i (fun y => L (f y)) x = L (F.deriv i f x) :=
  InstantonKnot.IsParallel.deriv hL hf.lift i

end IsParallel

namespace IsParallelPairing

variable {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
include hB

theorem isSmooth (hf : F.IsSmooth f) (hg : F'.IsSmooth g) :
    F''.IsSmooth fun x => B (f x) (g x) :=
  InstantonKnot.IsParallelPairing.isSmooth hB hf hg

omit [FiniteDimensional ℝ V''] in
theorem isDiffAt (hf : F.IsDiffAt f x) (hg : F'.IsDiffAt g x) :
    F''.IsDiffAt (fun x => B (f x) (g x)) x :=
  (B.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contDiffAt.comp_contMDiffAt
    (ContMDiffAt.prodMk_space hf hg)).congr_of_eventuallyEq
      (InstantonKnot.IsParallelPairing.read_eventuallyEq hB (T.cover.mem_source_index _) _ _)

omit [FiniteDimensional ℝ V''] in
/-- **The Leibniz rule.** -/
theorem deriv (hf : F.IsDiffAt f x) (hg : F'.IsDiffAt g x) (i : Fin n) :
    F''.deriv i (fun y => B (f y) (g y)) x =
      B (F.deriv i f x) (g x) + B (f x) (F'.deriv i g x) := by
  have h := InstantonKnot.IsParallelPairing.deriv hB hf.lift hg.lift i
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h

end IsParallelPairing

namespace MetricBundle

variable {g : X → V} {i : Fin n} {φ : X → ℝ}

theorem IsSmooth.smul (hφ : IsSmoothFunction I φ) (hf : F.IsSmooth f) :
    F.IsSmooth fun x => φ x • f x :=
  F.isParallelPairing_smul.isSmooth (isSmooth_trivial.2 hφ) hf

theorem IsDiffAt.smul (hφ : IsDiffFunctionAt I φ x) (hf : F.IsDiffAt f x) :
    F.IsDiffAt (fun x => φ x • f x) x := F.isParallelPairing_smul.isDiffAt hφ hf

theorem deriv_smul (hφ : IsDiffFunctionAt I φ x) (hf : F.IsDiffAt f x) :
    F.deriv i (fun y => φ y • f y) x = T.frameDeriv i φ x • f x + φ x • F.deriv i f x := by
  have h := F.isParallelPairing_smul.deriv (isDiffAt_trivial.2 hφ) hf i
  rwa [deriv_trivial] at h

theorem IsSmooth.const_smul (hf : F.IsSmooth f) (c : ℝ) : F.IsSmooth fun x => c • f x :=
  hf.smul contMDiff_const

theorem deriv_const_smul (hf : F.IsDiffAt f x) (c : ℝ) :
    F.deriv i (fun y => c • f y) x = c • F.deriv i f x :=
  InstantonKnot.MetricBundle.deriv_const_smul hf.lift c

theorem IsSmooth.neg (hf : F.IsSmooth f) : F.IsSmooth fun x => -f x :=
  InstantonKnot.MetricBundle.IsSmooth.neg hf

theorem deriv_neg (hf : F.IsDiffAt f x) : F.deriv i (fun y => -f y) x = -F.deriv i f x :=
  InstantonKnot.MetricBundle.deriv_neg hf.lift

theorem IsSmooth.sub (hf : F.IsSmooth f) (hg : F.IsSmooth g) : F.IsSmooth fun x => f x - g x :=
  InstantonKnot.MetricBundle.IsSmooth.sub hf hg

theorem deriv_sub (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.deriv i (fun y => f y - g y) x = F.deriv i f x - F.deriv i g x :=
  InstantonKnot.MetricBundle.deriv_sub hf.lift hg.lift

theorem IsSmooth.contMDiff_inner (hf : F.IsSmooth f) (hg : F.IsSmooth g) :
    IsSmoothFunction I fun x => ⟪f x, g x⟫ :=
  InstantonKnot.MetricBundle.IsSmooth.contMDiff_inner hf hg

/-- **The connection is metric.** -/
theorem frameDeriv_inner (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    T.frameDeriv i (fun y => ⟪f y, g y⟫) x = ⟪F.deriv i f x, g x⟫ + ⟪f x, F.deriv i g x⟫ := by
  have h := F.isParallelPairing_inner.deriv hf hg i
  rwa [deriv_trivial] at h

end MetricBundle

end FurtherProofs.Orbifold
