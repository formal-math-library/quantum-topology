/-
Foliations that are the kernel of a Lipschitz form, and curves in the kernel of such a form.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowAtlas
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzForm
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Lipschitz foliations

A foliation with a flow atlas can be made the kernel of a Lipschitz form by the choice of a smooth
structure in which the lines of the atlas are the orbits of a smooth field.  The contact structures
near the foliation are found from this form.

## Main definitions

* `FurtherProofs.TautFoliation.IsLipschitzFoliation S Z α`: the foliation with the flow atlas `S`
  is the kernel of the Lipschitz form `α`.
* `FurtherProofs.TautFoliation.IsLegendrianStep α x y`: a short curve in the kernel of `α` joins
  `x` to `y`.
-/

open Set Manifold
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

/-- The foliation with the flow atlas `S` is the kernel of the Lipschitz form `α`, its leaves are
smooth, and `Z` is a smooth field along the lines of the atlas, upwards, with `α Z = 1`. -/
structure IsLipschitzFoliation (S : Set (OpenPartialHomeomorph M (Plane × Line)))
    (Z : (x : M) → TangentSpace (𝓡 3) x)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- The form is Lipschitz. -/
  isLipschitzAt : ∀ x, IsLipschitzAt α x
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M)
  /-- The form is one on the field. -/
  apply_eq_one : ∀ x, α x (fun _ => Z x) = 1
  /-- The leaf coordinates are smooth. -/
  contMDiffOn_fst : ∀ φ ∈ S, ContMDiffOn (𝓡 3) 𝓘(ℝ, Plane) ∞ (fun x => (φ x).1) φ.source
  /-- The field is along the lines. -/
  mfderiv_fst : ∀ φ ∈ S, ∀ x ∈ φ.source,
    mfderiv (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) x (Z x) = 0
  /-- The orbits of the field rise. -/
  strictMonoOn_snd : ∀ φ ∈ S, ∀ c : ℝ → M, ∀ t, IsMIntegralCurveAt c Z t → c t ∈ φ.source →
    ∃ δ > 0, StrictMonoOn (fun s => (φ (c s)).2 0) (Ioo (t - δ) (t + δ))
  /-- The leaves are smooth. -/
  contMDiffAt_plaque : ∀ φ ∈ S, ∀ p ∈ φ.target,
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡 3) ∞ (fun u => φ.symm (u, p.2)) p.1
  /-- The form vanishes on the leaves. -/
  apply_plaque : ∀ φ ∈ S, ∀ p ∈ φ.target, ∀ v : Plane,
    α (φ.symm p) (fun _ => mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, p.2)) p.1 v) = 0

/-- The points `x` and `y` are joined, in a chart, by a curve in the kernel of `α` whose projection
along a direction `n` off this kernel is straight. -/
def IsLegendrianStep (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x y : M) : Prop :=
  ∃ (c : M) (n e : Space3) (ζ ζ' : ℝ → ℝ), x ∈ (extChartAt (𝓡 3) c).source ∧
    y ∈ (extChartAt (𝓡 3) c).source ∧ ζ 0 = 0 ∧
    extChartAt (𝓡 3) c y = extChartAt (𝓡 3) c x + e + ζ 1 • n ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ζ (ζ' t) (Icc 0 1) t ∧
      extChartAt (𝓡 3) c x + t • e + ζ t • n ∈ (extChartAt (𝓡 3) c).target ∧
      formInChartB (𝓡 3) c α (extChartAt (𝓡 3) c x + t • e + ζ t • n) (fun _ => n) ≠ 0 ∧
      formInChartB (𝓡 3) c α (extChartAt (𝓡 3) c x + t • e + ζ t • n) (fun _ => e + ζ' t • n) = 0

end FurtherProofs.TautFoliation
