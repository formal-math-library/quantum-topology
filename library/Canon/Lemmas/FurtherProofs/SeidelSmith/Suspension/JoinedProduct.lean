/-
Products of manifolds with charts in spaces of complex tuples.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Products with joined charts

The product of manifolds with charts in `ℂ^d` and `ℂ^n` is a manifold with charts in `ℂ^{d+n}`:
its charts are the products of charts, followed by the isomorphism that joins two tuples.  The
identity is a diffeomorphism from the usual product structure, with this isomorphism as its
derivative at every point.

## Main definitions

* `SeidelSmith.joinEquiv d n`: two tuples put one after the other.
* `SeidelSmith.instChartedSpaceJoined`: the charts of the product.

## Main results

* `SeidelSmith.hasMFDerivAt_toJoined`, `SeidelSmith.hasMFDerivAt_ofJoined`: the derivatives.
* `SeidelSmith.contMDiff_toJoined`, `SeidelSmith.contMDiff_ofJoined`: smoothness.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- Two tuples put one after the other, as a linear isomorphism. -/
def joinEquiv (d n : ℕ) : ((Fin d → ℂ) × (Fin n → ℂ)) ≃L[ℝ] (Fin (d + n) → ℂ) :=
  { Fin.appendHomeomorph d n with
    toFun := fun v => Fin.append v.1 v.2
    map_add' := fun v w => funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    map_smul' := fun c v => funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }

variable {d n : ℕ}

@[simp] theorem joinEquiv_castAdd (v : (Fin d → ℂ) × (Fin n → ℂ)) (i : Fin d) :
    joinEquiv d n v (Fin.castAdd n i) = v.1 i :=
  Fin.append_left v.1 v.2 i

@[simp] theorem joinEquiv_natAdd (v : (Fin d → ℂ) × (Fin n → ℂ)) (i : Fin n) :
    joinEquiv d n v (Fin.natAdd d i) = v.2 i :=
  Fin.append_right v.1 v.2 i

/-- Joining tuples is complex linear. -/
theorem joinEquiv_smul (c : ℂ) (v : (Fin d → ℂ) × (Fin n → ℂ)) :
    joinEquiv d n (c • v) = c • joinEquiv d n v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace B]
  [ChartedSpace (Fin n → ℂ) B]

/-- The product of manifolds with charts in `ℂ^d` and `ℂ^n` has charts in `ℂ^{d+n}`. -/
local instance instChartedSpaceJoined : ChartedSpace (Fin (d + n) → ℂ) (M × B) where
  atlas := {c | ∃ φ ∈ atlas (Fin d → ℂ) M, ∃ ψ ∈ atlas (Fin n → ℂ) B,
    c = (φ.prod ψ).transHomeomorph (joinEquiv d n).toHomeomorph}
  chartAt p := ((chartAt (Fin d → ℂ) p.1).prod (chartAt (Fin n → ℂ) p.2)).transHomeomorph
    (joinEquiv d n).toHomeomorph
  mem_chart_source p := ⟨mem_chart_source _ p.1, mem_chart_source _ p.2⟩
  chart_mem_atlas p := ⟨_, chart_mem_atlas _ p.1, _, chart_mem_atlas _ p.2, rfl⟩

/-- The product is a smooth manifold. -/
local instance instIsManifoldJoined [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] : IsManifold 𝓘(ℝ, Fin (d + n) → ℂ) ∞ (M × B) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨φ, hφ, ψ, hψ, rfl⟩ ⟨φ', hφ', ψ', hψ', rfl⟩
  have h1 := (contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ)).compatible hφ hφ'
  have h2 := (contDiffGroupoid ∞ 𝓘(ℝ, Fin n → ℂ)).compatible hψ hψ'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h1 h2
  have h1' : ContDiffOn ℝ ∞ (fun x => φ' (φ.symm x)) (φ.target ∩ φ.symm ⁻¹' φ'.source) := by
    simpa [contDiffPregroupoid, Function.comp_def] using h1.1
  have h2' : ContDiffOn ℝ ∞ (fun x => ψ' (ψ.symm x)) (ψ.target ∩ ψ.symm ⁻¹' ψ'.source) := by
    simpa [contDiffPregroupoid, Function.comp_def] using h2.1
  refine (((joinEquiv d n).contDiff.comp_contDiffOn ((h1'.prodMap h2').comp
    (joinEquiv d n).symm.contDiff.contDiffOn (s := (joinEquiv d n).symm ⁻¹' _)
    fun x hx => hx)).congr fun x hx => rfl).mono fun x hx => ?_
  have hx' := hx.1
  simp only [modelWithCornersSelf_coe_symm, mem_preimage, id] at hx'
  exact ⟨⟨hx'.1.1, hx'.2.1⟩, ⟨hx'.1.2, hx'.2.2⟩⟩

/-- In the charts at a point the identity from the product structure joins tuples. -/
theorem writtenInCharts_toJoined (p : M × B) :
    extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p ∘
        (extChartAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) p).symm
      =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) p p)] joinEquiv d n := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) p]
    with x hx
  exact congrArg (joinEquiv d n)
    ((extChartAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) p).right_inv hx)

/-- In the charts at a point the identity to the product structure separates tuples. -/
theorem writtenInCharts_ofJoined (p : M × B) :
    extChartAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) p ∘
        (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p).symm
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p p)] (joinEquiv d n).symm := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, Fin (d + n) → ℂ)) p] with x hx
  exact (joinEquiv d n).injective (((extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) p).right_inv hx).trans
    ((joinEquiv d n).apply_symm_apply x).symm)

/-- The derivative of the identity from the product structure. -/
theorem hasMFDerivAt_toJoined (p : M × B) :
    HasMFDerivAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin (d + n) → ℂ)
      (fun q : M × B => q) p
      (joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ) :=
  ⟨continuousAt_id, ((joinEquiv d n).hasFDerivAt.congr_of_eventuallyEq
    (writtenInCharts_toJoined p)).hasFDerivWithinAt⟩

/-- The derivative of the identity to the product structure. -/
theorem hasMFDerivAt_ofJoined (p : M × B) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + n) → ℂ) (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ))
      (fun q : M × B => q) p
      ((joinEquiv d n).symm : (Fin (d + n) → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin n → ℂ)) :=
  ⟨continuousAt_id, ((joinEquiv d n).symm.hasFDerivAt.congr_of_eventuallyEq
    (writtenInCharts_ofJoined p)).hasFDerivWithinAt⟩

/-- The identity from the product structure is smooth. -/
theorem contMDiff_toJoined :
    ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin (d + n) → ℂ) ∞
      (fun q : M × B => q) := fun p =>
  contMDiffAt_iff.2 ⟨continuousAt_id, ((joinEquiv d n).contDiff.contDiffAt.congr_of_eventuallyEq
    (writtenInCharts_toJoined p)).contDiffWithinAt⟩

/-- The identity to the product structure is smooth. -/
theorem contMDiff_ofJoined :
    ContMDiff 𝓘(ℝ, Fin (d + n) → ℂ) (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) ∞
      (fun q : M × B => q) := fun p =>
  contMDiffAt_iff.2 ⟨continuousAt_id,
    ((joinEquiv d n).symm.contDiff.contDiffAt.congr_of_eventuallyEq
      (writtenInCharts_ofJoined p)).contDiffWithinAt⟩

end SeidelSmith
