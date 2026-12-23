/-
Products of complex manifolds with charts in spaces of complex tuples.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# Products of complex manifolds

The product of complex manifolds with charts in `ℂ^d` and `ℂ^n` is a complex manifold with charts in
`ℂ^{d+n}`.

## Main results

* `SeidelSmith.instIsComplexManifoldJoined`: the product is a complex manifold.
-/

open Set HeegaardFloer FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

attribute [local instance] instChartedSpaceJoined

/-- The product is a complex manifold. -/
local instance instIsComplexManifoldJoined [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω B] : IsManifold 𝓘(ℂ, Fin (d + n) → ℂ) ω (M × B) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨φ, hφ, ψ, hψ, rfl⟩ ⟨φ', hφ', ψ', hψ', rfl⟩
  have h1 := (contDiffGroupoid ω 𝓘(ℂ, Fin d → ℂ)).compatible hφ hφ'
  have h2 := (contDiffGroupoid ω 𝓘(ℂ, Fin n → ℂ)).compatible hψ hψ'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h1 h2
  have h1' : ContDiffOn ℂ ω (fun x => φ' (φ.symm x)) (φ.target ∩ φ.symm ⁻¹' φ'.source) := by
    simpa [contDiffPregroupoid, Function.comp_def] using h1.1
  have h2' : ContDiffOn ℂ ω (fun x => ψ' (ψ.symm x)) (ψ.target ∩ ψ.symm ⁻¹' ψ'.source) := by
    simpa [contDiffPregroupoid, Function.comp_def] using h2.1
  refine (((joinSplitting d n).equiv.contDiff.comp_contDiffOn ((h1'.prodMap h2').comp
    (joinSplitting d n).equiv.symm.contDiff.contDiffOn (s := (joinEquiv d n).symm ⁻¹' _)
    fun x hx => hx)).congr fun x hx => rfl).mono fun x hx => ?_
  have hx' := hx.1
  simp only [modelWithCornersSelf_coe_symm, mem_preimage, id] at hx'
  exact ⟨⟨hx'.1.1, hx'.2.1⟩, ⟨hx'.1.2, hx'.2.2⟩⟩

end SeidelSmith
