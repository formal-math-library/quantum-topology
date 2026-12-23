/-
Every foliation with a flow atlas is the kernel of a Lipschitz form in some smooth structure.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.HeightExists
import Canon.Lemmas.FurtherProofs.TautFoliation.Structure.LipschitzStructure

/-!
# Lipschitz structures exist

A compact three-manifold with a foliation that has a flow atlas has a smooth structure in which the
foliation is the kernel of a Lipschitz form.

## Main results

* `FurtherProofs.TautFoliation.exists_isLipschitzFoliation`: the structure and the form, which
  can be smooth near finitely many points.
-/

open Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

namespace FurtherProofs.TautFoliation

/-- A foliation with a flow atlas is the kernel of a Lipschitz form in some smooth structure.  The
form can be chosen to be a differential near finitely many points. -/
theorem exists_isLipschitzFoliation {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {F : CodimensionFoliation 3 1 M} {S : Set (OpenPartialHomeomorph M (Plane × Line))}
    (hS : IsFlowAtlas F S) {P : Set M} (hP : P.Finite) :
    ∃ (_ : ChartedSpace Space3 M) (_ : IsManifold (𝓡 3) ∞ M) (_ : Manifold.Orientation (𝓡 3) M)
      (Z : (x : M) → TangentSpace (𝓡 3) x)
      (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsLipschitzFoliation S Z α ∧
      ∀ p ∈ P, ∃ f : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f p ∧
        ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace (𝓡 3) x,
          α x (fun _ => v) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v := by
  obtain ⟨f, hf, hfP⟩ := exists_isHeight hS hP
  obtain ⟨_, _, o, Z, α, h, hα⟩ := hf.exists_isLipschitzFoliation hS
  exact ⟨_, _, o, Z, α, h, fun p hp => hα p (hfP p hp)⟩

end FurtherProofs.TautFoliation
