/-
Frames of the contact planes along a closed Reeb orbit.
-/
import Canon.Lemmas.EmbeddedContact.Index.NormalisedSection
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex

/-!
# Frames along an orbit

There is a smooth section `ψ` of the contact planes with `dα (ψ, J ψ) = 1` along a closed orbit.

## Main result

* `FarFloer.Taubes.exists_frame_of_mem_reebOrbits`
-/

open EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **There is a frame of the contact planes along a closed orbit**, of area one. -/
theorem exists_frame_of_mem_reebOrbits [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) {C : Set M}
    (hC : C ∈ reebOrbits α) :
    ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, α x (fun _ => ψ x) = 0) ∧
        ∀ y ∈ C, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1 := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isFrameOn_reebOrbits hα hn
  obtain ⟨ψ', h4, h5, -, h6, -⟩ := exists_normalised_section hα hJ h1 h2
    (isCompact_of_mem_reebOrbits hα hC) fun y hy => (h3 C hC y hy).2
  exact ⟨ψ', h4, h5, h6⟩

end FarFloer.Taubes
