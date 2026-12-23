/-
Graded Lagrangian submanifolds with a path of structures that the Kähler form tames.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.KahlerConfined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.SquareZero
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection

/-!
# Rigid strips of tamed structures

Between two transverse compact graded Lagrangian submanifolds there are finitely many rigid strips,
for every regular path of almost complex structures that the Kähler form tames.

## Main results

* `SeidelSmith.IsTamedStructure.isTamedPath_preimage`: the path is tamed for the submanifolds.
* `SeidelSmith.IsTamedStructure.finite_rigidStrips`: rigid strips are finite in number.
-/

open Set EmbeddedKahler FloerAnalysis.Orientation HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E} {K : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ E] in
/-- A tamed structure is a tamed path for two Lagrangian submanifolds. -/
theorem IsTamedStructure.isTamedPath_preimage (hJ : IsTamedStructure ι K J)
    (hι : IsKahlerEmbedding (d := d) ι) (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀)
    (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁) : IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J :=
  hJ.isTamedPath hι
    (fun _ hm _ hv _ hw => h₀.2.2.1 _ hm _ (differentialAt_mem_tangent hι hv) _
      (differentialAt_mem_tangent hι hw))
    fun _ hm _ hv _ hw => h₁.2.2.1 _ hm _ (differentialAt_mem_tangent hι hv) _
      (differentialAt_mem_tangent hι hw)

/-- **The rigid strips of a tamed structure** between two common points are finite in number. -/
theorem IsTamedStructure.finite_rigidStrips (hJ : IsTamedStructure ι K J) (hK : IsCompact K)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
    (hr : IsRegularFor J (ι ⁻¹' L₀) (ι ⁻¹' L₁)) {x y : M} (hx : x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁)
    (hy : y ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) : (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hT := hJ.isTamedPath_preimage hι h₀ h₁
  have hI := isAlmostComplexPath_complexStructurePath hι
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree hι h₀ h₁ ht
  obtain ⟨θ, gα, gβ, K', hC⟩ := exists_isConfinedPair_of_pos hι hT hJ.pos hK hJ.eq_complexStructure
    h₀ h₁ hc₀ hc₁ ht
  exact hC.finite_rigidStrips_of_hasIndices (hC.straight.hasIndices hT hI
    (isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2)
    (fun z hz => exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hz (hdeg z hz)) hr)
    hI hx hy

end SeidelSmith
