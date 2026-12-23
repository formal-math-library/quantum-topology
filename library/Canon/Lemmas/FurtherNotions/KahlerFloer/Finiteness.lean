/-
The Floer complex of two compact Lagrangian submanifolds of a Kähler submanifold.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.Lemmas.FurtherNotions.KahlerFloer.FlowImage
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists

/-!
# Compactness of Floer data

Data for the Floer cohomology of two compact graded exact Lagrangian submanifolds have finitely many
generators and finitely many rigid strips between any two of them, and the square of the
differential is zero.

## Main results

* `FurtherNotions.KahlerFloer.finite_inter`, `FurtherNotions.KahlerFloer.finite_generator`
* `FurtherNotions.KahlerFloer.finite_rigidStrips`
* `FurtherNotions.KahlerFloer.differential_comp_self`
-/

open Set EmbeddedKahler SeidelSmith
open scoped Manifold

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} (D : FloerData Y η L₀ θ₀ L₁ θ₁)

/-- The second submanifold after the isotopy is compact, graded and exact Lagrangian. -/
theorem exists_isGradedLagrangian :
    IsCompact (D.flow 1 '' L₁) ∧ ∃ θ, IsGradedLagrangian (range D.ι) η (D.flow 1 '' L₁) θ ∧
      ∀ y ∈ L₁, θ (D.flow 1 y) = D.grading y 1 := by
  have := D.finiteDimensional
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hL := D.isGradedLagrangian_snd
  rw [← D.range_eq] at hL
  exact exists_isGradedLagrangian_flow D.isKahlerEmbedding
    (D.range_eq.symm ▸ D.isHamiltonianFlow :
      IsHamiltonianFlow (range D.ι) D.hamiltonian D.flow) hL D.isCompact_snd
    (D.continuousOn_grading.comp (f := fun y => (y, (1 : ℝ))) (by fun_prop) fun y hy => ⟨hy, h1⟩)
    fun y hy => D.hasSquaredPhase y hy 1 h1

/-- **The generators are finite in number.** -/
theorem finite_inter : (L₀ ∩ D.flow 1 '' L₁).Finite := by
  have := D.finiteDimensional
  obtain ⟨hc, θ, hθ, -⟩ := exists_isGradedLagrangian D
  exact finite_inter_of_transverse D.isGradedLagrangian_fst.2.1 hθ.2.1 D.isCompact_fst hc
    D.isRegularPath.2.1

/-- The type of the generators is finite. -/
theorem finite_generator : Finite D.Generator :=
  ((finite_inter D).preimage D.isKahlerEmbedding.1.isEmbedding.injective.injOn).to_subtype

/-- **The rigid strips between two generators are finite in number**, up to translation. -/
theorem finite_rigidStrips {x y : D.M} (hx : x ∈ D.firstSet ∩ D.secondSet)
    (hy : y ∈ D.firstSet ∩ D.secondSet) :
    (rigidStrips D.J D.firstSet D.secondSet x y).Finite := by
  have := D.finiteDimensional
  obtain ⟨hc, θ, hθ, -⟩ := exists_isGradedLagrangian D
  have h₀ := D.isGradedLagrangian_fst
  have hη := D.isVolumeFormOn
  rw [← D.range_eq] at h₀ hη
  exact finite_rigidStrips_of_isRegularPath D.isKahlerEmbedding h₀ hθ D.isCompact_fst hc hη
    D.isRegularPath hx hy

/-- **The square of the differential is zero.** -/
theorem differential_comp_self : D.differential ∘ₗ D.differential = 0 := by
  have := D.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨hc, θ, hθ, -⟩ := exists_isGradedLagrangian D
  have h₀ := D.isGradedLagrangian_fst
  have hη := D.isVolumeFormOn
  rw [← D.range_eq] at h₀ hη
  obtain ⟨ϑ, gα, gβ, K, hC⟩ := exists_isConfinedPair (η := η) D.isKahlerEmbedding D.isRegularPath.1
    h₀ hθ D.isCompact_fst hc D.isRegularPath.2.1
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree D.isKahlerEmbedding h₀ hθ D.isRegularPath.2.1
  exact hC.discDifferential_comp_self
    (hasIndices_of_isRegularPath D.isKahlerEmbedding hη h₀ hθ D.isRegularPath hdeg)
    (isAlmostComplexPath_complexStructurePath D.isKahlerEmbedding)

end FurtherNotions.KahlerFloer
