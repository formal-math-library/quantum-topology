/-
Regular paths with finitely many rigid strips exist.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.KahlerConfined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.SquareZero
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.ConstantDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerRegular

/-!
# Regular paths exist

Two compact exact graded Lagrangian submanifolds of a Kähler submanifold that meet transversely have
a regular path of almost complex structures.  For every such path the rigid strips between two
common points are finite in number.

## Main results

* `SeidelSmith.exists_isRegularPath`
* `SeidelSmith.finite_rigidStrips_of_isRegularPath`
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer Set
open scoped ContDiff ENNReal Manifold

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- **Regular paths exist** for two compact exact graded Lagrangian submanifolds of a Kähler
submanifold that meet transversely. -/
theorem exists_isRegularPath (hι : @IsKahlerEmbedding E _ _ d M _ _ ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M, IsRegularPath ι J L₀ L₁ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨J, hJ, hreg⟩ := exists_isFloerPath_isRegularDisc hp hp' hι h₀ h₁ hc₀ hc₁ ht
  have hT := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 ht
  have hJT := isTamedPath_of_isFloerPath hι hJ h₀.2.2.1 h₁.2.2.1
  refine ⟨J, hJ, ht, fun x hx y hy φ u hu => ?_⟩
  refine hT.exists_isCutOutWithIndex hJT (isAlmostComplexPath_complexStructurePath hι) hx hy hu hp
    hp' ?_
  obtain ⟨-, hw, rfl, hol⟩ := hu
  by_cases hne : ∃ z z', u z ≠ u z'
  · exact hreg x y u ⟨hx, hy, hw, hol⟩ hne
  simp only [not_exists, not_not] at hne
  have hux : u = ContinuousMap.const _ x :=
    ContinuousMap.ext fun z => (hne z ⟨-Complex.I, by simp⟩).trans (hw.1 _ rfl)
  obtain rfl : x = y := by
    rw [← hw.2.1 ⟨Complex.I, by simp⟩ rfl, hux, ContinuousMap.const_apply]
  exact hux ▸ hT.isRegularDisc_const hJT hx hp hp'

/-- **The rigid strips of a regular path** between two common points are finite in number. -/
theorem finite_rigidStrips_of_isRegularPath (hι : @IsKahlerEmbedding E _ _ d M _ _ ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) (hη : IsVolumeFormOn (range ι) η)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsRegularPath ι J L₀ L₁) {x y : M}
    (hx : x ∈ ι ⁻¹' (L₀ ∩ L₁)) (hy : y ∈ ι ⁻¹' (L₀ ∩ L₁)) :
    (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite := by
  obtain ⟨θ, gα, gβ, K, hK⟩ := exists_isConfinedPair hι hJ.1 h₀ h₁ hc₀ hc₁ hJ.2.1
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree hι h₀ h₁ hJ.2.1
  exact hK.finite_rigidStrips_of_hasIndices (hasIndices_of_isRegularPath hι hη h₀ h₁ hJ hdeg)
    (isAlmostComplexPath_complexStructurePath hι) hx hy

end SeidelSmith
