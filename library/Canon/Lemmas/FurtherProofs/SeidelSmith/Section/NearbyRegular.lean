/-
Regular paths of complex structures near the given one.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.OpenTaming

/-!
# Regular paths near the complex structure

For two graded Lagrangians of an exact Kähler manifold there are regular paths of complex structures
arbitrarily near the given complex structure, which differ from it only near the intersection
points.

## Main results

* `SeidelSmith.exists_isRegularPath_near`
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer Set Filter
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- **Regular paths near the complex structure** exist, equal to it off a neighbourhood of the
intersection points. -/
theorem exists_isRegularPath_near (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) {L : Set M} (hL : IsCompact L)
    (hPL : ι ⁻¹' (L₀ ∩ L₁) ⊆ interior L) {J₀ : smoothEndomorphismPaths d M}
    (hJ₀ : J₀.1 = complexStructurePath M) {Q : smoothEndomorphismPaths d M → Prop}
    (hQ : ∀ᶠ J in 𝓝 J₀, Q J) :
    ∃ J : smoothEndomorphismPaths d M, IsRegularPath ι J.1 L₀ L₁ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ L, J.1 s x = complexStructure M x) ∧ Q J := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hI := isFloerPath_complexStructurePath hι
  obtain ⟨G, -, hGd, hG⟩ := exists_isGδ_dense_isRegularDisc hp hp' hι hI h₀.2.1 h₁.2.1 h₀.1 h₁.1
    h₀.2.2.1 h₁.2.2.1 hc₀.isClosed hc₁.isClosed
    (finite_inter_of_transverse h₀.2.1 h₁.2.1 hc₀ hc₁ ht) ht isOpen_interior hPL hL interior_subset
  let f : compatiblePaths (kahlerForm ι) (interior L) (complexStructurePath (d := d) M) →
    smoothEndomorphismPaths d M := fun J => ⟨J.1, J.2.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let I₀ : compatiblePaths (kahlerForm ι) (interior L) (complexStructurePath (d := d) M) :=
    ⟨_, mem_compatiblePaths_of_isFloerPath hI _⟩
  obtain ⟨J, hJQ, hJG⟩ := mem_closure_iff_nhds.1 (hGd I₀) _
    (hf.continuousAt.eventually (show ∀ᶠ J in 𝓝 (f I₀), Q J by
      rwa [show f I₀ = J₀ from Subtype.ext hJ₀.symm]))
  obtain ⟨hJ, hreg⟩ := hG J hJG
  refine ⟨f J, ⟨hJ, ht, fun x hx y hy φ u hu => ?_⟩, fun s hs x hx =>
    (J.2.2 s hs x).2 fun h => hx (interior_subset h), hJQ⟩
  have hT := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 ht
  have hJT := isTamedPath_of_isFloerPath hι hJ h₀.2.2.1 h₁.2.2.1
  refine hT.exists_isCutOutWithIndex hJT hI.1 hx hy hu hp hp' ?_
  obtain ⟨-, hw, rfl, hol⟩ := hu
  by_cases hne : ∃ z z', u z ≠ u z'
  · exact hreg x y u ⟨hx, hy, hw, hol⟩ hne
  simp only [not_exists, not_not] at hne
  have hux : u = ContinuousMap.const _ x :=
    ContinuousMap.ext fun z => (hne z ⟨-Complex.I, by simp⟩).trans (hw.1 _ rfl)
  obtain rfl : x = y := by
    rw [← hw.2.1 ⟨Complex.I, by simp⟩ rfl, hux, ContinuousMap.const_apply]
  exact hux ▸ hT.isRegularDisc_const hJT hx hp hp'

end SeidelSmith
