/-
The complex structure of the resolved conifold is admissible for counting curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Basic

/-!
# The complex structure of the resolved conifold is admissible

## Main result

* `FurtherProofs.OoguriVafa.IsComplexConifold.isConifoldStructure`: the complex structure of the
  resolved conifold is admissible for each of its Kähler forms.
-/

open ConifoldTransition Set SkeinCount
open scoped ContDiff Manifold

namespace FurtherProofs.OoguriVafa

/-- **The complex structure of the resolved conifold is admissible** for each Kähler form. -/
theorem IsComplexConifold.isConifoldStructure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (h : IsComplexConifold e J)
    {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hX : IsResolvedConifold η e σ) : IsConifoldStructure e σ J := by
  have hs := hX.isSmoothEmbedding
  obtain ⟨A, hA, ht, hc, hAe⟩ := exists_complexStructure hs hX.range_eq hX.isKahlerForm
    hX.form_apply
  obtain rfl : J = A := funext fun x => ContinuousLinearMap.ext fun v =>
    hs.isImmersion.injective_mfderiv (by simp) x ((h.mfderiv_apply x v).trans (hAe x v).symm)
  exact ⟨hA, ⟨η, hX⟩, ht, hc, exists_isCompact_of hs hX.range_eq (A := complexLinear)
    isCompact_empty (fun x _ => hAe x) (r := 0) fun y _ _ s _ v => complexLinear_flow s y v⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
