/-
Handle maps exist on the 2-handlebodies of a framed link and on no other manifold.
-/
import Canon.Lasagna.Cable

/-!
# Handle maps and 2-handlebodies

## Main results

* `Lasagna.exists_isHandleMaps_iff`: a manifold is the 2-handlebody of a framed link exactly when
  it has handle maps for a tube that frames the link.
-/

open scoped Manifold ContDiff
open Metric

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [IsManifold I 1 W] (o : Manifold.Orientation I W) {n : ℕ}

/-- **Handle maps exhibit 2-handlebodies**: a smooth manifold has handle maps for some tube whose
parallels have the linking numbers `L.framing i` with the components exactly when it is the
2-handlebody of the framed link `L`. -/
theorem exists_isHandleMaps_iff
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ (T : Knot.Tube L.toLink) (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧ IsHandleMaps o T g η) ↔
      Kirby.IsTwoHandlebody L W o := by
  constructor
  · rintro ⟨T, g, η, hT, φ, h⟩
    exact ⟨inferInstance, T, hT, φ, g, η, h⟩
  · rintro ⟨-, T, hT, φ, g, η, h⟩
    exact ⟨T, g, η, hT, φ, h⟩

end Lasagna
