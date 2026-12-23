/-
The surface of a Heegaard splitting as the surface of an extended surface.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.FurtherNotions.QuantumAction.ClosedSurface
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyBordism
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.CupPairing

/-!
# The surface of a splitting as an extended surface

The surface of a Heegaard splitting of the 3-sphere bounds the first handlebody, so its first
cohomology has a Lagrangian subspace.

## Main result

* `WRT.HeegaardSplitting.exists_extendedSurface`: an orientation-preserving diffeomorphism onto the
  surface of an extended surface.
-/

open scoped Manifold ContDiff
open BordismB

namespace WRT.HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

include s

/-- **The surface of a splitting underlies an extended surface**, up to an orientation-preserving
diffeomorphism. -/
theorem exists_extendedSurface : ∃ (S : ExtendedSurface) (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier),
    oF.Preserves S.surface.orientation e := by
  obtain ⟨S, e, he⟩ := s.exists_closedOrientedManifold
  obtain ⟨H, -⟩ := FurtherNotions.QuantumAction.exists_handlebody s S he
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing S
  obtain ⟨β₀, hβ₀, hL₀⟩ := ExtendedSurface.empty.isLagrangian
  exact ⟨⟨S, _, β, hβ, H.isLagrangianB_pushLagrangian hβ₀ hβ hL₀⟩, e, he⟩

end WRT.HeegaardSplitting
