/-
Neighbourhoods of a broken trajectory.
-/
import Canon.Lemmas.Links2.Proofs.Pregluing.Splice
import Canon.Published2.BrokenNeighbourhood

/-!
# Neighbourhoods of a broken trajectory

`FloerAnalysis.GLUB.IsNearBroken f₁ f₂ ε u` says that the map `u` of `(s, t)` is within less than
`ε` of the broken pair `(f₁, f₂)`, spliced at two times more than `1/ε` apart.  For all maps and all
real `ε` this means that `u` lies in the official `ε`-neighbourhood of the broken trajectory
`(f₁, f₂)`, `Published2.BrokenNeighbourhood.neighbourhood`; the one is written for maps of two
variables, the other for maps on the product.
-/

namespace Published2.Links.BrokenTrajectory

/-- A map is near the broken pair `(f₁, f₂)` in the sense of the gluing proofs exactly when it lies
in the official neighbourhood of that broken trajectory. -/
theorem isNearBroken_iff {σ X : Type*} [MetricSpace X] (f₁ f₂ u : σ → ℝ → X) (ε : ℝ) :
    FloerAnalysis.GLUB.IsNearBroken f₁ f₂ ε u ↔
      Function.uncurry u ∈ BrokenNeighbourhood.neighbourhood ε (Function.uncurry f₁)
        (Function.uncurry f₂) := by
  constructor
  · rintro ⟨a, b, δ, hδ, hab, h⟩
    exact ⟨a, b, (one_div ε).symm ▸ hab, δ, hδ, fun p => h p.1 p.2⟩
  · rintro ⟨a, b, hab, δ, hδ, h⟩
    exact ⟨a, b, δ, hδ, one_div ε ▸ hab, fun s t => h (s, t)⟩

end Published2.Links.BrokenTrajectory
