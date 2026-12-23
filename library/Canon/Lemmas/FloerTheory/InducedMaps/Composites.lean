/-
Composites of chain maps of moves are homotopy equivalences.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex

/-!
# Composites along chains of moves

Every property of chain maps that identities, inverses and composites keep and that the maps of
moves have is had by the composites.  So composites are homotopy equivalences once the maps of
moves are, and then the zero map of a vertex of genus zero with a generator is no composite.

## Main results

* `FloerTheory.InducedMaps.exists_isHomotopyInverse_of_composite`: composites are equivalences.
* `FloerTheory.InducedMaps.not_isChainMoveComposite_zero`: zero is none, in genus zero.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InducedMaps

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **Composites are homotopy equivalences** when the maps assigned to moves are. -/
theorem exists_isHomotopyInverse_of_composite
    (hmove : ∀ (a b : FloerVertex X f s) (μ : ElementaryMove a b) φ, μ.IsChainMap φ →
      ∃ ψ, a.IsHomotopyInverse b φ ψ)
    {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' φ) : ∃ ψ, n.IsHomotopyInverse n' φ ψ := by
  induction h with
  | refl n =>
    exact ⟨LinearMap.id, IsEquivariantChainMap.id, IsEquivariantChainMap.id,
      IsEquivariantChainMap.id.homotopic, IsEquivariantChainMap.id.homotopic⟩
  | move μ φ hφ => exact hmove _ _ μ φ hφ
  | symm _ ψ hψ _ => exact ⟨_, hψ.symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨k, hk⟩ := ih'
    exact ⟨_, hg.comp hk⟩

/-- In genus zero the zero map from a vertex with a generator has no homotopy inverse. -/
theorem not_exists_isHomotopyInverse_zero (n : FloerVertex X f s) (hn : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (i : f.levels) (n' : FloerVertex X f s) :
    ¬ ∃ ψ, n.IsHomotopyInverse n' 0 ψ := by
  rintro ⟨ψ, -, -, ⟨-, -, H, -, hH⟩, -⟩
  have h0 : n.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram hn n.path _ f.levels
  rw [h0, LinearMap.comp_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, zero_sub,
    neg_eq_zero] at hH
  have h1 : (Finsupp.single (x, i) (1 : ZMod 2) : n.diagram.spinGenerators s × f.levels →₀ ZMod 2)
      = 0 := LinearMap.congr_fun hH (Finsupp.single (x, i) 1)
  simp at h1

/-- **Zero is no composite** from a vertex of genus zero with a generator, when the maps assigned
to moves are homotopy equivalences. -/
theorem not_isChainMoveComposite_zero
    (hmove : ∀ (a b : FloerVertex X f s) (μ : ElementaryMove a b) φ, μ.IsChainMap φ →
      ∃ ψ, a.IsHomotopyInverse b φ ψ)
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) (x : n.diagram.spinGenerators s)
    (i : f.levels) (n' : FloerVertex X f s) : ¬ IsChainMoveComposite n n' 0 :=
  fun h => not_exists_isHomotopyInverse_zero n hn x i n'
    (exists_isHomotopyInverse_of_composite hmove h)

end FloerTheory.InducedMaps

end
