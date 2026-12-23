import Canon.HeegaardFloer.Hat.Proofs.HolomorphicDisks
import Canon.HeegaardFloer.LSpace

/-!
# L-spaces and holomorphic disks

The hat Heegaard Floer homology of a closed oriented three-manifold is the homology of the complex
of holomorphic disks of any admissible diagram. By its dimension one sees whether the manifold is an
L-space.

## Main result

* `HeegaardFloer.isLSpace_iff_finrank_eq`
-/

open FloerAnalysis
open scoped Manifold ContDiff

namespace HeegaardFloer

/-- A closed connected oriented three-manifold `M` is an L-space if and only if `H₁(M; ℤ)` is finite
and the hat Heegaard Floer homology of `M`, defined by holomorphic disks, has as many dimensions as
`H₁(M; ℤ)` has elements. -/
theorem isLSpace_iff_finrank_eq {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    IsLSpace M ↔ 0 < Manifold3.firstHomologyOrder M ∧ ∀ V : ModuleCat.{0} (ZMod 2),
      IsTotalHatHomology o V → Module.finrank (ZMod 2) V = Manifold3.firstHomologyOrder M := by
  obtain ⟨V, -, hV, h⟩ := FlavourLevels.exists_isTotalHatHomology BDC.moveInputs o
  constructor
  · rintro ⟨h₀, W, _, _, hW, hWM⟩
    refine ⟨h₀, fun V' hV' => ?_⟩
    obtain ⟨e⟩ := h V' hV'
    obtain ⟨f⟩ := h (.of (ZMod 2) W) ((isHatHomology_iff_isTotalHatHomology o _).1 hW)
    exact (e.trans f.symm).finrank_eq.trans hWM
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀, V, inferInstance, inferInstance, (isHatHomology_iff_isTotalHatHomology o V).2 hV,
      h₁ V hV⟩

end HeegaardFloer
