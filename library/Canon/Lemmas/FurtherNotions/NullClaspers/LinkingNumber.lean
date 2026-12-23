import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkingNumber
import Canon.FurtherNotions.LoopFiniteType

/-!
# Null claspers and linking numbers

In an integral homology sphere a loop in the complement of a knot is null-homologous there exactly
when its linking number with the knot is zero.  So a Y-graph is null for a knot exactly when its
leaves have linking number zero with the knot.

## Main results

* `FurtherTheorems.TorresFormula.isLinkingNumber_zero_iff`: linking number zero is the vanishing of the
  homology class.
* `FurtherNotions.isNullYGraph_iff_isLinkingNumber`: null Y-graphs by linking numbers.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- In an integral homology sphere a component of a link has linking number zero with another one
exactly when it is null-homologous in the complement of that component. -/
theorem isLinkingNumber_zero_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) :
    IsLinkingNumber o L i j 0 ↔ Manifold3.linkingHomology L h = 1 := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let γ : Path (Manifold3.linkingBase L h) (T.framingBase i) := PathConnectedSpace.somePath _ _
  refine ⟨fun h0 => ?_, fun h0 => ⟨hM, h, T, γ, hT, by rw [h0, map_one, zpow_zero]⟩⟩
  have h1 := h0.abelianizationCongr_linkingHomology h hT γ
  rw [zpow_zero] at h1
  exact EmbeddingLike.map_eq_one_iff.1 h1

end FurtherTheorems.TorresFormula

namespace FurtherNotions

open FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Null Y-graphs by linking numbers.**  In an integral homology sphere a Y-graph in the
complement of the knot `K` is null exactly when each of its leaves has linking number zero with `K`.
A leaf counts by its core, the circle round the hole of its annulus in a star chart. -/
theorem isNullYGraph_iff_isLinkingNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {K : Knot.Link (𝓡 3) M 1} (G : Clasper.GraphClasper o K.carrier) (hG : G.IsYGraph) :
    IsNullYGraph K G ↔ ∀ ends twist χ,
      Clasper.IsAtlas o K.carrier G.leaf G.diskLeaf G.node G.edge ends twist χ →
      ∀ (l : Fin G.numLeaves) (L : Knot.Link (𝓡 3) M 2), (∀ t, L 0 t = K 0 t) →
        (∀ t : ℝ, L 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) →
        IsLinkingNumber o L 0 1 0 := by
  have h0 : 0 < G.numNodes := by rw [hG.1]; exact Nat.one_pos
  have hA := (Clasper.GraphClasper.isAllowable_iff_of_isConnected hG.2.2.2).2 ⟨hG.2.2.1, h0⟩
  simp only [isLinkingNumber_zero_iff hM o _ (show (0 : Fin 2) ≠ 1 by decide)]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hG, hA, h0, h⟩⟩

end FurtherNotions
