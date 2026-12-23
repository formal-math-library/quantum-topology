import Canon.Bridge.Proofs.KneserMilnor.TopShrink
import Canon.InstantonFloer.SplitCobordism

/-!
# Connected sums along given balls

The proof of the theorem of Kneser and Milnor works with connected sums `A # B = P` of oriented
topological three-manifolds whose coordinates `i₁`, `i₂` and maps `j₁`, `j₂` are given
(`KneserMilnor.IsSumBy`).  They are the presentations of the official connected sums
`TopManifold.IsConnectedSum`.  The official `SingularInstanton.IsSumAlongBalls` is the smooth notion
without orientations: where all three manifolds have smooth structures, the two differ by the
smoothness of the four maps on one side and the orientations on the other.

## Main results

* `Published2.Links.KneserMilnor.isConnectedSum_iff`: an oriented three-manifold is a connected sum
  exactly when it has such a presentation.
* `Published2.Links.KneserMilnor.isSumAlongBalls_iff`: the comparison with the smooth notion.
-/

open Set TopManifold Topology

open scoped Manifold ContDiff

universe u

namespace Published2.Links.KneserMilnor

/-- The oriented topological three-manifold `P` is a connected sum of `A` and `B` exactly when it is
one by some coordinates and maps in the sense of the proofs. -/
theorem isConnectedSum_iff {A B P : OrientedManifold.{u} 3} :
    IsConnectedSum A B P ↔ ∃ (i₁ : EuclideanSpace ℝ (Fin 3) → A.carrier)
      (i₂ : EuclideanSpace ℝ (Fin 3) → B.carrier) (j₁ : A.carrier → P.carrier)
      (j₂ : B.carrier → P.carrier), _root_.KneserMilnor.IsSumBy i₁ i₂ j₁ j₂ :=
  ⟨_root_.KneserMilnor.exists_isSumBy, fun ⟨_, _, _, _, h⟩ => h.isConnectedSum⟩

/-- An injective local diffeomorphism on an open set is an open embedding of it. -/
theorem isOpenEmbedding_domRestrict {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {f : M → N} {U : Set M} (hU : IsOpen U) (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U)
    (hi : InjOn f U) : IsOpenEmbedding (U.domRestrict f) := by
  have h := hf.isLocalHomeomorphOn
  refine .of_continuous_injective_isOpenMap h.continuousOn.domRestrict
    (injOn_iff_injective.1 hi) ?_
  refine IsOpenMap.of_nhds_le fun x => ?_
  rw [domRestrict_eq, ← Filter.map_map, hU.isOpenEmbedding_subtypeVal.map_nhds_eq,
    h.map_nhds_eq x.2]
  exact le_rfl

/-- For smooth three-manifolds the official presentations of connected sums whose maps preserve the
orientations are the presentations of the proofs whose coordinates and maps are local
diffeomorphisms, the maps away from the centres of the balls. -/
theorem isSumAlongBalls_iff {A B P : OrientedManifold.{u} 3}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A.carrier]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B.carrier]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier] {i₁ : EuclideanSpace ℝ (Fin 3) → A.carrier}
    {i₂ : EuclideanSpace ℝ (Fin 3) → B.carrier} {j₁ : A.carrier → P.carrier}
    {j₂ : B.carrier → P.carrier} :
    SingularInstanton.IsSumAlongBalls i₁ i₂ j₁ j₂ ∧
        A.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ ∧
        B.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ ↔
      _root_.KneserMilnor.IsSumBy i₁ i₂ j₁ j₂ ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁ ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₂ ∧
        IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₁ {i₁ 0}ᶜ ∧
        IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₂ {i₂ 0}ᶜ := by
  have := A.isTopologicalManifold.2.1
  have := B.isTopologicalManifold.2.1
  constructor
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, o₁, o₂⟩
    exact ⟨⟨.of_continuous_injective_isOpenMap h₁.isLocalHomeomorph.continuous h₂ h₁.isOpenMap,
      .of_continuous_injective_isOpenMap h₃.isLocalHomeomorph.continuous h₄ h₃.isOpenMap,
      isOpenEmbedding_domRestrict isOpen_compl_singleton h₅ h₆,
      isOpenEmbedding_domRestrict isOpen_compl_singleton h₇ h₈, o₁, o₂, h₉, h₁₀, h₁₁⟩, h₁, h₃, h₅, h₇⟩
  · rintro ⟨h, h₁, h₃, h₅, h₇⟩
    exact ⟨⟨h₁, h.chart₁.injective, h₃, h.chart₂.injective, h₅, h.injOn₁, h₇, h.injOn₂, h.cover,
      h.meet, h.glue⟩, h.preserves₁, h.preserves₂⟩

end Published2.Links.KneserMilnor
