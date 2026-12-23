import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Lemmas.Knot.TubeUnique

/-!
# Exteriors of links that are equivalent without orientations

* `Knot.Tube.nonempty_homeomorph_exterior_of_unorientedEquivalent`: the exterior depends only on
  the class of the link up to unoriented equivalence.
-/

open scoped Manifold

namespace Knot.Tube

variable {n : ℕ}

/-- Relabelling and reversing the components does not change the exterior of a tube. -/
theorem exterior_relabel_perm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Link (𝓡 3) M n} (T : Tube L)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (T.relabel σ.toEmbedding ε).exterior = T.exterior := by
  have h : ∀ j, (T.relabel σ.toEmbedding ε) j '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) =
      T (σ j) '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
    intro j
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨flipCLE (ε j) p, ?_, rfl⟩
      cases ε j <;> simpa using hp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨flipCLE (ε j) p, ?_, congrArg (T (σ j)) ?_⟩ <;> cases ε j <;> simp_all
  simp only [exterior, openTube, h]
  exact congrArg compl (σ.surjective.iUnion_comp fun i => T i '' _)

/-- Unoriented equivalent links of the sphere have homeomorphic exteriors. -/
theorem nonempty_homeomorph_exterior_of_unorientedEquivalent
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.UnorientedEquivalent L') (T : Tube L) (T' : Tube L') :
    Nonempty (↥T.exterior ≃ₜ ↥T'.exterior) := by
  obtain ⟨σ, ε, h⟩ := h
  obtain ⟨Φ, hΦ⟩ := h.exists_mapDiffeo_sphere
  obtain ⟨e⟩ := (T.relabel σ.toEmbedding ε).nonempty_homeomorph_exterior_mapDiffeo Φ
  have key : ∀ {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}, K = L' →
      ∀ T₁ : Tube K, Nonempty (T₁.exterior ≃ₜ T'.exterior) := by
    rintro _ rfl T₁
    exact T₁.nonempty_homeomorph_exterior T'
  exact ⟨(Homeomorph.setCongr (T.exterior_relabel_perm σ ε).symm).trans
    (e.trans (key hΦ ((T.relabel σ.toEmbedding ε).mapDiffeo Φ)).some)⟩

end Knot.Tube
