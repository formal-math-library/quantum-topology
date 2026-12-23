/-
Homeomorphisms of sutured manifolds.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Sutured.Basic

/-!
# Homeomorphisms of sutured manifolds

## Main definition

* `InstantonKnot.IsSuturedHomeomorph γ γ' μ e r`: an oriented homeomorphism that carries the annuli
  to the annuli, `R₊` to `R₊` and `R₋` to `R₋`.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}
  {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli} {r : Fin γ.numAnnuli → Circle ≃ₜ Circle}

/-- The homeomorphism `μ` carries the sutured manifold `γ` to `γ'`, with orientations.  It carries
the annulus `i` to the annulus `e i` by the map `r i` of the circle. -/
structure IsSuturedHomeomorph (γ : SuturedManifold o) (γ' : SuturedManifold o') (μ : M ≃ₜ M')
    (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (r : Fin γ.numAnnuli → Circle ≃ₜ Circle) : Prop where
  homeomorphPreserves : o.HomeomorphPreserves o' μ
  apply_collar : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, μ (γ.collar i (z, t)) = γ'.collar (e i) (r i z, t)
  image_rPlus : μ '' γ.rPlus = γ'.rPlus
  image_rMinus : μ '' γ.rMinus = γ'.rMinus

namespace IsSuturedHomeomorph

theorem refl (γ : SuturedManifold o) :
    IsSuturedHomeomorph γ γ (.refl M) (.refl _) fun _ => .refl Circle :=
  ⟨Manifold.Orientation.homeomorphPreserves_id o, fun _ _ _ _ => rfl, image_id _, image_id _⟩

theorem trans {M'' : Type*} [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace 3) M'']
    [IsManifold (𝓡∂ 3) ∞ M''] [CompactSpace M''] [T2Space M'']
    {o'' : Manifold.Orientation (𝓡∂ 3) M''} {γ'' : SuturedManifold o''} {μ' : M' ≃ₜ M''}
    {e' : Fin γ'.numAnnuli ≃ Fin γ''.numAnnuli} {r' : Fin γ'.numAnnuli → Circle ≃ₜ Circle}
    (h : IsSuturedHomeomorph γ γ' μ e r) (h' : IsSuturedHomeomorph γ' γ'' μ' e' r') :
    IsSuturedHomeomorph γ γ'' (μ.trans μ') (e.trans e') fun i => (r i).trans (r' (e i)) where
  homeomorphPreserves := h.homeomorphPreserves.trans_of_isInteriorPoint h'.homeomorphPreserves
    fun x hx => (Brouwer.image_interior_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) μ).subset ⟨x, hx, rfl⟩
  apply_collar i z t ht := (congrArg μ' (h.apply_collar i z t ht)).trans
    (h'.apply_collar (e i) (r i z) t ht)
  image_rPlus := (image_comp μ' μ _).trans (by rw [h.image_rPlus, h'.image_rPlus])
  image_rMinus := (image_comp μ' μ _).trans (by rw [h.image_rMinus, h'.image_rMinus])

theorem apply_mem_rPlus (h : IsSuturedHomeomorph γ γ' μ e r) (x : M) :
    μ x ∈ γ'.rPlus ↔ x ∈ γ.rPlus := by
  rw [← h.image_rPlus, μ.injective.mem_set_image]

theorem apply_mem_rMinus (h : IsSuturedHomeomorph γ γ' μ e r) (x : M) :
    μ x ∈ γ'.rMinus ↔ x ∈ γ.rMinus := by
  rw [← h.image_rMinus, μ.injective.mem_set_image]

theorem image_annuli (h : IsSuturedHomeomorph γ γ' μ e r) : μ '' γ.annuli = γ'.annuli := by
  rw [SuturedManifold.annuli, SuturedManifold.annuli, image_iUnion]
  refine iUnion_congr_of_surjective e e.surjective fun i => ?_
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz⟩ := (r i).surjective w.1
    exact ⟨γ.collar i (z, w.2), ⟨(z, w.2), hw, rfl⟩, by rw [h.apply_collar i z _ hw, hz]⟩
  · rintro ⟨-, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(r i w.1, w.2), hw, (h.apply_collar i w.1 w.2 hw).symm⟩

/-- If each component of the boundary of the first manifold meets an annulus, so it is with the
second. -/
theorem meets_annuli (h : IsSuturedHomeomorph γ γ' μ e r) (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ∀ x ∈ (𝓡∂ 3).boundary M',
      (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty := by
  rw [← Brouwer.image_boundary_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) μ, ← h.image_annuli]
  rintro - ⟨x, hx, rfl⟩
  rw [← μ.image_connectedComponentIn hx, ← image_inter μ.injective]
  exact (hb x hx).image μ

end IsSuturedHomeomorph

end FurtherProofs.InstantonKnot
