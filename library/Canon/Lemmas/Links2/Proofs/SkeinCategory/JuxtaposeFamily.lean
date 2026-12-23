import Canon.Lemmas.RibbonGraph.Surface.PlaneInclusion
import Canon.Published2.SkeinCategory.InducedUnion

/-!
# Juxtaposition and embeddings of disjoint unions

For disjoint open parts of a surface the proofs put the objects and morphisms of the skein
categories of the parts beside each other.  This is the functor induced by the embedding of the
disjoint union of the parts in the surface.

## Main statements

* `Published2.Links.SkeinCategory.inducedUnion_id`: the functor induced by the inclusions of
  disjoint open parts is the juxtaposition.
-/

open CategoryTheory TopologicalSpace RibbonGraphB Published2.SkeinCategory
open scoped ContDiff Manifold

universe w v u

namespace Published2.Links.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The identity of a surface preserves the orientation. -/
theorem det_mfderiv_id_pos (p : M) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [mfderiv_id]
  show 0 < LinearMap.det (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  rw [LinearMap.det_id]
  exact one_pos

/-- **Juxtaposition is induced by an embedding.**  For finitely many open parts `V i` of a surface
without common points, the functor induced by the embedding of their disjoint union puts objects and
morphisms over the parts beside each other. -/
theorem inducedUnion_id {n : ℕ} {V : Fin n → Opens M} {U : Opens M} (hV : ∀ i, V i ≤ U)
    (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j)) :
    inducedUnion k θ (C := C) (fun _ => (id : M → M)) hV hdisj (fun _ _ hp => hp)
        (fun _ => Function.injective_id.injOn) (fun _ p _ => det_mfderiv_id_pos p) =
      SkeinCat.juxtaposeFamily k θ hV hdisj := by
  have h : ∀ i, SkeinCat.induced k θ (C := C) (id : M → M) (U := V i) (V := V i) (fun _ hp => hp)
      Function.injective_id.injOn (fun p _ => det_mfderiv_id_pos p) = 𝟭 _ := fun i =>
    (SkeinCat.induced_id k θ le_rfl contMDiff_id Function.injective_id det_mfderiv_id_pos _).trans
      (SkeinCat.inclusion_refl k θ _)
  unfold inducedUnion
  simp only [h]
  rfl

end Published2.Links.SkeinCategory
