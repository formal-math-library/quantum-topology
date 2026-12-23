/-
The sum over the colours of the regions of the suspended tetrahedral graph.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Regions

/-!
# The sum over the colours of the regions

The six edges of the tetrahedron number the regions of the suspended tetrahedral graph in `ℝ⁶`:
the sum over the colours of the edges is one over the colours of the regions.

## Main results

* `FurtherTheory.SuspendedTetrahedron.finsum_regions`: the contractions over the suspended
  tetrahedral graph in `ℝ⁶`, summed over the colours of its regions.
-/

noncomputable section

namespace FurtherTheory.SuspendedTetrahedron

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow Geometry.SimplicialComplex
  Geometry.SimplicialComplex.ShadowModels SpineModels

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C] {ι : Type*} [Fintype ι] {V : ι → C} {r : ι → k}
  {θ : 𝟭 C ≅ 𝟭 C}

/-- **The sum over the colours of the six regions.**  The map `region` gives the regions of the
triangles. -/
theorem finsum_regions (hθ : IsRibbon θ) (hr : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (h0 : ∀ i, r i ≠ 0) (o : HomOrthogonal V)
    (hs : ∀ i (f : V i ⟶ V i), ∃ a : k, f = a • 𝟙 (V i))
    (hdec : ∀ Z : C, Nonempty (CategoryTheory.Semisimple.Decomposition V Z))
    (h1 : ∀ i, 𝟙 (V i) ≠ 0) {region : Finset (Fin 6 → ℝ) → Regions suspendedGraph.space}
    (hregion : ∀ t ∈ suspendedGraph.faces, t.card = 3 →
      (region t).1 = regionAt suspendedGraph.space (t.centroid ℝ id))
    (F : suspendedGraph.GermFrame) :
    ∑ᶠ φ : Regions suspendedGraph.space → ι, (∏ᶠ Y, ribbonScalarDim k θ (V (φ Y))) *
        vertexEdgeFactor k θ V r (regionOrientation isListed_suspendedGraph) F
          (fun t => φ (region t)) =
      (∑ i, ribbonScalarDim k θ (V i) ^ 2) ^ 3 := by
  have hc : ∀ t ∈ suspensionTriangles, regionsEquiv (region (t.image corner)) = edgeIndex t :=
    fun t ht => regionsEquiv_eq_edgeIndex ht (hregion _
      ((isListed_suspendedGraph.image_mem_faces t).2 ⟨by revert t; decide, t, ht, subset_rfl⟩)
      (by rw [Finset.card_image_of_injective _ corner_injective, card_suspensionTriangles t ht]))
  rw [← sum_vertexEdgeFactor isListed_suspendedGraph hθ hr h0 o hs hdec h1
    (c := fun t => regionsEquiv (region t)) hc F, ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective (fun φ i => φ (regionsEquiv.symm i))
    (regionsEquiv.arrowCongr (Equiv.refl ι)).bijective fun φ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [← finprod_eq_prod_of_fintype]
  exact congrArg (· * _) (finprod_eq_of_bijective _ regionsEquiv.bijective fun Y => by simp)

end FurtherTheory.SuspendedTetrahedron
