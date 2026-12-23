/-
Families of embeddings of thickened surfaces are the smooth embeddings of their disjoint sum.
-/
import Canon.Lemmas.Homfly.SkeinPush
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Embeddings of a disjoint sum of thickened surfaces

## Main result

* `Homfly.isEmbeddingFamily_iff_isOpenEmbedding`: the families of maps along which links are pushed
  are the smooth embeddings of the disjoint sum that preserve the orientation.
-/

namespace Homfly

open Set Topology
open scoped ContDiff

/-- Maps `E i` of three-space form an embedding family exactly when together they are an embedding
of three-manifolds, from the disjoint sum of the thickened interiors of the `F i` into that of `F'`,
and are smooth there with positive Jacobian. -/
theorem isEmbeddingFamily_iff_isOpenEmbedding {k : ℕ} {F : Fin k → Set ℂ} {F' : Set ℂ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsEmbeddingFamily F F' E ↔ ∃ f : (Σ i, thickening (F i)) → thickening F',
      IsOpenEmbedding f ∧ (∀ x, f x = E x.1 x.2) ∧ ∀ i, ContDiffOn ℝ ∞ (E i) (thickening (F i)) ∧
        ∀ p ∈ thickening (F i), 0 < (fderiv ℝ (E i) p).det := by
  refine ⟨fun h => ?_, fun ⟨f, hf, he, hs⟩ => ⟨fun i => (hs i).1, fun i p hp =>
    Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 ((hs i).2 p hp),
    fun i j p hp q hq e => ?_, fun i p hp => ?_⟩⟩
  · have hd := fun i p hp =>
      Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.1 (h.preservesAt i p hp)
    refine ⟨fun x => ⟨E x.1 x.2, h.mapsTo x.1 x.2.2⟩, .of_continuous_injective_isOpenMap
      (continuous_sigma fun i => (h.contDiffOn i).continuousOn.domRestrict.subtype_mk _)
      (fun ⟨i, p, hp⟩ ⟨j, q, hq⟩ e => ?_) (isOpenMap_sigma.2 fun i =>
        (isOpen_thickening F').isOpenEmbedding_subtypeVal.isOpenMap_iff.2
          (isOpenMap_iff_nhds_le.2 fun p => ?_)), fun _ => rfl, fun i => ⟨h.contDiffOn i, hd i⟩⟩
    · obtain ⟨rfl, rfl⟩ := h.eq_imp i j p hp q hq (congrArg Subtype.val e)
      rfl
    · have := ((h.contDiffAt i p.2).hasStrictFDerivAt (by simp)).map_nhds_eq_of_equiv
        (f' := (fderiv ℝ (E i) p).toContinuousLinearEquivOfDetNeZero (hd i p p.2).ne')
      rw [← (isOpen_thickening (F i)).isOpenEmbedding_subtypeVal.map_nhds_eq p,
        Filter.map_map] at this
      exact this.ge
  · have := hf.injective (a₁ := ⟨i, p, hp⟩) (a₂ := ⟨j, q, hq⟩) (Subtype.ext (by rw [he, he, e]))
    cases this
    exact ⟨rfl, rfl⟩
  · exact he ⟨i, p, hp⟩ ▸ (f ⟨i, p, hp⟩).2

end Homfly
