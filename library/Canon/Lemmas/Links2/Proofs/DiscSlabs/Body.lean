/-
Slabs in a body of a space, and the complement of the open slabs.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Published2.DiscSlabs

/-!
# Slabs in a body

The proofs on handlebodies consider slabs, which are a disc times an interval, in a compact
3-manifold `U` with boundary `F` that is a subset of a space.  These are the official slab systems
of `U` as a space of its own, and the complement of the open slabs is `U` cut along the discs.  The
discs of the proofs lie in the Euclidean plane, the official ones in the complex plane.

## Main definitions

* `Published2.Links.DiscSlabs.slabs e hU`: the slabs as maps into the body.

## Main results

* `Published2.Links.DiscSlabs.slabsInBody_iff`: slabs in a body are slab systems of the body.
* `Published2.Links.DiscSlabs.image_cut`: the complement of the slabs is the body cut along discs.
-/

open Set Metric Topology
open Manifold3 (complexClosedBallHomeomorph)

noncomputable section

namespace Published2.Links.DiscSlabs

theorem norm_complexClosedBallHomeomorph (z : closedBall (0 : ℂ) 1) :
    ‖(complexClosedBallHomeomorph z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

variable {X : Type*} [TopologicalSpace X] {m : ℕ}
  {e : Fin m → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → X} {U F : Set X}

/-- Slabs that lie in the subset `U`, as maps into `U`. -/
def slabs (e : Fin m → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → X) {U : Set X}
    (hU : ∀ i, range (e i) ⊆ U) (i : Fin m) (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) : U :=
  ⟨e i (complexClosedBallHomeomorph p.1, p.2), hU i (mem_range_self _)⟩

omit [TopologicalSpace X] in
/-- **Cutting along discs.** The points of the body `U` outside the open slabs are the official
`U` cut along the discs of the slabs. -/
theorem image_cut (hU : ∀ i, range (e i) ⊆ U) :
    Subtype.val '' Published2.DiscSlabs.cut (slabs e hU) = Canon.slabComplement e U := by
  ext x
  simp only [Published2.DiscSlabs.cut, Canon.slabComplement, Canon.slabInterior, mem_image,
    mem_compl_iff, mem_iUnion, mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    rintro ⟨i, w, hw, h⟩
    refine hx ⟨i, (complexClosedBallHomeomorph.symm w.1, w.2), hw, Subtype.ext ?_⟩
    simpa [slabs] using h
  · rintro ⟨hx, hx'⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rintro ⟨i, p, hp, h⟩
    exact hx' ⟨i, (complexClosedBallHomeomorph p.1, p.2), hp, congrArg Subtype.val h⟩

/-- **Slabs in a body.** The maps `e i` are slabs in the compact 3-manifold `U` with boundary `F`
exactly when `U` is a compact 3-manifold with boundary `F` and the slabs lie in `U` and are product
neighbourhoods of disjoint properly embedded discs of `U`. -/
theorem slabsInBody_iff : Canon.SlabsInBody e U F ↔
    TopManifold.IsTopologicalManifold 3 U ∧ IsCompact U ∧
      Subtype.val '' TopManifold.boundary 3 U = F ∧
      ∃ hU : ∀ i, range (e i) ⊆ U, Published2.DiscSlabs.IsSlabSystem (slabs e hU) := by
  have hrange (hU : ∀ i, range (e i) ⊆ U) (i : Fin m) :
      Subtype.val '' range (slabs e hU i) = range (e i) := by
    rw [← range_comp]
    exact (complexClosedBallHomeomorph.prodCongr (Homeomorph.refl _)).surjective.range_comp (e i)
  have hemb (hU : ∀ i, range (e i) ⊆ U) (i : Fin m) :
      IsEmbedding (slabs e hU i) ↔ IsEmbedding (e i) := by
    let φ := complexClosedBallHomeomorph.prodCongr (Homeomorph.refl (Icc (-1 : ℝ) 1))
    rw [← IsEmbedding.subtypeVal.of_comp_iff]
    refine ⟨fun h => ?_, fun h => h.comp φ.isEmbedding⟩
    convert h.comp φ.symm.isEmbedding using 1
    exact funext fun w => congrArg (e i) (φ.apply_symm_apply w).symm
  constructor
  · intro h
    have hM := TopManifold.IsTopologicalManifold.ofOther h.isManifold
    have hF : Subtype.val '' TopManifold.boundary 3 U = F := hM.boundary_eq_other ▸ h.boundary_eq
    refine ⟨hM, h.isCompact, hF, h.range_subset, inferInstance,
      fun i => (hemb _ i).2 (h.isEmbedding i), fun i j hij => ?_, fun i => Set.ext fun p => ?_⟩
    · refine (disjoint_image_iff Subtype.val_injective).1 ?_
      rw [hrange, hrange]
      exact h.disjoint hij
    · have := h.mem_iff i (complexClosedBallHomeomorph p.1, p.2)
      rw [norm_complexClosedBallHomeomorph, ← hF] at this
      exact Subtype.val_injective.mem_set_image.symm.trans this
  · rintro ⟨hM, hc, rfl, hU, h⟩
    refine ⟨hM.toOther, hc, by rw [hM.boundary_eq_other], fun i => (hemb hU i).1 (h.isEmbedding i),
      hU, fun i w => ?_, fun i j hij => ?_⟩
    · have := Set.ext_iff.1 (h.preimage_boundary i) (complexClosedBallHomeomorph.symm w.1, w.2)
      rw [mem_preimage, ← Subtype.val_injective.mem_set_image] at this
      simpa [slabs, ← norm_complexClosedBallHomeomorph] using this
    · have := (disjoint_image_iff Subtype.val_injective).2 (h.disjoint hij)
      rwa [hrange, hrange] at this

end Published2.Links.DiscSlabs
