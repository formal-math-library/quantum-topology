/-
Flips of ideal triangulations of a marked surface and of its punctured surface.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.InteriorEdge
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipGluing
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SameCusps
import Canon.Surface.IdealTriangulation.ArcFlip

/-!
# Flips

A marked flip (`Canon.IdealTriangulation.IsMarkedFlip`) compares two ideal triangulations of a
marked surface up to isotopy, with a renumbering of the edges: all edges but one are the same, and
the new edge is not isotopic to the old one. For the triangulations of the punctured surface with
the same edges this is a flip in the sense of `Surface.IdealTriangulation.IsFlip`, which compares
the edges as sets, after the first triangulation has been moved by an isotopy.

The two notions exclude the trivial exchange differently.  The first asks that the new edge is not
isotopic to the old one, the second that the triangulations are not isotopic.  This is the same
because triangulations with isotopic edges are isotopic.

## Main results

* `Published2.Links.IdealTriangulation.isReindexing_of_forall_isIsotopic`: triangulations whose
  edges are isotopic one by one are isotopic.
* `Published2.Links.IdealTriangulation.isMarkedFlip_iff_isFlip`: the two notions of a flip agree.
-/

open Set

namespace Published2.Links.IdealTriangulation

variable {M : Canon.MarkedSurface} {T U : Canon.IdealTriangulation M}

/-- If the edges of two ideal triangulations of a marked surface are isotopic one by one, then one
isotopy carries all edges of the first to those of the second. -/
theorem isReindexing_of_forall_isIsotopic {π : Fin T.numEdges ≃ Fin U.numEdges}
    (h : ∀ i, (T.edge i).IsIsotopic (U.edge (π i))) : U.IsReindexing T π := by
  let _ : TopologicalSpace Canon.ModularWord := ⊥
  have : DiscreteTopology Canon.ModularWord := ⟨rfl⟩
  exact Canon.IdealTriangulation.isReindexing_of_cuspPairs_eq fun i =>
    U.cuspPairs_eq_of_isIsotopic (h i)

/-- **Flips.** For all ideal triangulations `T` and `U` of a marked surface, `U` is obtained from
`T` by the flip of the edge `a`, the other edges being renumbered by `π`, if and only if an isotopy
of the punctured surface moves the triangulation by glued triangles with the edges of `T` to one
that has as its flip at `a` the triangulation with the edges of `U`, numbered as those of `T`. -/
theorem isMarkedFlip_iff_isFlip {a : Fin T.numEdges} {π : Fin T.numEdges ≃ Fin U.numEdges} :
    T.IsMarkedFlip U a π ↔ ∃ h : M.punctured ≃ₜ M.punctured,
      (Homeomorph.refl M.punctured).IsotopicB h ∧
        ((toOfficial T).congr h).IsFlip ((toOfficial U).relabel π.symm) a := by
  -- the edges of the two triangulations, read in the marked surface
  have hT : ∀ {φ : M.carrier ≃ₜ M.carrier} {h : M.punctured ≃ₜ M.punctured},
      (∀ x : M.punctured, φ x = h x) → ∀ i, Subtype.val '' ((toOfficial T).congr h).edgeSet i =
        φ '' (T.edge i).inner := fun {φ h} hh i => by
    rw [Surface.IdealTriangulation.congr_edgeSet, ← image_edgeSet_toOfficial, image_image,
      image_image]
    exact image_congr fun x _ => (hh x).symm
  have hU : ∀ i, Subtype.val '' ((toOfficial U).relabel π.symm).edgeSet i =
      (U.edge (π i)).inner := fun i => by
    have := (toOfficial U).relabel_edgeSet π.symm (π i)
    rw [π.symm_apply_apply] at this
    rw [this, image_edgeSet_toOfficial]
  have himage : ∀ {φ : M.carrier ≃ₜ M.carrier} {h : M.punctured ≃ₜ M.punctured},
      (∀ x : M.punctured, φ x = h x) → ∀ A : Set M.punctured,
        Subtype.val '' (h '' A) = φ '' (Subtype.val '' A) := fun hh A => by
    rw [image_image, image_image]
    exact image_congr fun x _ => (hh x).symm
  constructor
  · intro hf
    obtain ⟨hni, φ, hφ, hj⟩ := id hf
    obtain ⟨h, hh⟩ := SharedLemmasB.TriangulationIsotopy.exists_restrict hφ
    refine ⟨h, SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff.2 ⟨φ, hφ, hh⟩,
      (isInteriorEdge_toOfficial_iff T a).2 hf.isInterior, fun i hi => ?_, ?_⟩
    · refine Subtype.val_injective.image_injective ?_
      rw [hU, hT hh, hj i hi]
    · rintro ⟨g, hg, he⟩
      obtain ⟨ψ, hψ, hψg⟩ := SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff.1 hg
      refine hni (.of_isotopicToId (hφ.trans hψ) ?_)
      have := congrArg (Subtype.val '' ·) (he a)
      simp only [Equiv.refl_apply] at this
      rw [himage hψg, hT hh, hU] at this
      rw [← this]
      exact image_comp ψ φ _
  · rintro ⟨h, hh, -, hoff, hni⟩
    obtain ⟨φ, hφ, hφh⟩ := SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff.1 hh
    have hj : ∀ j, j ≠ a → φ '' (T.edge j).inner = (U.edge (π j)).inner := fun j hj => by
      rw [← hT hφh, ← hU, hoff j hj]
    refine ⟨fun hiso => hni ?_, φ, hφ, hj⟩
    obtain ⟨ψ, hψ, he⟩ := isReindexing_of_forall_isIsotopic (π := π) fun i => by
      by_cases hi : i = a
      · exact hi ▸ hiso
      · exact .of_isotopicToId hφ (hj i hi)
    obtain ⟨g, hg⟩ := SharedLemmasB.TriangulationIsotopy.exists_restrict (hφ.symm.trans hψ)
    refine ⟨g, SharedLemmasB.TriangulationIsotopy.isotopicB_refl_iff.2 ⟨_, hφ.symm.trans hψ, hg⟩,
      fun i => Subtype.val_injective.image_injective ?_⟩
    rw [himage hg, hT hφh, Equiv.refl_apply, hU, ← he]
    show (fun x => ψ (φ.symm x)) '' (φ '' (T.edge i).inner) = _
    rw [image_image]
    simp

end Published2.Links.IdealTriangulation
