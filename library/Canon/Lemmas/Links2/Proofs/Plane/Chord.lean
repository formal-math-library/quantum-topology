/-
Arcs of the sphere across the complement of a closed set: the notion of the proofs and the official
one.
-/
import Canon.Lemmas.Links2.PlaneTopology.Crosscut
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs

/-!
# Chords of closed subsets of the sphere

A chord of a closed subset `X` of the sphere, `Canon.Sphere2.IsChord`, is a parametrised simple arc
that meets `X` in its two ends only.  The official `Published2.PlaneTopology.IsCrosscut` speaks of
the image of the arc and of the set in which it runs, here the complement of `X`.

## Main results

* `Published2.Links.Plane.isChord_iff`: the chords of `X` parametrise the crosscuts of the
  complement.
-/

open Set Topology

namespace Published2.Links.Plane

/-- For a closed subset `X` of the sphere, an injective path is a chord of `X` in the sense of the
proofs if and only if its image is a crosscut of the complement of `X` in the official sense. -/
theorem isChord_iff {X : Set Canon.Sphere2} {c : ℝ → Canon.Sphere2} (hX : IsClosed X)
    (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) :
    Canon.Sphere2.IsChord X c ↔ PlaneTopology.IsCrosscut Xᶜ (c '' Icc 0 1) := by
  have hfr : frontier Xᶜ ⊆ X := by
    rw [frontier_compl]
    exact hX.frontier_subset
  rw [PlaneTopology.isCrosscut_image_iff hc hi, hX.isOpen_compl.interior_eq]
  constructor
  · intro h
    have hend : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ X → c t ∈ frontier Xᶜ := fun t ht hX' => by
      rw [frontier_eq_closure_inter_closure, compl_compl]
      refine ⟨((hc t ht).mono Ioo_subset_Icc_self).mem_closure ?_ fun s hs => h.notMem s hs,
        subset_closure hX'⟩
      rwa [closure_Ioo zero_ne_one]
    exact ⟨hend 0 (left_mem_Icc.2 zero_le_one) h.left_mem,
      hend 1 (right_mem_Icc.2 zero_le_one) h.right_mem, h.notMem⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨hX, hc, hi, hfr h0, hfr h1, h⟩

end Published2.Links.Plane
