import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Parts
import Canon.Published2.Subcomplex

/-!
# The part of a refinement in some triangles

Let `S` refine the embedded surface `T`, and let `A` be a set of triangles of `T`. The proofs take
the triangles of `S` that lie in triangles of `A`. With their faces they make up the official
subcomplex of the simplices of `S` that lie in the union of the triangles of `A`.

## Main results

* `Published2.Links.TriangleSurface.complex_surfacePart`
-/

open Canon Canon.PLDisc

namespace Published2.Links.TriangleSurface

/-- A closed simplex lies in the closure of the open one. -/
theorem convexHull_subset_closure_openFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Finset E) : convexHull ℝ (t : Set E) ⊆ closure (openFace t) := by
  intro x hx
  obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨_, v, hv, hv₁, rfl⟩ := openFace_nonempty
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hx⟩))
  refine closure_mono ?_
    (segment_subset_closure_openSegment (left_mem_segment ℝ _ (∑ y ∈ t, v y • y)))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨fun y => a * w y + b * v y, fun y hy =>
    add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hw y hy)) (mul_pos hb (hv y hy)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁, hv₁, mul_one, mul_one, hab]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

variable [DecidableEq (EuclideanSpace ℝ (Fin 3))]
  {T S A : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}

/-- The triangles of a refinement that lie in some of the refined triangles cover these. -/
theorem convexHull_subset_iUnion_surfacePart (hS : IsSurfaceRefinement S T)
    (hT : PLDisc.IsEmbedded T id) (hA : A ⊆ T) {t : Finset (EuclideanSpace ℝ (Fin 3))} (ht : t ∈ A) :
    convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      ⋃ s ∈ surfacePart S A, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine (convexHull_subset_closure_openFace t).trans (closure_minimal (fun x hx => ?_)
    ((surfacePart S A).finite_toSet.isClosed_biUnion fun s _ =>
      s.finite_toSet.isClosed_convexHull ℝ))
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1
    (hS.subset_space t (hA ht) (openFace_subset_convexHull t hx))
  obtain ⟨u, hu, hsu⟩ := hS.exists_superset s hs
  have hmem {r} (hr : r ∈ T) : r ∈ hT.complex.faces :=
    ⟨Finset.card_pos.1 (by rw [hT.card_eq r hr]; norm_num), r, hr, subset_rfl⟩
  obtain rfl := Finset.eq_of_subset_of_card_le
    (face_subset_of_mem (hmem (hA ht)) (hmem hu) hx (hsu hxs))
    (by rw [hT.card_eq u hu, hT.card_eq t (hA ht)])
  exact Set.mem_biUnion (mem_surfacePart.2 ⟨hs, t, ht, hsu⟩) hxs

/-- **The parts of a refinement agree.** Let `S` refine the embedded surface `T`, and let `A` be a
set of triangles of `T`. The triangles of `S` that lie in triangles of `A`, with their faces, are
the official subcomplex of `S` in the union of the triangles of `A`. -/
theorem complex_surfacePart (hS : IsSurfaceRefinement S T) (hT : PLDisc.IsEmbedded T id)
    (hA : A ⊆ T) : (hS.isEmbedded.subset (surfacePart_subset (A := A))).complex =
      Subcomplex.simplicesIn hS.isEmbedded.complex (hT.subset hA).complex.space := by
  rw [IsEmbedded.complex_space]
  refine Geometry.SimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
  · rintro ⟨hs, r, hr, hsr⟩
    obtain ⟨hr, t, ht, hrt⟩ := mem_surfacePart.1 hr
    exact ⟨⟨hs, r, hr, hsr⟩, fun x hx => Set.mem_biUnion ht
      (hrt (convexHull_mono (Finset.coe_subset.2 hsr) hx))⟩
  · rintro ⟨⟨hs, r, hr, hsr⟩, hsA⟩
    obtain ⟨x, hx⟩ := openFace_nonempty hs
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hsA (openFace_subset_convexHull s hx))
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.1 (convexHull_subset_iUnion_surfacePart hS hT hA ht hxt)
    exact ⟨hs, u, hu, face_subset_of_mem (K := hS.isEmbedded.complex) ⟨hs, r, hr, hsr⟩
      ⟨Finset.card_pos.1 (by rw [hS.isEmbedded.card_eq u (surfacePart_subset hu)]; norm_num), u,
        surfacePart_subset hu, subset_rfl⟩ hx hxu⟩

end Published2.Links.TriangleSurface
