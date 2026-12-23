/-
Properties of layered triangulations of polygonal pillows.
-/
import Canon.ThreeDIndex.Subordinate
import Canon.Lemmas.ThreeDIndex.SimplicialCells

/-!
# Layered tetrahedra

The tetrahedra of a layered triangulation have their vertices in the polygon, a layered
triangulation of a triangle is empty, and the tetrahedra of a layering are flat: a polygon that
triangles fill spans no space, so none of them is positive.

## Main results

* `FurtherTheory.range_subset_of_mem`, `FurtherTheory.eq_nil_of_isLayered`.
* `FurtherTheory.not_isPositive_of_mem`: layered tetrahedra are flat.
-/

noncomputable section

open Set
open scoped Manifold
open Hyperbolic TuraevViro TuraevViro.GluedTetrahedra

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}

/-- The first face of a layering is a triangulated polygon. -/
theorem isPolygonTriangulation_first {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)}
    (h : IsLayered v F X l Y) : IsPolygonTriangulation v F X := by
  cases h with
  | nil hX _ _ => exact hX
  | cons hX _ _ _ _ _ _ => exact hX

/-- All vertices of a layered tetrahedron are vertices of the polygon. -/
theorem range_subset_of_mem {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)}
    (h : IsLayered v F X l Y) {L : T.Lift S} (hL : L ∈ l) : range (v L) ⊆ F := by
  induction h with
  | nil => simp at hL
  | @cons X Y K l s s' a a' hX hs hs' hne hg hg' _ ih =>
    rcases List.mem_cons.1 hL with rfl | hL
    · rintro _ ⟨c, rfl⟩
      by_cases hc : c = a
      · exact (hX.2.2.1 s' hs').1 (hg'.2.2.symm ▸ ⟨c, hc ▸ hne, rfl⟩)
      · exact (hX.2.2.1 s hs).1 (hg.2.2.symm ▸ ⟨c, hc, rfl⟩)
    · exact ih hL

/-- A triangulation of a triangle has one side, so a layering of it is empty. -/
theorem eq_nil_of_isLayered (hF : F.ncard = 3) {X Y : Set (T.Lift S × Fin 4)}
    {l : List (T.Lift S)} (h : IsLayered v F X l Y) : l = [] := by
  cases h with
  | nil => rfl
  | @cons X Y L l s s' a a' hX hs hs' hne hg hg' h =>
    exfalso
    have hfin : F.Finite := finite_of_ncard_ne_zero (by rw [hF]; norm_num)
    have hall : ∀ t ∈ X, sideVertices v t = F := fun t ht =>
      eq_of_subset_of_ncard_le (hX.2.2.1 t ht).1 (by rw [hF, (hX.2.2.1 t ht).2]) hfin
    have e : s = s' := hX.2.1 hs hs' ((hall s hs).trans (hall s' hs').symm)
    subst e
    exact hne (hg.2.1.symm.trans hg'.2.1)

/-- A polygon filled by triangles spans no space. -/
theorem affineSpan_ne_top {X : Set (T.Lift S × Fin 4)} (h : IsPolygonTriangulation v F X) :
    affineSpan ℝ (kleinPoint '' F) ≠ ⊤ := by
  intro htop
  obtain ⟨hF, hinj, hside, hU, -⟩ := h
  have hfin : F.Finite := finite_of_ncard_ne_zero (by omega)
  have hX : X.Finite := Finite.of_finite_image
    (hfin.finite_subsets.subset (by rintro _ ⟨s, hs, rfl⟩; exact (hside s hs).1)) hinj
  have hcard : ∀ s : T.Lift S × Fin 4, ∀ hs : s ∈ X,
      interior (convexHull ℝ (kleinPoint '' sideVertices v s)) = ∅ := by
    intro s hs
    rw [← not_nonempty_iff_eq_empty, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    obtain ⟨a, b, c, -, -, -, e⟩ := ncard_eq_three.1 (hside s hs).2
    intro hs'
    have h2 : Module.finrank ℝ (vectorSpan ℝ (kleinPoint '' sideVertices v s)) ≤ 2 := by
      rw [e, image_insert_eq, image_insert_eq, image_singleton,
        show ({kleinPoint a, kleinPoint b, kleinPoint c} : Set (Fin 3 → ℝ)) =
          range ![kleinPoint a, kleinPoint b, kleinPoint c] by simp; aesop]
      exact finrank_vectorSpan_range_le ℝ _ (by simp)
    rw [← direction_affineSpan, hs', AffineSubspace.direction_top, finrank_top,
      Module.finrank_fin_fun] at h2
    omega
  have h0 : interior (convexHull ℝ (kleinPoint '' F)) = ∅ := by
    rw [← hU]
    clear hinj hside hU htop
    induction X, hX using Finite.induction_on with
    | empty => simp
    | @insert s Y _ hY ih =>
      rw [biUnion_insert, interior_union_isClosed_of_interior_empty]
      · exact hcard s (mem_insert _ _)
      · exact (((toFinite {a | a ≠ s.2}).image (v s.1)).image kleinPoint).isClosed_convexHull
          (𝕜 := ℝ)
      · exact ih fun t ht => hcard t (mem_insert_of_mem _ ht)
  exact (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 htop).ne_empty h0

/-- **The tetrahedra of a layering are flat**: none is a positive tetrahedron. -/
theorem not_isPositive_of_mem {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)}
    (h : IsLayered v F X l Y) {L : T.Lift S} (hL : L ∈ l) :
    ¬IsPositiveTetrahedron (v L) := by
  intro hp
  refine affineSpan_ne_top (isPolygonTriangulation_first h) (top_unique ?_)
  rw [← (affineIndependent_of_isPositiveTetrahedron
    hp).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp), range_comp]
  exact affineSpan_mono ℝ (image_mono (range_subset_of_mem h hL))

end FurtherTheory

end
