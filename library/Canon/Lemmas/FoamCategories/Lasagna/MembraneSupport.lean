/-
The points of the elementary foams between webs that differ by a quadrilateral.
-/
import Canon.Lemmas.FurtherTheory.MembraneShape
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.LinkPoly.FoamEvaluation.Membrane

/-!
# The points of an elementary foam

The elementary foam from a web to another one which has one more unit of flow around a convex
quadrilateral is the product of the first web with the lower half of the interval, the product of
the second web with the upper half, and the quadrilateral in the middle plane.

## Main results

* `FoamCat.foamSupport_membrane`: the points of the foam.
* `FoamCat.membrane_cases`: the places, the orientations and the thicknesses of its triangles.
-/

open GlFoam Set

namespace FoamCat

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- The triangles of the wall over a segment of the lower web, run backwards. -/
theorem membraneVertex_lower (e : Fin Γ.numEdges) (j : Fin 4) :
    membraneVertex Γ Γ' P (membraneFan Γ Γ' (.inl e) j) =
      collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) j := by
  rw [membraneVertex_membraneFan]
  fin_cases j <;> rfl

/-- The triangles of the wall over a segment of the upper web. -/
theorem membraneVertex_upper (e : Fin Γ'.numEdges) (j : Fin 4) :
    membraneVertex Γ Γ' P (membraneFan Γ Γ' (.inr (.inl e)) j) =
      collarFan (Γ'.tail e) (Γ'.head e) 1 (1 / 2) j := by
  rw [membraneVertex_membraneFan]
  fin_cases j <;> rfl

/-- **The triangles of an elementary foam.**  Each belongs to the wall over a segment of the lower
web, run backwards, up to the middle plane, or to the wall over a segment of the upper web from
there on, and has the thickness of the segment, or it belongs to the quadrilateral, with its
orientation, and has the thickness one. -/
theorem membrane_cases (h : IsSquareStep Γ Γ' P)
    (t : Fin (FoamBetween.membrane h).numTriangles) :
    (∃ e j, (FoamBetween.membrane h).vertex t = collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) j ∧
      (FoamBetween.membrane h).thickness ((FoamBetween.membrane h).toFoam.facet t) =
        Γ.thickness e) ∨
    (∃ e j, (FoamBetween.membrane h).vertex t = collarFan (Γ'.tail e) (Γ'.head e) 1 (1 / 2) j ∧
      (FoamBetween.membrane h).thickness ((FoamBetween.membrane h).toFoam.facet t) =
        Γ'.thickness e) ∨
    ∃ j, (FoamBetween.membrane h).vertex t =
        ![(P j, 1 / 2), (P (j + 1), 1 / 2), (quadCentre P, 1 / 2)] ∧
      (FoamBetween.membrane h).thickness ((FoamBetween.membrane h).toFoam.facet t) = 1 := by
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  have hl := membraneLabel_membraneFan (Γ := Γ) (Γ' := Γ') i j
  rcases i with e | e | u
  · exact Or.inl ⟨e, j, membraneVertex_lower e j, hl⟩
  · exact Or.inr (Or.inl ⟨e, j, membraneVertex_upper e j, hl⟩)
  · exact Or.inr (Or.inr ⟨j, membraneVertex_membraneFan P _ j, hl⟩)

/-- **The points of an elementary foam.**  They are those of the lower web times `[0, 1/2]`, those
of the upper web times `[1/2, 1]`, and those of the quadrilateral in the middle plane. -/
theorem foamSupport_membrane (h : IsSquareStep Γ Γ' P) :
    foamSupport (FoamBetween.membrane h) = webSupport Γ ×ˢ Icc (0 : ℝ) (1 / 2) ∪
      webSupport Γ' ×ˢ Icc (1 / 2 : ℝ) 1 ∪ convexHull ℝ (range P) ×ˢ {1 / 2} := by
  have hm : ∀ j, range ![(P j, (1 / 2 : ℝ)), (P (j + 1), 1 / 2), (quadCentre P, 1 / 2)] =
      range ![P j, P (j + 1), quadCentre P] ×ˢ {(1 / 2 : ℝ)} := fun j => by
    ext ⟨q, z⟩
    simp [Prod.ext_iff]
    tauto
  refine Subset.antisymm (iUnion_subset fun t x hx => ?_) ?_
  · rcases membrane_cases h t with ⟨e, j, hv, -⟩ | ⟨e, j, hv, -⟩ | ⟨j, hv, -⟩ <;> rw [hv] at hx
    · obtain ⟨h₁, h₂⟩ := wall_proj hx
      rw [segment_symm] at h₁
      rw [segment_eq_Icc (by norm_num)] at h₂
      exact Or.inl (Or.inl ⟨mem_iUnion.2 ⟨e, h₁⟩, h₂⟩)
    · obtain ⟨h₁, h₂⟩ := wall_proj hx
      rw [segment_symm, segment_eq_Icc (by norm_num)] at h₂
      exact Or.inl (Or.inr ⟨mem_iUnion.2 ⟨e, h₁⟩, h₂⟩)
    · rw [hm, convexHull_prod, convexHull_singleton] at hx
      refine Or.inr ⟨convexHull_min ?_ (convex_convexHull ℝ _) hx.1, hx.2⟩
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact subset_convexHull ℝ _ ⟨j, rfl⟩
      · exact subset_convexHull ℝ _ ⟨j + 1, rfl⟩
      · exact IsSquareStep.centre_mem_convexHull
  · have cover : ∀ {x} t, x ∈ convexHull ℝ (range (membraneVertex Γ Γ' P t)) →
        x ∈ foamSupport (FoamBetween.membrane h) := fun t ht => mem_iUnion.2 ⟨t, ht⟩
    rintro x ((⟨hq, hz⟩ | ⟨hq, hz⟩) | ⟨hq, hz⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 hq
      rw [segment_symm] at he
      rw [← segment_eq_Icc (by norm_num)] at hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan _ _ _ _ ⟨he, hz⟩)
      exact cover _ ((membraneVertex_lower e j).symm ▸ hj)
    · obtain ⟨e, he⟩ := mem_iUnion.1 hq
      rw [← segment_eq_Icc (by norm_num), segment_symm] at hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan _ _ _ _ ⟨he, hz⟩)
      exact cover _ ((membraneVertex_upper e j).symm ▸ hj)
    · obtain ⟨j, hj⟩ := FurtherTheory.Membrane.exists_fan_triangle h hq
      refine cover (membraneFan Γ Γ' (.inr (.inr ())) j) ?_
      rw [membraneVertex_membraneFan]
      change x ∈ convexHull ℝ
        (range ![(P j, (1 / 2 : ℝ)), (P (j + 1), 1 / 2), (quadCentre P, 1 / 2)])
      rw [hm, convexHull_prod, convexHull_singleton]
      exact ⟨hj, hz⟩

end FoamCat
