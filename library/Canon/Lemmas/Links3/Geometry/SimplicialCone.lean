/-
The faces of simplicial cones.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The faces of simplicial cones

* `PointedCone.IsFaceOf.eq_hull`: a face of the cone spanned by a set `s` is spanned by the vectors
  of `s` that it contains.
* `PointedCone.isFaceOf_hull_iff`: the faces of the cone spanned by a linearly independent set `s`
  are the cones spanned by the subsets of `s`.
* `PointedCone.hull_inf_hull`: two such faces meet in the cone spanned by the common vectors.
-/

namespace PointedCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A face of the cone spanned by a set `s` is spanned by the vectors of `s` that it contains. -/
theorem IsFaceOf.eq_hull {s : Set E} {τ : PointedCone ℝ E} (h : τ.IsFaceOf (hull ℝ s)) :
    τ = hull ℝ (s ∩ τ) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 Set.inter_subset_right)
  obtain ⟨c, hcs, hc, rfl⟩ := mem_hull_set.1 (h.le hx)
  refine mem_hull_set.2 ⟨c, fun v hv => ⟨hcs hv, ?_⟩, hc, rfl⟩
  have hsum : ∑ v : c.support, c v • (v : E) ∈ τ := by
    rw [Finset.sum_coe_sort c.support fun v => c v • v]
    exact hx
  exact h.mem_of_sum_smul_mem (f := fun v : c.support => (v : E)) (c := fun v => c v)
    (fun v => subset_hull (hcs v.2)) (fun v => hc v) hsum ⟨v, hv⟩
    (lt_of_le_of_ne (hc v) (Finsupp.mem_support_iff.1 hv).symm)

/-- The cone spanned by a subset of a linearly independent set is a face of the cone spanned by
the set. -/
theorem isFaceOf_hull {s t : Set E} (hs : LinearIndepOn ℝ id s) (hts : t ⊆ s) :
    (hull ℝ t).IsFaceOf (hull ℝ s) := by
  refine ⟨Submodule.span_mono hts, fun {x y a} hx hy ha hxy => ?_⟩
  obtain ⟨c, hcs, hc, rfl⟩ := mem_hull_set.1 hx
  obtain ⟨d, hds, hd, rfl⟩ := mem_hull_set.1 hy
  obtain ⟨e, het, he, hxy⟩ := mem_hull_set.1 hxy
  refine mem_hull_set.2 ⟨c, fun v hv => ?_, hc, rfl⟩
  have heq : e = a • c + d := by
    refine linearIndepOn_iffₛ.1 hs e ((Finsupp.mem_supported _ _).2 (het.trans hts)) _
      (add_mem (Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).2 hcs))
        ((Finsupp.mem_supported _ _).2 hds)) ?_
    rw [map_add, map_smul]
    exact hxy
  refine het (Finsupp.mem_support_iff.2 ?_)
  have hv' : 0 < c v := lt_of_le_of_ne (hc v) (Finsupp.mem_support_iff.1 hv).symm
  have hdv := hd v
  rw [heq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  positivity

/-- The cones spanned by two subsets of a linearly independent set meet in the cone spanned by the
common vectors. -/
theorem hull_inf_hull {s t u : Set E} (hs : LinearIndepOn ℝ id s) (ht : t ⊆ s) (hu : u ⊆ s) :
    hull ℝ t ⊓ hull ℝ u = hull ℝ (t ∩ u) := by
  refine le_antisymm ?_ (le_inf (Submodule.span_mono Set.inter_subset_left)
    (Submodule.span_mono Set.inter_subset_right))
  rintro x ⟨hxt, hxu⟩
  obtain ⟨c, hct, hc, rfl⟩ := mem_hull_set.1 hxt
  obtain ⟨d, hdu, hd, hdc⟩ := mem_hull_set.1 hxu
  have hcd : d = c := linearIndepOn_iffₛ.1 hs d ((Finsupp.mem_supported _ _).2 (hdu.trans hu)) c
    ((Finsupp.mem_supported _ _).2 (hct.trans ht)) hdc
  exact mem_hull_set.2 ⟨c, Set.subset_inter hct (hcd ▸ hdu), hc, rfl⟩

/-- The faces of the cone spanned by a linearly independent set are the cones spanned by its
subsets. -/
theorem isFaceOf_hull_iff {s : Set E} (hs : LinearIndepOn ℝ id s) {τ : PointedCone ℝ E} :
    τ.IsFaceOf (hull ℝ s) ↔ ∃ t ⊆ s, τ = hull ℝ t :=
  ⟨fun h => ⟨s ∩ τ, Set.inter_subset_left, h.eq_hull⟩, by
    rintro ⟨t, hts, rfl⟩
    exact isFaceOf_hull hs hts⟩

end PointedCone
