/-
The open cells of a banded graph meet no other cell.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.GateChart

/-!
# Open cells

A point of an open cell belongs to no other closed cell.

## Main results

* `FurtherTheory.ColouredRelUnique.eq_of_mem_openCell`.
-/

open scoped Manifold ContDiff
open Set Metric Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G : StripGraph F nV nE}

/-- **A point of an open cell is in no other closed cell.** -/
theorem eq_of_mem_openCell {c c' : Fin nV ⊕ Fin nE} {x : F} (h : x ∈ openCell G c)
    (h' : x ∈ c'.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) : c = c' := by
  have hx : x ∈ c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := interior_subset h
  rcases c with v | e <;> rcases c' with w | e'
  · exact congrArg _ (by_contra fun hne => Set.disjoint_left.1 (G.disjoint_disc v w hne) hx h')
  · obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
    rw [openCell_disc hφ hinj him] at h
    exact absurd h' (Set.disjoint_left.1 (hd e') h)
  · rw [openCell_strip] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨b, -, hb⟩ := G.exists_end_of_strip_mem_disc
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq) h'
    have := hq.1
    rw [hb] at this
    cases b <;> simp at this
  · rw [openCell_strip] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨q', hq', he⟩ := h'
    exact congrArg _ (G.strip_injective e e' q
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq) q' hq' he.symm).1

end FurtherTheory.ColouredRelUnique
