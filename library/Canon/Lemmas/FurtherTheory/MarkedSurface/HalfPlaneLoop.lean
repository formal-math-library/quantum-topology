/-
The loop of the half-plane example encloses one puncture only.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCrossing
import Canon.MarkedSurface.TaggedArc.Associated

/-!
# The loop at `p` around `q`

On the half-plane with the punctures `p`, `q`, `r` every representative of the loop at `p` around
`q` is carried to the circle by a homeomorphism that fixes the punctures, and a disc of the plane
bounded by the circle contains `q`. So the loop encloses `q` and no other puncture.

* `FurtherTheory.MarkedSurface.eq_of_isEnclosingLoop`.
-/

open Set Metric
open scoped Manifold

namespace FurtherTheory.MarkedSurface

open _root_.MarkedSurface HalfPlaneExample PlanarCrossing

attribute [local instance] t2Space

/-- The loop at `p` around `q` encloses no other puncture. -/
theorem eq_of_isEnclosingLoop {a : Arc (𝓡∂ 2) M} {b : Plane} (h : pp.IsEnclosingLoop a b) :
    b = q := by
  obtain ⟨-, _, _, ⟨hC, hCe⟩, -, e, he, hcirc, -, hb⟩ := h
  obtain ⟨φ, hfix, rfl⟩ := exists_homeomorph_of_mk_eq isSimpleArcCurve_loop hC hCe.symm
  have hq : q ∈ M := mem_M.2 (Or.inr (Or.inl rfl))
  have hball : ball (0 : ℂ) 1 ⊆ range fun z => (toC (φ.symm (e z)) - 3) / 2 := by
    refine ball_subset_range
      (((continuous_toC.comp (φ.symm.continuous.comp he.continuous)).sub
        continuous_const).div_const 2)
      (fun z _ w _ hzw => he.injective (φ.symm.injective (toC_injective ?_))) ?_
    · linear_combination 2 * hzw
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hcirc.subset (mem_image_of_mem e hz)
      rw [mem_sphere_zero_iff_norm]
      simp only
      rw [← ht, φ.symm_apply_apply, norm_div, norm_loop_sub]
      norm_num
  obtain ⟨z, hz⟩ := hball (mem_ball_self one_pos)
  have hzq : e z = q := by
    rw [← hfix q hq, ← φ.symm_apply_eq]
    refine toC_injective ?_
    rw [toC_q]
    linear_combination 2 * hz
  refine (mem_singleton_iff.1 (hb.subset ⟨⟨⟨z, hzq⟩, hq⟩, ?_⟩)).symm
  rintro ⟨y, hy, hyq⟩
  rw [φ.injective (hyq.trans (hfix q hq).symm)] at hy
  exact q_notMem_loop hy

end FurtherTheory.MarkedSurface
