/-
The boundary torus of the truncated model of a cusp lies at the cusp.
-/
import Canon.Lemmas.Links2.CuspSurgery.Filling
import Canon.Lemmas.Links3.Hyperbolic.TruncatedCuspCollar

/-!
# The torus at the cusp

* `Hyperbolic.TruncatedCusp.exists_isCuspNeighbourhood`: in the truncated model of a cusp, the
  boundary torus and a neighbourhood of the cusp make up a neighbourhood of the torus.
-/

open Set Topology
open scoped Manifold

namespace Hyperbolic.TruncatedCusp

variable {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])

/-- In the truncated model of a cusp, the boundary torus and a neighbourhood of the cusp make up a
neighbourhood of the torus. -/
theorem exists_isCuspNeighbourhood (i : Fin 1) : ∃ C, (cuspModel w₁ w₂ h).IsCuspNeighbourhood C ∧
    range ((boundaryTori h).torus i) ∪
      (fun x => (homeomorphInterior h x : TruncatedCusp w₁ w₂ h)) '' C ∈
        𝓝ˢ (range ((boundaryTori h).torus i)) := by
  refine ⟨_, ⟨1, isCuspHoroball_one_cuspModel w₁ w₂ h, rfl⟩, mem_nhdsSet_iff_exists.2
    ⟨{x | 1 / 2 < height h x.val},
      isOpen_lt continuous_const (continuous_height.comp continuous_val),
      fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [mem_ofPred_eq, (mem_boundary_iff x).1 (range_torus.subset hx)]
    norm_num
  · by_cases hb : x ∈ (𝓡∂ 3).boundary (TruncatedCusp w₁ w₂ h)
    · exact .inl (range_torus.superset hb)
    · obtain ⟨y, rfl⟩ : x ∈ range incl :=
        range_incl.superset (ModelWithCorners.compl_boundary.subset hb)
      obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj y
      refine .inr ⟨_, ⟨p, ⟨p, ?_, one_smul _ p⟩, rfl⟩, rfl⟩
      have ht := p.t_pos
      rw [mem_ofPred_eq, incl_proj, val_mk, height_proj, UpperHalfSpace.compress_t, Icc.coe_one,
        one_mul, div_lt_div_iff₀ two_pos (by linarith)] at hx
      show 1 ≤ p.t
      linarith

end Hyperbolic.TruncatedCusp
