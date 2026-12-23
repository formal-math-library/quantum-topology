/-
Lemmas only: the differential of the indicator of a sector.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer

/-!
# The differential of an indicator

Along a vector the indicator of a sector changes by its slopes across the axes, each against the
direction of the sector.

## Main results

* `FloerLinks.Lattice.fderiv_sectorFun_apply`: the differential.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {v : Vertex} {o : Octant} {p : ℝ × ℝ × ℝ}

/-- The differential of the indicator of a sector. -/
theorem fderiv_sectorFun_apply {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (e : ℝ × ℝ × ℝ) :
    fderiv ℝ (sectorFun sheets v o) p e = ∑ r ∈ planes, -(pointCoord r e * d r) *
      (deriv step (pointCoord r p - normalCoord r v) * exposedWeight sheets v o r p) := by
  have hf : HasFDerivAt (sectorFun sheets v o) (fderiv ℝ (sectorFun sheets v o) p)
      ((fun t : ℝ => p + t • e) 0) := by
    simpa using (contDiff_sectorFun.differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  rw [(hf.comp_hasDerivAt (f := fun t : ℝ => p + t • e) (0 : ℝ) hl).unique
      (hasDerivAt_sectorFun hd p e 0), zero_smul, add_zero, ← sum_neg_distrib]
  exact sum_congr rfl fun r _ => by ring

end FloerLinks.Lattice
