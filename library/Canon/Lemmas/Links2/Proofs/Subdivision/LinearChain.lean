/-
The affine chains of the ported proofs and the official linear chains.
-/
import Canon.Lemmas.Links2.Proofs.Subdivision.Degenerate
import Canon.Lemmas.Port.Topology.SingularHomology.AffineChains

/-!
# The affine chains of the ported proofs and the official linear chains

`Port.AffineChains n k` consists of the formal sums of lists of `k + 1` points of the standard
`n`-simplex.  These are the official linear chains of that simplex, with the same boundary, cones,
induced maps and subdivision.

The homotopies from the identity to the subdivision are not the same: that of the proofs vanishes on
points, the official one does not.  They differ by degenerate simplices.

## Main results

* `Published2.Links.Subdivision.affineChains_eq`, `affineBoundary_eq`, `affineCone_eq`,
  `mapAffine_eq` and `subdivideAffine_eq`: what agrees.
* `Published2.Links.Subdivision.subdivisionHomotopy_zero_ne`: the homotopies are different.
* `Published2.Links.Subdivision.subdivisionHomotopy_sub_mem`: they differ by degenerate simplices.
-/

open Finsupp

namespace Published2.Links.Subdivision

variable {n m k : ℕ}

/-- The **affine chains** of the proofs are the linear chains of the standard simplex. -/
theorem affineChains_eq (n k : ℕ) :
    Port.AffineChains n k = LinearChain (stdSimplex ℝ (Fin (n + 1))) k :=
  rfl

/-- The boundary of affine chains is that of linear chains. -/
theorem affineBoundary_eq (n k : ℕ) : Port.affineBoundary n k = LinearChain.boundary _ k := by
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearChain.boundary_single, Port.affineBoundary, linearCombination_single, one_smul]
  exact Finset.sum_congr rfl fun i _ => smul_single_one _ _

/-- For every point of the standard simplex, the **cone operator** on affine chains is that on
linear chains. -/
theorem affineCone_eq (b : stdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    Port.affineCone b k = LinearChain.cone b k := by
  refine TupleComplex.hom_ext fun w => ?_
  rw [LinearChain.cone_single, Port.affineCone, linearCombination_single, one_smul]

/-- The **induced map** of affine chains that `m + 1` points `w` of the standard `n`-simplex give is
that of linear chains for the affine map from the `m`-simplex with these values on the vertices. -/
theorem mapAffine_eq (w : Fin (m + 1) → stdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    Port.mapAffine w k = LinearChain.map (LinearChain.simplex (convex_stdSimplex ℝ _) w) k := by
  refine TupleComplex.hom_ext fun v => ?_
  rw [LinearChain.map_single, Port.mapAffine_single]
  rfl

/-- The barycentre of a list of points is that of the linear simplex. -/
theorem tupleBarycenter_eq (w : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1))) :
    Port.tupleBarycenter w = LinearChain.barycentre (convex_stdSimplex ℝ _) w := by
  refine Subtype.ext ?_
  change ∑ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (k + 1))) i • (w i : Fin (n + 1) → ℝ) =
    ∑ i, ((k : ℝ) + 1)⁻¹ • (w i : Fin (n + 1) → ℝ)
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  change (stdSimplex.barycenter : stdSimplex ℝ (Fin (k + 1))).val i = _
  simp [stdSimplex.barycenter_apply]

/-- **Barycentric subdivision** of affine chains is that of linear chains. -/
theorem subdivideAffine_eq (n k : ℕ) :
    Port.subdivideAffine n k = LinearChain.subdivision (convex_stdSimplex ℝ _) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [LinearChain.subdivision_single, Port.subdivideAffine, linearCombination_single, one_smul,
      affineCone_eq, tupleBarycenter_eq, ih, affineBoundary_eq]

/-- The **homotopies to the subdivision** are different in dimension zero, for every standard
simplex: that of the proofs vanishes, the official one sends a point to the constant edge there. -/
theorem subdivisionHomotopy_zero_ne (n : ℕ) :
    Port.subdivisionHomotopy n 0 ≠ LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) 0 := by
  intro h
  have h := LinearMap.congr_fun h (single (fun _ => stdSimplex.vertex 0) 1)
  rw [LinearChain.subdivisionHomotopy, linearCombination_single, one_smul,
    LinearChain.cone_single] at h
  exact one_ne_zero (single_eq_zero.1 h.symm)

/-- In all dimensions the **homotopies to the subdivision** agree up to degenerate simplices: their
difference on an affine chain is a sum of linear simplices with two equal consecutive vertices. -/
theorem subdivisionHomotopy_sub_mem (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) k) :
    LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) k c - Port.subdivisionHomotopy n k c ∈
      supported ℤ ℤ {w | ∃ i : Fin (k + 1), w i.castSucc = w i.succ} := by
  refine homotopy_sub_mem _ rfl (fun k w => ?_) c
  rw [Port.subdivisionHomotopy, linearCombination_single, one_smul, affineCone_eq,
    tupleBarycenter_eq, subdivideAffine_eq, affineBoundary_eq]

end Published2.Links.Subdivision
