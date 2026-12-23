/-
The affine chains of the proofs and the official linear chains.
-/
import Canon.Lemmas.Links2.Subdivision.LinearChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.AffineChains

/-!
# The affine chains of the proofs and the official linear chains

The proofs subdivide chains of lists of points of a standard simplex.  These are the official linear
chains of the simplex, with the same boundary, augmentation, cones and subdivision.

The homotopies from the identity to the subdivision are not the same: that of the proofs vanishes
on points, the official one does not.  They differ by a homotopy.

## Main results

* `Published2.Links.AffineChains.affineBoundary_eq`, `affineAugmentation_eq`, `affineCone_eq` and
  `subdivideAffine_eq`: the operators that agree.
* `Published2.Links.AffineChains.subdivisionHomotopy_zero_ne`: the homotopies are different.
* `Published2.Links.AffineChains.exists_homotopy`: the homotopies are homotopic.
-/

open Finsupp Published2.LinearChain

namespace Published2.Links.AffineChains

variable {n k : ℕ}

/-- **Affine chains** of the proofs are the linear chains of the standard simplex. -/
theorem affineChains_eq (n k : ℕ) :
    Canon.AffineChains n k = LinearChain (stdSimplex ℝ (Fin (n + 1))) k := rfl

/-- The boundary of affine chains is that of linear chains. -/
theorem affineBoundary_eq (n k : ℕ) :
    Canon.affineBoundary n k = boundary (stdSimplex ℝ (Fin (n + 1))) k := by
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  change Canon.affineBoundary n k (single v 1) = boundary _ k (single v 1)
  rw [boundary_single, Canon.affineBoundary, linearCombination_single, one_smul]
  exact Finset.sum_congr rfl fun i _ => smul_single_one _ _

/-- The augmentation of affine chains is that of linear chains. -/
theorem affineAugmentation_eq (n : ℕ) :
    Canon.affineAugmentation n = augmentation (stdSimplex ℝ (Fin (n + 1))) := rfl

/-- The cone operators on affine chains are those on linear chains. -/
theorem affineCone_eq (b : stdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    Canon.affineCone b k = cone b k := by
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  change Canon.affineCone b k (single v 1) = cone b k (single v 1)
  rw [cone_single, Canon.affineCone, linearCombination_single, one_smul]

/-- The barycentre of a list of points is that of the linear simplex. -/
theorem tupleBarycenter_eq (v : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1))) :
    Canon.tupleBarycenter v = barycentre (convex_stdSimplex ℝ _) v := by
  refine Subtype.ext ?_
  change ∑ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (k + 1))) i • (v i).1 =
    ∑ i, ((k : ℝ) + 1)⁻¹ • (v i).1
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  change (stdSimplex.barycenter : stdSimplex ℝ (Fin (k + 1))).val i = _
  simp [stdSimplex.barycenter_apply]

/-- **Barycentric subdivision** of affine chains is that of linear chains. -/
theorem subdivideAffine_eq (n k : ℕ) :
    Canon.subdivideAffine n k = subdivision (convex_stdSimplex ℝ (Fin (n + 1))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change Canon.subdivideAffine n (k + 1) (single v 1) = subdivision _ (k + 1) (single v 1)
    rw [subdivision_single, Canon.subdivideAffine, linearCombination_single, one_smul, ih,
      affineCone_eq, affineBoundary_eq, tupleBarycenter_eq]

/-- The homotopy of the proofs is not the official one: on points the first is zero, the second
takes a point to the constant segment. -/
theorem subdivisionHomotopy_zero_ne (n : ℕ) :
    Canon.subdivisionHomotopy n 0 ≠
      LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ (Fin (n + 1))) 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (single (fun _ => stdSimplex.vertex 0) 1)
  rw [Canon.subdivisionHomotopy, LinearMap.zero_apply, LinearChain.subdivisionHomotopy,
    linearCombination_single, one_smul, cone_single, eq_comm, single_eq_zero] at h1
  exact one_ne_zero h1

/-- Operators of degree one on linear chains that anticommute with the boundary have the form
`∂E - E∂`. -/
theorem exists_of_boundary_eq_neg {V : Type*} {Y : Set V} (b : Y)
    {D : ∀ k, LinearChain Y k →ₗ[ℤ] LinearChain Y (k + 1)} (h0 : ∀ c, boundary Y 0 (D 0 c) = 0)
    (h : ∀ k c, boundary Y (k + 1) (D (k + 1) c) = -D k (boundary Y k c)) :
    ∃ E : ∀ k, LinearChain Y k →ₗ[ℤ] LinearChain Y (k + 2), (∀ c, D 0 c = boundary Y 1 (E 0 c)) ∧
      ∀ k c, D (k + 1) c = boundary Y (k + 2) (E (k + 1) c) - E k (boundary Y k c) := by
  let E : ∀ k, LinearChain Y k →ₗ[ℤ] LinearChain Y (k + 2) := fun k =>
    Nat.rec (cone b 1 ∘ₗ D 0) (fun k e => cone b (k + 2) ∘ₗ (D (k + 1) + e ∘ₗ boundary Y k)) k
  have hE0 : ∀ c, boundary Y 1 (E 0 c) = D 0 c := fun c => by
    change boundary Y 1 (cone b 1 (D 0 c)) = _
    rw [boundary_cone, h0, map_zero, sub_zero]
  refine ⟨E, fun c => (hE0 c).symm, fun k => ?_⟩
  induction k with
  | zero =>
    intro c
    change _ = boundary Y 2 (cone b 2 (D 1 c + E 0 (boundary Y 0 c))) - _
    rw [boundary_cone, map_add, h, hE0, neg_add_cancel, map_zero, sub_zero, add_sub_cancel_right]
  | succ k ih =>
    intro c
    have hk := eq_add_of_sub_eq (ih (boundary Y (k + 1) c)).symm
    change _ = boundary Y (k + 3) (cone b (k + 3)
      (D (k + 2) c + E (k + 1) (boundary Y (k + 1) c))) - _
    rw [boundary_cone, map_add, h, hk, boundary_boundary, map_zero, add_zero, neg_add_cancel,
      map_zero, sub_zero, add_sub_cancel_right]

/-- **The homotopies are homotopic**: the homotopy of the proofs and the official one, both from the
identity to the barycentric subdivision, differ by `∂E - E∂` for some operator `E`. -/
theorem exists_homotopy (n : ℕ) :
    ∃ E : ∀ k, LinearChain (stdSimplex ℝ (Fin (n + 1))) k →ₗ[ℤ]
        LinearChain (stdSimplex ℝ (Fin (n + 1))) (k + 2),
      (∀ c, Canon.subdivisionHomotopy n 0 c -
        LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) 0 c = boundary _ 1 (E 0 c)) ∧
      ∀ k c, Canon.subdivisionHomotopy n (k + 1) c -
        LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) (k + 1) c =
          boundary _ (k + 2) (E (k + 1) c) - E k (boundary _ k c) := by
  refine exists_of_boundary_eq_neg (stdSimplex.vertex 0) (D := fun k =>
    Canon.subdivisionHomotopy n k - LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) k)
    (fun c => ?_) fun k c => ?_
  · rw [LinearMap.sub_apply, map_sub, boundary_subdivisionHomotopy_zero]
    change boundary _ 0 0 - (c - c) = 0
    rw [map_zero, sub_self, sub_zero]
  · have h1 := Canon.affineBoundary_homotopy k c
    rw [affineBoundary_eq, affineBoundary_eq, subdivideAffine_eq] at h1
    rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, eq_sub_of_add_eq h1,
      eq_sub_of_add_eq (boundary_subdivisionHomotopy (convex_stdSimplex ℝ _) c)]
    abel

end Published2.Links.AffineChains
