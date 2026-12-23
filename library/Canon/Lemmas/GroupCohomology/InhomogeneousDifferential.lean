/-
The inhomogeneous differential of a group with values in a module as a single sum, its agreement
with the differential of Mathlib's complex of inhomogeneous cochains, and the vanishing of the
composite of two consecutive differentials.
-/
import Canon.GroupCohomology.InhomogeneousCochains
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The inhomogeneous differential squares to zero

`groupCohomology.inhomogeneousDifferential G M r` is the differential in degree `r` of Mathlib's
complex `groupCohomology.inhomogeneousCochains` of the representation of `G` on `M`, and so two
consecutive differentials compose to zero.
-/

namespace groupCohomology

/-- The inhomogeneous differential as a single sum: the tuples `Fin.contractNth j (· * ·) g` for
`j = 0, …, r`, the last of which forgets the last entry of `g`, take the place of the sum and
of the last term of the definition. -/
theorem inhomogeneousDifferential_apply_eq_sum_contractNth (G : Type*) [Group G] (M : Type*)
    [AddCommGroup M] [DistribMulAction G M] (r : ℕ) (φ : (Fin r → G) → M)
    (g : Fin (r + 1) → G) :
    inhomogeneousDifferential G M r φ g = g 0 • φ (fun i => g i.succ) +
      ∑ j : Fin (r + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j (· * ·) g) := by
  have hlast : Fin.contractNth (Fin.last r) (· * ·) g = Fin.init g :=
    funext fun k => Fin.contractNth_apply_of_lt _ _ _ _ k.2
  rw [Fin.sum_univ_castSucc, hlast, ← add_assoc]
  rfl

variable (G : Type) [Group G] (M : Type) [AddCommGroup M] [DistribMulAction G M]

/-- The differential in degree `r` of Mathlib's complex of inhomogeneous cochains of the
representation of `G` on `M` is `groupCohomology.inhomogeneousDifferential G M r`. -/
theorem inhomogeneousCochains_d_hom_apply (r : ℕ) (φ : (Fin r → G) → M) :
    (inhomogeneousCochains.d (Rep.ofDistribMulAction ℤ G M) r).hom φ =
      inhomogeneousDifferential G M r φ := by
  funext g
  rw [inhomogeneousDifferential_apply_eq_sum_contractNth]
  rfl

/-- Two consecutive inhomogeneous differentials compose to zero. -/
theorem inhomogeneousDifferential_inhomogeneousDifferential (r : ℕ) (φ : (Fin r → G) → M) :
    inhomogeneousDifferential G M (r + 1) (inhomogeneousDifferential G M r φ) = 0 := by
  rw [← inhomogeneousCochains_d_hom_apply, ← inhomogeneousCochains_d_hom_apply]
  have h := inhomogeneousCochains.d_comp_d (Rep.ofDistribMulAction ℤ G M) (n := r)
  exact congrArg (fun f => f.hom φ) h

end groupCohomology
