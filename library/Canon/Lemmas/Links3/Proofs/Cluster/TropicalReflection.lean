/-
Two versions of the form and the reflections of a bipartite block.
-/
import Canon.Lemmas.Cluster.Bipartite.ExpansionOrbit
import Canon.Published3.Cluster.TropicalReflection
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The form and the reflections of a bipartite block

Here `a k l` is the number of edges between the members `k` and `l` of a finite set `J` of vertices.
The quadratic form `Cluster.blockForm` of such a block is that of its Cartan matrix `2 - a`.

The reflection `Cluster.blockReflect` replaces the coordinate at each vertex of sign `1` by the sum
over its neighbours less the old coordinate.  The official piecewise-linear involution
`Published3.Cluster.tropicalReflection` leaves the negative coordinates out of this sum.  So the two
agree at the vectors whose coordinates at all neighbours of vertices of sign `1` are not negative,
and only at these.
-/

namespace Published3.Links.TropicalReflection

variable {ι : Type*} [DecidableEq ι] (a : ι → ι → ℕ) (J : Finset ι)

/-- **The form of a block is the quadratic form of its Cartan matrix.** -/
theorem toQuadraticForm'_eq_blockForm (v : ι → ℤ) :
    (2 - .of fun k l : J => (a l k : ℤ) : Matrix J J ℤ).toQuadraticForm' (fun k => v k) =
      _root_.Cluster.blockForm a J v := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
    Matrix.sub_mulVec, Matrix.ofNat_mulVec, _root_.Cluster.blockForm, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_coe_sort]
  rfl

/-- **The reflection of a block is the official involution exactly at the vectors that are not
negative at the neighbours of the reflected vertices.** -/
theorem tropicalReflection_eq_blockReflect_iff (h0 : ∀ j ∈ J, a j j = 0) (e : ι → ℤˣ) (γ : ι → ℤ) :
    (∀ j : J, Cluster.tropicalReflection (I := J) (2 - .of fun k l => (a l k : ℤ)) (fun j => e j) 1
      (fun j => γ j) j = _root_.Cluster.blockReflect a J (fun j => e j) γ j) ↔
    ∀ j ∈ J, e j = 1 → ∀ k ∈ J, a k j ≠ 0 → 0 ≤ γ k := by
  rw [Subtype.forall]
  refine forall₂_congr fun j hj => ?_
  by_cases he : e j = 1
  · have h1 : ∑ k ∈ Finset.univ.erase (⟨j, hj⟩ : J),
        (2 - .of fun k l => (a l k : ℤ) : Matrix J J ℤ) ⟨j, hj⟩ k * max (γ k) 0 =
          -∑ k ∈ J, (a k j : ℤ) * max (γ k) 0 := by
      rw [← Finset.sum_coe_sort J, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : J)),
        h0 j hj, Nat.cast_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Matrix.sub_apply, Matrix.ofNat_apply, if_neg (Finset.ne_of_mem_erase hk).symm]
      simp
    have h2 : (∑ k ∈ J, (a k j : ℤ) * max (γ k) 0 = ∑ k ∈ J, (a k j : ℤ) * γ k) ↔
        ∀ k ∈ J, a k j ≠ 0 → 0 ≤ γ k := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_zero_iff_of_nonneg fun k _ => ?_]
      · refine forall₂_congr fun k _ => ?_
        rw [← mul_sub, mul_eq_zero, or_iff_not_imp_left, sub_eq_zero, max_eq_left_iff]
        simp
      · rw [← mul_sub]
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (le_max_left _ _))
    simp only [Cluster.tropicalReflection, _root_.Cluster.blockReflect, he, h1, if_true, hj,
      Units.val_one, and_self, sub_neg_eq_add, true_imp_iff]
    rw [← h2, neg_add_eq_sub, sub_left_inj]
  · simp [Cluster.tropicalReflection, _root_.Cluster.blockReflect, he]

end Published3.Links.TropicalReflection
