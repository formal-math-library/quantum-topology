/-
The barycentric coordinates in an orthoscheme complex as functions of the distance.
-/
import Canon.Lemmas.Geometry.OrthoschemeComplex
import Mathlib.Topology.EMetricSpace.Basic

/-!
# Weights in orthoscheme complexes

When the ranks are injective on every simplex, the weight of a vertex of rank `r` in a simplex is
the drop of the coordinates from the place `r - 1` to the place `r`. So every weight is
`2`-Lipschitz for the orthoscheme metric, points at distance `0` are equal, and a point near one
with a positive weight at a vertex keeps that vertex.

## Main results

* `Geometry.OrthoschemeComplex.abs_weight_sub_le_two_mul_edist`: weights are Lipschitz.
* `Geometry.OrthoschemeComplex.eq_of_edist_eq_zero`: the distance separates points.
* `Geometry.OrthoschemeComplex.mem_support_of_edist_lt`: nearby points share a vertex.
-/

open scoped ENNReal

namespace Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- The weights of a point, summed over any finite set that contains its vertices, give the
coordinates. -/
theorem coord_eq_sum {p : OrthoschemeComplex K rank} {t : Finset V}
    (hp : p.weight.support ⊆ t) (i : ℤ) :
    coord p i = ∑ v ∈ t, if i < rank v then p.weight v else 0 :=
  Finsupp.sum_of_support_subset _ hp _ fun v _ => by split_ifs <;> rfl

/-- The coordinate in a place inside a simplex is at most the distance in coordinates. -/
theorem abs_coord_sub_le_coordDist {p q : OrthoschemeComplex K rank} (i : ℤ) :
    |coord p i - coord q i| ≤ coordDist p q := by
  classical
  set t := p.weight.support ∪ q.weight.support with ht
  obtain ⟨lo, hlo⟩ := (t.image rank).bddBelow
  obtain ⟨hi, hhi⟩ := (t.image rank).bddAbove
  have hb : ∀ r : OrthoschemeComplex K rank, r.weight.support ⊆ t → ∀ v ∈ r.weight.support,
      min lo i ≤ rank v ∧ rank v ≤ max hi (i + 1) := fun r hr v hv =>
    ⟨(min_le_left _ _).trans (hlo (Finset.mem_image_of_mem _ (hr hv))),
      (hhi (Finset.mem_image_of_mem _ (hr hv))).trans (le_max_left _ _)⟩
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sq_coordDist (hb p Finset.subset_union_left) (hb q Finset.subset_union_right)]
  exact Finset.single_le_sum (f := fun j => (coord p j - coord q j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_Ico.2 ⟨min_le_right _ _,
      lt_of_lt_of_le (lt_add_one i) (le_max_right _ _)⟩)

/-- In a simplex with distinct ranks the weight of a vertex is a drop of the coordinates. -/
theorem weight_eq_coord_sub_coord {p : OrthoschemeComplex K rank} {t : Finset V}
    (hp : p.weight.support ⊆ t) (hinj : Set.InjOn rank (t : Set V)) {v : V} (hv : v ∈ t) :
    p.weight v = coord p (rank v - 1) - coord p (rank v) := by
  rw [coord_eq_sum hp, coord_eq_sum hp, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem v hv]
  · simp
  · intro w hw hwv
    have : rank w ≠ rank v := fun h => hwv (hinj hw hv h)
    split_ifs <;> first | omega | simp

/-- When the ranks are injective on each simplex, every weight is `2`-Lipschitz. -/
theorem abs_weight_sub_le_two_mul_edist
    (hinj : ∀ t ∈ K.faces, Set.InjOn rank (t : Set V)) (v : V)
    (p q : OrthoschemeComplex K rank) :
    ENNReal.ofReal (|p.weight v - q.weight v| / 2) ≤ edist p q := by
  refine le_edist_of_forall_segment (fun p q => |p.weight v - q.weight v| / 2)
    (fun p r q => ?_) (fun p q t ht hp hq => ?_) p q
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) two_pos.le
  · rw [div_le_iff₀ two_pos]
    by_cases hv : v ∈ t
    · rw [weight_eq_coord_sub_coord hp (hinj t ht) hv, weight_eq_coord_sub_coord hq (hinj t ht) hv]
      have h1 := abs_coord_sub_le_coordDist (p := p) (q := q) (rank v - 1)
      have h2 := abs_coord_sub_le_coordDist (p := p) (q := q) (rank v)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [Finsupp.notMem_support_iff.1 fun h => hv (hp h),
        Finsupp.notMem_support_iff.1 fun h => hv (hq h), sub_zero, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) two_pos.le

/-- When the ranks are injective on each simplex, points at distance `0` are equal. -/
theorem eq_of_edist_eq_zero (hinj : ∀ t ∈ K.faces, Set.InjOn rank (t : Set V))
    {p q : OrthoschemeComplex K rank} (h : edist p q = 0) : p = q := by
  ext v
  have hv := (abs_weight_sub_le_two_mul_edist hinj v p q).trans h.le
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hv
  have := abs_nonneg (p.weight v - q.weight v)
  exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))

/-- A point closer than half the weight of `v` at `p` still has the vertex `v`. -/
theorem mem_support_of_edist_lt (hinj : ∀ t ∈ K.faces, Set.InjOn rank (t : Set V))
    {p q : OrthoschemeComplex K rank} {v : V}
    (h : edist p q < ENNReal.ofReal (p.weight v / 2)) : v ∈ q.weight.support := by
  rw [Finsupp.mem_support_iff]
  intro hq
  have h' := ((abs_weight_sub_le_two_mul_edist hinj v p q).trans_lt h).ne
  rw [hq, sub_zero, abs_of_nonneg (p.weight_nonneg v)] at h'
  exact h' rfl

/-- In a simplex with at most `N + 1` vertices some weight is at least `1 / (N + 1)`. -/
theorem exists_le_weight {N : ℕ} (hN : ∀ t ∈ K.faces, t.card ≤ N + 1)
    (p : OrthoschemeComplex K rank) :
    ∃ v ∈ p.weight.support, 1 / (N + 1 : ℝ) ≤ p.weight v := by
  refine Finset.exists_le_of_sum_le (K.isRelLowerSet_faces p.support_mem).1 ?_
  rw [Finset.sum_const, nsmul_eq_mul, show ∑ v ∈ p.weight.support, p.weight v = 1 from p.sum_weight,
    mul_one_div, div_le_one (by positivity)]
  exact_mod_cast hN _ p.support_mem

end Geometry.OrthoschemeComplex
