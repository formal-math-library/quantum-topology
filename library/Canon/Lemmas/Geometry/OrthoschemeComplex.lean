/-
Coordinates in orthoscheme complexes.
-/
import Canon.Geometry.Metric.OrthoschemeComplex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval

/-!
# Coordinates in orthoscheme complexes

The squared distance in a simplex is a sum over the places between the lowest and the highest
rank, the edges have the length `√k`, the distance in coordinates is a lower bound for the metric,
so segments in a simplex are shortest, and the average rank is Lipschitz for the metric.
-/

open scoped ENNReal

namespace Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- Below all ranks of its vertices a point has coordinate `1`. -/
theorem coord_eq_one {p : OrthoschemeComplex K rank} {i : ℤ}
    (h : ∀ v ∈ p.weight.support, i < rank v) : coord p i = 1 := by
  conv_rhs => rw [← p.sum_weight]
  exact Finset.sum_congr rfl fun v hv => if_pos (h v hv)

/-- Above all ranks of its vertices a point has coordinate `0`. -/
theorem coord_eq_zero {p : OrthoschemeComplex K rank} {i : ℤ}
    (h : ∀ v ∈ p.weight.support, rank v ≤ i) : coord p i = 0 :=
  Finset.sum_eq_zero fun v hv => if_neg (h v hv).not_gt

/-- The squared distance in coordinates, summed between bounds on the ranks of the vertices. -/
theorem sq_coordDist {p q : OrthoschemeComplex K rank} {lo hi : ℤ}
    (hp : ∀ v ∈ p.weight.support, lo ≤ rank v ∧ rank v ≤ hi)
    (hq : ∀ v ∈ q.weight.support, lo ≤ rank v ∧ rank v ≤ hi) :
    coordDist p q ^ 2 = ∑ i ∈ Finset.Ico lo hi, (coord p i - coord q i) ^ 2 := by
  have h : ∑ᶠ i : ℤ, (coord p i - coord q i) ^ 2 =
      ∑ i ∈ Finset.Ico lo hi, (coord p i - coord q i) ^ 2 := by
    refine finsum_eq_finsetSum_of_support_subset _ fun i hi' => ?_
    rw [Finset.coe_Ico, Set.mem_Ico]
    by_contra hc
    refine hi' (show (coord p i - coord q i) ^ 2 = 0 from ?_)
    rcases not_and_or.1 hc with h1 | h1
    · rw [coord_eq_one fun v hv => (not_le.1 h1).trans_le (hp v hv).1,
        coord_eq_one fun v hv => (not_le.1 h1).trans_le (hq v hv).1]
      ring
    · rw [coord_eq_zero fun v hv => (hp v hv).2.trans (not_lt.1 h1),
        coord_eq_zero fun v hv => (hq v hv).2.trans (not_lt.1 h1)]
      ring
  rw [coordDist, h, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- The point at a vertex. -/
noncomputable def vertex (K : AbstractSimplicialComplex V) (rank : V → ℤ) (v : V) :
    OrthoschemeComplex K rank where
  weight := Finsupp.single v 1
  weight_nonneg x := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  sum_weight := by simp
  support_mem := by
    rw [Finsupp.support_single v one_ne_zero]
    exact K.singleton_mem v

@[simp]
theorem support_weight_vertex (v : V) : (vertex K rank v).weight.support = {v} :=
  Finsupp.support_single v one_ne_zero

/-- Two vertices with ranks `r ≤ r + k` are `√k` apart in coordinates. -/
theorem coordDist_vertex {v w : V} (h : rank v ≤ rank w) :
    coordDist (vertex K rank v) (vertex K rank w) = √((rank w : ℝ) - rank v) := by
  have hs : coordDist (vertex K rank v) (vertex K rank w) ^ 2 = (rank w : ℝ) - rank v := by
    rw [sq_coordDist (lo := rank v) (hi := rank w) (by simp [h]) (by simp [h])]
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
      mul_one, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega), Int.cast_sub]
    rw [Finset.mem_Ico] at hi
    simp [coord, vertex, hi.1.not_gt, hi.2]
  rw [← hs, Real.sqrt_sq (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]

/-- In a common simplex the segment has the length of the coordinates. -/
theorem stepLength_eq {p q : OrthoschemeComplex K rank} {t : Finset V} (ht : t ∈ K.faces)
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    stepLength p q = ENNReal.ofReal (coordDist p q) := by
  classical
  exact if_pos ⟨t, ht, hp, hq⟩

/-- In a common simplex the distance is at most that of the coordinates. -/
theorem edist_le_coordDist {p q : OrthoschemeComplex K rank} {t : Finset V} (ht : t ∈ K.faces)
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    edist p q ≤ ENNReal.ofReal (coordDist p q) :=
  iInf_le_of_le [] (stepLength_eq ht hp hq).le

/-- A bound on segments by a distance passes to the metric. -/
theorem le_edist_of_forall_segment (d : OrthoschemeComplex K rank → OrthoschemeComplex K rank → ℝ)
    (hd : ∀ p r q, d p q ≤ d p r + d r q)
    (hseg : ∀ p q (t : Finset V), t ∈ K.faces → p.weight.support ⊆ t → q.weight.support ⊆ t →
      d p q ≤ coordDist p q)
    (p q : OrthoschemeComplex K rank) : ENNReal.ofReal (d p q) ≤ edist p q := by
  classical
  have hstep : ∀ p q, ENNReal.ofReal (d p q) ≤ stepLength p q := fun p q => by
    rw [stepLength]
    split_ifs with h
    · obtain ⟨t, ht, hp, hq⟩ := h
      exact ENNReal.ofReal_le_ofReal (hseg p q t ht hp hq)
    · exact le_top
  refine le_iInf fun l => ?_
  induction l generalizing p with
  | nil => exact hstep p q
  | cons r l ih =>
    exact ((ENNReal.ofReal_le_ofReal (hd p r q)).trans ENNReal.ofReal_add_le).trans
      (add_le_add (hstep p r) (ih r))

open Classical in
/-- The distance in coordinates obeys the triangle inequality, also outside a simplex. -/
theorem coordDist_triangle (p r q : OrthoschemeComplex K rank) :
    coordDist p q ≤ coordDist p r + coordDist r q := by
  set U := p.weight.support ∪ r.weight.support ∪ q.weight.support
  set N : ℤ := ∑ v ∈ U, |rank v|
  have hb : ∀ a : OrthoschemeComplex K rank, a.weight.support ⊆ U →
      ∀ v ∈ a.weight.support, -N ≤ rank v ∧ rank v ≤ N := fun a ha v hv =>
    abs_le.1 (Finset.single_le_sum (f := fun u => |rank u|) (fun u _ => abs_nonneg _) (ha hv))
  let e : OrthoschemeComplex K rank → EuclideanSpace ℝ (Finset.Ico (-N) N) := fun a =>
    WithLp.toLp 2 fun i => coord a i
  have he : ∀ a b : OrthoschemeComplex K rank, a.weight.support ⊆ U → b.weight.support ⊆ U →
      coordDist a b = dist (e a) (e b) := fun a b ha hb' => by
    refine (sq_eq_sq₀ (show 0 ≤ coordDist a b from Real.sqrt_nonneg _) dist_nonneg).1 ?_
    rw [EuclideanSpace.dist_sq_eq, sq_coordDist (hb a ha) (hb b hb'), ← Finset.sum_coe_sort]
    simp [e, Real.dist_eq, sq_abs]
  rw [he p q (by grind) (by grind), he p r (by grind) (by grind), he r q (by grind) (by grind)]
  exact dist_triangle _ _ _

/-- The metric is at least the distance in coordinates. -/
theorem coordDist_le_edist (p q : OrthoschemeComplex K rank) :
    ENNReal.ofReal (coordDist p q) ≤ edist p q :=
  le_edist_of_forall_segment coordDist coordDist_triangle (fun _ _ _ _ _ _ => le_rfl) p q

/-- Straight segments in a simplex are shortest. -/
theorem edist_eq_coordDist_of_subset {p q : OrthoschemeComplex K rank} {t : Finset V}
    (ht : t ∈ K.faces) (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    edist p q = ENNReal.ofReal (coordDist p q) :=
  (edist_le_coordDist ht hp hq).antisymm (coordDist_le_edist p q)

/-- The average rank of the vertices of a point. -/
noncomputable def height (p : OrthoschemeComplex K rank) : ℝ :=
  p.weight.sum fun v w => w * rank v

/-- The average rank is the sum of the coordinates between bounds on the ranks. -/
theorem height_eq {p : OrthoschemeComplex K rank} {lo hi : ℤ}
    (hp : ∀ v ∈ p.weight.support, lo ≤ rank v ∧ rank v ≤ hi) :
    height p = lo + ∑ i ∈ Finset.Ico lo hi, coord p i := by
  have hv : ∀ v ∈ p.weight.support,
      ∑ i ∈ Finset.Ico lo hi, (if i < rank v then p.weight v else 0) =
        p.weight v * rank v - p.weight v * lo := fun v hv => by
    obtain ⟨h1, h2⟩ := hp v hv
    rw [← Finset.sum_filter, Finset.Ico_filter_lt, min_eq_right h2, Finset.sum_const,
      Int.card_Ico, nsmul_eq_mul, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hsum : ∑ v ∈ p.weight.support, p.weight v = 1 := p.sum_weight
  simp only [coord, Finsupp.sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl hv, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul]
  simp only [height, Finsupp.sum]
  ring

/-- If every simplex has ranks in an interval of length `N`, the average rank moves by at most
`√N` times the length. -/
theorem abs_height_sub_div_le_edist (N : ℕ)
    (hN : ∀ t ∈ K.faces, ∀ v ∈ t, ∀ w ∈ t, rank w ≤ rank v + N)
    (p q : OrthoschemeComplex K rank) :
    ENNReal.ofReal (|height p - height q| / √N) ≤ edist p q := by
  refine le_edist_of_forall_segment (fun p q => |height p - height q| / √N)
    (fun p r q => ?_) (fun p q t ht hp hq => ?_) p q
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) (Real.sqrt_nonneg _)
  · obtain ⟨v, hv, hmin⟩ := t.exists_min_image rank (K.isRelLowerSet_faces ht).1
    have hb : ∀ r : OrthoschemeComplex K rank, r.weight.support ⊆ t →
        ∀ w ∈ r.weight.support, rank v ≤ rank w ∧ rank w ≤ rank v + N :=
      fun r hr w hw => ⟨hmin w (hr hw), hN t ht v hv w (hr hw)⟩
    refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rw [height_eq (hb p hp), height_eq (hb q hq), add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine (pow_le_pow_iff_left₀ (abs_nonneg _)
      (mul_nonneg (show 0 ≤ coordDist p q from Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          two_ne_zero).1 ?_
    rw [mul_pow, sq_abs, sq_coordDist (hb p hp) (hb q hq), Real.sq_sqrt (Nat.cast_nonneg _),
      mul_comm]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    simp

end Geometry.OrthoschemeComplex
