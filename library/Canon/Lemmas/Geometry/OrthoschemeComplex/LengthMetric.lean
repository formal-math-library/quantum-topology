/-
The orthoscheme metric as the length metric of the orthoschemes.
-/
import Canon.Lemmas.Geometry.OrthoschemeComplex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The orthoscheme metric is the length metric of the orthoschemes

Brady and McCammond give the simplex of a chain the shape of a standard orthoscheme, with the
elements of the chain at the corners that their ranks number.  The orthoscheme metric is the only
metric with these simplices in which distances are measured inside the simplices, that is, the
largest one.

## Main definitions

* `Geometry.orthoschemeCorner N j`: the corner number `j` of the standard orthoscheme in `ℝᴺ`.

## Main results

* `Geometry.OrthoschemeComplex.eq_orthoschemeMetric_iff`
-/

namespace Geometry

/-- The corner number `j` of the standard orthoscheme in `ℝᴺ`: its first `j` coordinates are `1`
and the others are `0`. -/
def orthoschemeCorner (N : ℕ) (j : ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if (i : ℤ) < j then 1 else 0

namespace OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- In a simplex with ranks from `r` to `r + N` the distance in coordinates is that of the
combinations of the corners of the standard orthoscheme. -/
theorem ofReal_coordDist_eq_edist {t : Finset V} {r : ℤ} {N : ℕ}
    (ht : ∀ v ∈ t, r ≤ rank v ∧ rank v ≤ r + N) {p q : Point K rank}
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    ENNReal.ofReal (coordDist p q) =
      edist (∑ v ∈ t, p.weight v • orthoschemeCorner N (rank v - r))
        (∑ v ∈ t, q.weight v • orthoschemeCorner N (rank v - r)) := by
  have key {a : Point K rank} (ha : a.weight.support ⊆ t) (i : Fin N) :
      (∑ v ∈ t, a.weight v • orthoschemeCorner N (rank v - r)) i = coord a (r + i) := by
    rw [coord, Finsupp.sum_of_support_subset _ ha _ (by simp), WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [orthoschemeCorner, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact if_congr lt_sub_iff_add_lt' rfl rfl
  rw [edist_dist, EuclideanSpace.dist_eq]
  simp only [key hp, key hq, Real.dist_eq, sq_abs]
  have h0 : 0 ≤ coordDist p q := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h0, sq_coordDist (fun v hv => ht v (hp hv)) fun v hv => ht v (hq hv)]
  congr 2
  symm
  refine Finset.sum_nbij (fun i : Fin N => r + (i : ℤ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun i hi => ?_) fun _ _ => rfl
  · simp
  · exact Fin.ext (by simpa using h)
  · have h1 := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
    exact ⟨⟨(i - r).toNat, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), by simp; omega⟩

/-- A metric that is nowhere larger than the orthoscheme metric on a simplex is nowhere larger. -/
theorem edist_le_lengthDist_of_segments {m : PseudoEMetricSpace (Point K rank)}
    (h : ∀ t ∈ K.faces, ∀ p q : Point K rank, p.weight.support ⊆ t → q.weight.support ⊆ t →
      m.edist p q ≤ ENNReal.ofReal (coordDist p q)) (p q : Point K rank) :
    m.edist p q ≤ lengthDist p q := by
  classical
  have hs (a b : Point K rank) : m.edist a b ≤ stepLength a b := by
    unfold stepLength
    split_ifs with h1
    · obtain ⟨t, ht, ha, hb⟩ := h1
      exact h t ht a b ha hb
    · exact le_top
  refine le_iInf fun l => ?_
  induction l generalizing p with
  | nil => exact hs p q
  | cons r l ih => exact (m.edist_triangle p r q).trans (add_le_add (hs p r) (ih r))

/-- A metric is the orthoscheme metric exactly when it is that of the coordinates on each simplex
and is the largest metric with its values on the simplices. -/
theorem eq_orthoschemeMetric_iff_coordDist {m : PseudoEMetricSpace (Point K rank)} :
    m = instPseudoEMetricSpace ↔
      (∀ t ∈ K.faces, ∀ p q : Point K rank, p.weight.support ⊆ t → q.weight.support ⊆ t →
        m.edist p q = ENNReal.ofReal (coordDist p q)) ∧
      ∀ m' : PseudoEMetricSpace (Point K rank),
        (∀ t ∈ K.faces, ∀ p q : Point K rank, p.weight.support ⊆ t → q.weight.support ⊆ t →
          m'.edist p q ≤ m.edist p q) → ∀ p q, m'.edist p q ≤ m.edist p q := by
  constructor
  · rintro rfl
    have h1 (t) (ht : t ∈ K.faces) (p q : Point K rank) (hp : p.weight.support ⊆ t)
        (hq : q.weight.support ⊆ t) := edist_eq_coordDist_of_subset ht hp hq
    exact ⟨h1, fun m' h2 => edist_le_lengthDist_of_segments fun t ht p q hp hq =>
      (h2 t ht p q hp hq).trans (h1 t ht p q hp hq).le⟩
  · rintro ⟨h1, h2⟩
    refine PseudoEMetricSpace.ext (EDist.ext (funext₂ fun p q => le_antisymm ?_ ?_))
    · exact edist_le_lengthDist_of_segments (fun t ht p q hp hq => (h1 t ht p q hp hq).le) p q
    · exact h2 instPseudoEMetricSpace (fun t ht p q hp hq =>
        (edist_eq_coordDist_of_subset ht hp hq).le.trans (h1 t ht p q hp hq).ge) p q

/-- **The orthoscheme metric is the length metric whose simplices are standard orthoschemes.**  A
metric on the points is `Geometry.OrthoschemeComplex.instPseudoEMetricSpace` exactly when two
conditions hold.  A simplex with ranks from `r` to `r + N` is isometric to the simplex of the
corners of the standard orthoscheme in `ℝᴺ`, a vertex of rank `r + j` corresponding to the corner
`j`.  And no metric that is nowhere larger on the simplices is larger elsewhere. -/
theorem eq_orthoschemeMetric_iff {m : PseudoEMetricSpace (Point K rank)} :
    m = instPseudoEMetricSpace ↔
      (∀ t ∈ K.faces, ∀ (r : ℤ) (N : ℕ), (∀ v ∈ t, r ≤ rank v ∧ rank v ≤ r + N) →
        ∀ p q : Point K rank, p.weight.support ⊆ t → q.weight.support ⊆ t →
          m.edist p q = edist (∑ v ∈ t, p.weight v • orthoschemeCorner N (rank v - r))
            (∑ v ∈ t, q.weight v • orthoschemeCorner N (rank v - r))) ∧
      ∀ m' : PseudoEMetricSpace (Point K rank),
        (∀ t ∈ K.faces, ∀ p q : Point K rank, p.weight.support ⊆ t → q.weight.support ⊆ t →
          m'.edist p q ≤ m.edist p q) → ∀ p q, m'.edist p q ≤ m.edist p q := by
  refine eq_orthoschemeMetric_iff_coordDist.trans (and_congr_left' ?_)
  constructor
  · exact fun h t ht r N hr p q hp hq =>
      (h t ht p q hp hq).trans (ofReal_coordDist_eq_edist hr hp hq)
  · intro h t ht p q hp hq
    have hr (v) (hv : v ∈ t) : -((∑ w ∈ t, (rank w).natAbs : ℕ) : ℤ) ≤ rank v ∧
        rank v ≤ -((∑ w ∈ t, (rank w).natAbs : ℕ) : ℤ) + (2 * ∑ w ∈ t, (rank w).natAbs : ℕ) := by
      have h1 := Finset.single_le_sum (f := fun w => (rank w).natAbs) (fun _ _ => Nat.zero_le _) hv
      omega
    exact (h t ht _ _ hr p q hp hq).trans (ofReal_coordDist_eq_edist hr hp hq).symm

end OrthoschemeComplex

end Geometry
