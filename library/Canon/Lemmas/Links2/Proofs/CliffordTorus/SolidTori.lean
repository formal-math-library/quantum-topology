/-
The two solid tori of the three-sphere: the proofs and the official notions.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Published3.Topology.CliffordTorus

/-!
# The two solid tori of the three-sphere

The proofs compare the two sums of squares of coordinates with each other, the official solid tori
compare one of them with `1 / 2`.  On the unit sphere this is the same condition.

## Main statements

* `Published2.Links.CliffordTorus.lowerBody_eq`, `Published2.Links.CliffordTorus.upperBody_eq`: the
  two solid tori agree.
-/

namespace Published2.Links.CliffordTorus

open FloerAnalysis

/-- The squares of the four coordinates of a point of the unit sphere add up to one. -/
theorem sum_sq_eq_one (x : CliffordDiagram.Sphere) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + (x.1 2 ^ 2 + x.1 3 ^ 2) = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.1
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

/-- The lower solid torus of the proofs is the official first solid torus. -/
theorem lowerBody_eq : CliffordDiagram.lowerBody = Published3.cliffordLower := by
  ext x
  have h := sum_sq_eq_one x
  simp only [Published3.cliffordLower, Set.mem_ofPred_eq]
  constructor <;> intro hx <;> linarith

/-- The upper solid torus of the proofs is the official second solid torus. -/
theorem upperBody_eq : CliffordDiagram.upperBody = Published3.cliffordUpper := by
  ext x
  have h := sum_sq_eq_one x
  simp only [Published3.cliffordUpper, Set.mem_ofPred_eq]
  constructor <;> intro hx <;> linarith

end Published2.Links.CliffordTorus
