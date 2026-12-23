import Canon.Other.Proofs.CharacterVariety.NewtonPolygon
import Canon.Skein.CharacterVariety.APolynomial

/-!
# Newton polygons

`Canon.CharacterVariety.newtonPolygon` is the convex hull of a set of exponent pairs, and is used
with the exponents of a polynomial in two variables.  The official `Skein.newtonPolygon` is the
convex hull of the support of a finitely supported family of coefficients on `ℤ²`.

## Main results

* `Published2.Links.CharacterVariety.newtonPolygon_support`: the two agree on supports.
* `Published2.Links.CharacterVariety.newtonPolygon_exponentSupport`: they agree on polynomials.
* `Published2.Links.CharacterVariety.exists_newtonPolygon_eq_iff`: every finite set of exponents is
  covered, and no other one.
-/

open Canon.CharacterVariety Polynomial

namespace Published2.Links.CharacterVariety

/-- **Newton polygons.**  The Newton polygon of the exponents with a nonzero coefficient is the
official Newton polygon of the family of coefficients. -/
theorem newtonPolygon_support {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) :
    newtonPolygon (z.support : Set (ℤ × ℤ)) = Skein.newtonPolygon z :=
  rfl

/-- **The Newton polygon of a polynomial in two variables.**  For `p = ∑ aᵢⱼ xⁱ yʲ` the Newton
polygon of the exponents of `p` is the official Newton polygon of the family with the value `aᵢⱼ` at
`(i, j)`. -/
theorem newtonPolygon_exponentSupport {R : Type*} [Semiring R] (p : R[X][X]) :
    newtonPolygon (exponentSupport p) = Skein.newtonPolygon
      (p.sum fun i c => c.sum fun j a => Finsupp.single ((i : ℤ), (j : ℤ)) a) := by
  classical
  rw [← newtonPolygon_support]
  congr 1
  ext ⟨a, b⟩
  simp only [Polynomial.sum_def, exponentSupport, Set.mem_ofPred_eq, Finset.mem_coe,
    Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, ⟨rfl, rfl⟩, h⟩
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simpa using h
    · intro j' _ hj
      simp [hj]
    · simp [h]
    · intro i' _ hi
      simp [hi]
    · intro hi
      exact absurd (by simp [notMem_support_iff.1 hi]) h
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨hij, h0⟩ := ite_ne_right_iff.1 hj
    exact ⟨i, j, ⟨hij.1.symm, hij.2.symm⟩, h0⟩

/-- **The sets of exponents that occur.**  The convex hull of a set of exponents is the official
Newton polygon of some family of coefficients exactly when the set is finite. -/
theorem exists_newtonPolygon_eq_iff (s : Set (ℤ × ℤ)) :
    (∃ z : ℤ × ℤ →₀ ℤ, Skein.newtonPolygon z = newtonPolygon s) ↔ s.Finite := by
  constructor
  · rintro ⟨z, hz⟩
    have hb : Bornology.IsBounded (newtonPolygon s) := hz ▸ isBounded_convexHull.2
      (z.support.finite_toSet.image _).isBounded
    obtain ⟨r, hr⟩ := hb.exists_norm_le
    refine ((Set.finite_Icc ⌈-r⌉ ⌊r⌋).prod (Set.finite_Icc ⌈-r⌉ ⌊r⌋)).subset fun e he => ?_
    have h := norm_prod_le_iff.1 (hr _ (subset_convexHull ℝ _ (Set.mem_image_of_mem realPoint he)))
    simp only [realPoint, Real.norm_eq_abs, abs_le] at h
    exact ⟨⟨Int.ceil_le.2 h.1.1, Int.le_floor.2 h.1.2⟩, ⟨Int.ceil_le.2 h.2.1, Int.le_floor.2 h.2.2⟩⟩
  · intro hs
    exact ⟨Finsupp.indicator hs.toFinset fun _ _ => 1, by
      rw [← newtonPolygon_support]
      congr 1
      ext e
      simp [Finsupp.indicator_apply]⟩

end Published2.Links.CharacterVariety
