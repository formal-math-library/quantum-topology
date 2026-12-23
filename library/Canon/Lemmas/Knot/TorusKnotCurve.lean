/-
The carrier of the parametrised torus knot `T(p, q)` as the image of a curve of the circle.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.CliffordCurves

/-!
# The carrier of a torus knot

The torus knot `Knot.torusKnot p q h` is parametrised by a real angle.  Its carrier, a subset of
the 3-sphere, is the image of the curve `Knot.cliffordCurve p q : z ↦ (z ^ q, z ^ p)/√2` of the
unit circle.
-/

namespace Knot

/-- The carrier of the torus knot `T(p, q)`, for coprime `p` and `q`, is the image of the curve
`z ↦ (z ^ q, z ^ p)/√2` of the unit circle. -/
theorem carrier_torusKnot_eq_range_cliffordCurve (p q : ℤ) (h : Int.gcd p q = 1) :
    (torusKnot p q h).carrier = Set.range (cliffordCurve p q) := by
  have key : ∀ (i : Fin 1) (t : ℝ),
      (torusKnot p q h) i t = cliffordCurve p q (Circle.exp t) := by
    intro i t
    apply Subtype.ext
    rw [coe_cliffordCurve_exp]
    show torusCurve p q 0 t = _
    unfold torusCurve
    rw [h]
    simp
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨Circle.exp t, (key i t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨0, t, key 0 t⟩

end Knot
