/-
The span of the Jones polynomial: non-vanishing, orientations, mirror images.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# The breadth of the Jones polynomial as a diagram is reoriented or mirrored

* `LaurentPolynomial.breadth_invert`: inverting the variable keeps the breadth.
* `LinkPoly.jones_ne_zero_of_nonempty`: the Jones polynomial of a non-empty diagram is not zero,
  since its value at `t ^ (1 / 2) = 1` is `(-2) ^ (n - 1)`, `n` the number of components.
* `LinkPoly.associated_jones`: two orientations of one diagram give Jones polynomials that differ
  by a unit, and so of one breadth (`LinkPoly.breadth_jones_eq`).
* `LinkPoly.breadth_jones_mirror`: the mirror image, with any orientation, has the same breadth.
-/

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- Inverting the variable keeps the breadth. -/
theorem breadth_invert {R : Type*} [CommSemiring R] (f : R[T;T⁻¹]) :
    breadth (invert f) = breadth f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  · obtain ⟨r, s, -, hr, hs, h, hb⟩ := exists_extremes_breadth hf
    have hc : ∀ n, (invert f).coeff n = f.coeff (-n) := fun n => invert_apply f n
    rw [hb, breadth_eq_of_extremes (r := -s) (s := -r) (by rw [hc, neg_neg]; exact hs)
      (by rw [hc, neg_neg]; exact hr) fun n hn => by
        rw [hc] at hn
        have := h _ hn
        omega]
    congr 2
    omega

end LaurentPolynomial

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Jones polynomial of a diagram with a crossing or a component without crossings is not
zero. -/
theorem jones_ne_zero_of_nonempty (D : PD) (o : D.Orientation)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) : jones D o ≠ 0 := by
  have hn : 0 < D.numComponentsB := Nat.pos_of_ne_zero fun h => by
    have := D.numComponents_eq_zero_iff.1 h
    omega
  intro h
  have h1 := map_jonesAt (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) (isUnit_T 1).unit D o
  have hu : Units.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) : ℤ[T;T⁻¹] →* ℤ)
      (isUnit_T 1).unit = 1 := by
    ext
    simp
  rw [hu, jonesAt_one D o hn] at h1
  unfold jones at h
  rw [h, map_zero] at h1
  exact pow_ne_zero (D.numComponentsB - 1) (by norm_num : (-2 : ℤ) ≠ 0) h1.symm

/-- Two orientations of a diagram give Jones polynomials that differ by a unit. -/
theorem associated_jones (D : PD) (o o' : D.Orientation) :
    Associated (jones D o) (jones D o') := by
  have hu : ∀ o : D.Orientation,
      IsUnit ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card)) := fun o =>
    ((isUnit_one.neg.pow _).mul ((Units.isUnit _).pow _)).mul ((Units.isUnit _).pow _)
  unfold jones jonesAt
  exact (associated_unit_mul_left _ _ (hu o)).trans (associated_unit_mul_left _ _ (hu o')).symm

/-- The breadth of the Jones polynomial of a diagram does not depend on the orientation. -/
theorem breadth_jones_eq (D : PD) (o o' : D.Orientation) :
    (jones D o').breadth = (jones D o).breadth :=
  breadth_congr_of_associated (associated_jones D o' o)

/-- The mirror image of a diagram, with any orientation, has a Jones polynomial of the breadth of
that of the diagram. -/
theorem breadth_jones_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation) :
    (jones D.mirror o').breadth = (jones D o).breadth := by
  let o₀ : D.Orientation := ⟨o'.out, o'.out_edge, o'.out_opp, o'.loopDir⟩
  rw [jones_mirror D o₀ o' rfl, breadth_invert, breadth_jones_eq D o o₀]

end LinkPoly
