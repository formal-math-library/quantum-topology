/-
Exchange of the two indices of a torus link, and its mirror image.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.TrefoilMirror

/-!
# Symmetries of torus links

As links with unnumbered components and without directions, `T(p, q)` is `T(q, p)`, and the
reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere carries `T(p, q)` to
`T(p, -q)`.  Each of the two torus links is carried to the other, with its curves run backwards,
by an explicit linear isometry of `ℝ⁴`, curve by curve.

* `Knot.torusLink_unorientedEquivalent_swap`;
* `Knot.torusLink_rotate_reflectFour_unorientedEquivalent`.
-/

open Real
open scoped Manifold ContDiff EuclideanSpace

namespace Knot

/-- The torus link `T(p, q)` is, up to numbering and directions, the torus link `T(q, p)`: the
rotation `(z₁, z₂) ↦ (conj z₂, conj z₁)` carries each curve of one onto a curve of the other,
run backwards. -/
theorem torusLink_unorientedEquivalent_swap (p q : ℤ) (h : Int.gcd p q = Int.gcd q p) :
    (torusLink p q).UnorientedEquivalent
      ((torusLink q p).sublink (finCongr h).toEmbedding) := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have i1 := (torusLink p q).isotopic_rotate_coordRotation h02 (-(π / 2))
  have i2 := ((torusLink p q).rotate
    (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).isotopic_rotate_coordRotation h13
    (-(π / 2))
  have i3 := (((torusLink p q).rotate
    (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).rotate
    (InnerProductGeometry.coordRotation 1 3 h13 (-(π / 2)))).isotopic_rotate_coordRotation h12 π
  have e : (((torusLink p q).rotate
      (InnerProductGeometry.coordRotation 0 2 h02 (-(π / 2)))).rotate
      (InnerProductGeometry.coordRotation 1 3 h13 (-(π / 2)))).rotate
      (InnerProductGeometry.coordRotation 1 2 h12 π) =
      ((torusLink q p).sublink (finCongr h).toEmbedding).reverse := by
    refine Link.ext fun i t => Subtype.ext ?_
    rw [Link.coe_rotate_apply, Link.coe_rotate_apply, Link.coe_rotate_apply]
    show InnerProductGeometry.coordRotation _ _ h12 π
      (InnerProductGeometry.coordRotation _ _ h13 (-(π / 2))
        (InnerProductGeometry.coordRotation _ _ h02 (-(π / 2)) (torusCurve p q i t))) =
      torusCurve q p i (-t)
    simp only [torusCurve, ← h]
    rw [add_comm ((q : ℝ) ^ 2) ((p : ℝ) ^ 2)]
    ext k
    simp only [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp [cos_add, sin_add, cos_sub, sin_sub] <;> ring
  exact ((i1.trans i2).trans i3).equivalent.unorientedEquivalent.trans
    (e ▸ (Link.unorientedEquivalent_reverse _).symm)

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` carries the torus link `T(p, q)` to the
torus link `T(p, -q)`, up to numbering and directions. -/
theorem torusLink_rotate_reflectFour_unorientedEquivalent (p q : ℤ)
    (h : Int.gcd p q = Int.gcd p (-q)) :
    ((torusLink p q).rotate reflectFour).UnorientedEquivalent
      ((torusLink p (-q)).sublink (finCongr h).toEmbedding) := by
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have e : ((torusLink p (-q)).sublink (finCongr h).toEmbedding).reverse.rotate
      (InnerProductGeometry.coordRotation 2 3 h23 π) = (torusLink p q).rotate reflectFour := by
    refine Link.ext fun i t => Subtype.ext ?_
    rw [Link.coe_rotate_apply, Link.coe_rotate_apply, reflectFour_apply]
    show InnerProductGeometry.coordRotation 2 3 h23 π (torusCurve p (-q) i (-t)) =
      !₂[torusCurve p q i t 0, torusCurve p q i t 1, -torusCurve p q i t 2, torusCurve p q i t 3]
    ext k
    simp only [InnerProductGeometry.coordRotation_apply]
    simp only [torusCurve, ← h, Int.neg_ediv_of_dvd (Int.gcd_dvd_right p q), Int.cast_neg,
      mul_neg, neg_div, sub_neg_eq_add, neg_sq]
    fin_cases k <;> simp [cos_add, sin_add, cos_sub, sin_sub]
    ring
  have i1 := ((torusLink p (-q)).sublink
    (finCongr h).toEmbedding).reverse.isotopic_rotate_coordRotation h23 π
  rw [e] at i1
  exact i1.symm.equivalent.unorientedEquivalent.trans (Link.unorientedEquivalent_reverse _).symm

end Knot
