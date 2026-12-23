import Canon.Knot.Torus
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.TrefoilTorusKnot

/-!
# Trefoils on the Clifford torus are torus knots

Two trefoils that proofs write down by hand are torus knots `Knot.torusKnot` of the 3-sphere: the
curve `s ↦ (s², s³) / √2` is `T(3, 2)` itself, with the parameter in the unit circle, and the
trefoil of `ℝ³` with core radius `√2` is `T(-3, 2)`, its mirror image `T(3, 2)`, up to isotopy.
-/

open Real
open scoped Manifold ContDiff

namespace Published3.Links

/-- **The trefoil `s ↦ (s², s³) / √2`.** At the point `e^{it}` of the unit circle it is the point of
the torus knot `T(3, 2)` with parameter `t`. -/
theorem sphereTrefoil_exp_eq_torusKnot (h : Int.gcd 3 2 = 1) (t : ℝ) :
    Knot.SphereTrefoil.curve (Circle.exp t) = Knot.torusKnot 3 2 h 0 t := by
  have hp (n : ℕ) : (Circle.exp t : ℂ) ^ n = Complex.exp ((n * t : ℝ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  refine Subtype.ext ?_
  change Knot.SphereTrefoil.pt ((Circle.exp t : ℂ) ^ 2) ((Circle.exp t : ℂ) ^ 3)
    = Knot.torusCurve 3 2 0 t
  unfold Knot.torusCurve
  rw [hp, hp, h, Knot.euclidean_four_ext_iff]
  simp only [Knot.SphereTrefoil.pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  norm_num [div_eq_inv_mul]
  exact ⟨rfl, rfl⟩

/-- The trefoil `s ↦ (s², s³) / √2` and the torus knot `T(3, 2)` cover the same points of the
3-sphere. -/
theorem range_sphereTrefoil_eq_carrier_torusKnot (h : Int.gcd 3 2 = 1) :
    Set.range Knot.SphereTrefoil.curve = (Knot.torusKnot 3 2 h).carrier := by
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨0, Complex.arg s, by rw [← sphereTrefoil_exp_eq_torusKnot, Circle.exp_arg]⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨Circle.exp t, by rw [sphereTrefoil_exp_eq_torusKnot h, Subsingleton.elim i 0]⟩

/-- **The trefoil with core radius `√2`.** Seen in the 3-sphere, the trefoil
`t ↦ ((√2 + cos 3t) cos 2t, (√2 + cos 3t) sin 2t, sin 3t)` of `ℝ³` is isotopic to the torus knot
`T(-3, 2)`, and its mirror image is isotopic to `T(3, 2)`. -/
theorem cliffordTrefoil_isotopic_torusKnot (h : Int.gcd 3 2 = 1) (h' : Int.gcd (-3) 2 = 1) :
    Knot.TrefoilTorus.cliffordTrefoil.toSphere.IsotopicB (Knot.torusKnot (-3) 2 h') ∧
      Knot.TrefoilTorus.cliffordTrefoil.mirror.toSphere.IsotopicB (Knot.torusKnot 3 2 h) :=
  ⟨Knot.TrefoilTorus.cliffordTrefoil_toSphere_isotopic_torusKnot h',
    Knot.TrefoilTorus.cliffordTrefoil_mirror_toSphere_isotopic_torusKnot h⟩

end Published3.Links
