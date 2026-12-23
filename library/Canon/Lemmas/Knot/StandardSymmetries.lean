/-
Symmetries of the standard knots and links: invertibility, and the full symmetry of the
figure-eight knot.
-/
import Canon.Knot.Standard
import Canon.Knot.FigureEight
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.FigureEightMirror

/-!
# Symmetries of the standard knots

A knot is invertible when it is isotopic to its reverse.  The standard curves of the unknot, the
trivial links, the Hopf link, the trefoils and the figure-eight knot are carried to themselves,
with the parameter reversed, by the rotation of angle `π` about the first coordinate axis; since
rotations move links by isotopies, all these links are isotopic to their reverses.

* `Knot.Link.isotopic_reverse_of_rotX_pi`: the criterion.
* `Knot.unknot_isotopic_reverse`, `Knot.unlink_isotopic_reverse`, `Knot.hopfLink_isotopic_reverse`,
  `Knot.leftTrefoil_isotopic_reverse`, `Knot.rightTrefoil_isotopic_reverse`,
  `Knot.figureEight_isotopic_reverse`: the instances.
* `Knot.figureEight_isotopic_mirror_reverse`: the figure-eight knot is fully symmetric: it is
  isotopic to its reverse, to its mirror image and to the reverse of its mirror image.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The rotation of angle `π` about the first coordinate axis is `(x, y, z) ↦ (x, -y, -z)`. -/
theorem rotX_pi_apply (p : EuclideanSpace ℝ (Fin 3)) : rotX Real.pi p = !₂[p 0, -p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [rotX_apply]

namespace Link

variable {n : ℕ}

/-- **A criterion for invertibility.**  A link in `ℝ³` that is carried to itself, with the
parameter of every component reversed, by the rotation of angle `π` about the first coordinate
axis is isotopic to its reverse. -/
theorem isotopic_reverse_of_rotX_pi
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : ∀ i t, L i (-t) = !₂[L i t 0, -L i t 1, -L i t 2]) : L.IsotopicB L.reverse := by
  have e : L.reverse = L.mapEquiv (rotX Real.pi) := by
    ext1 i t
    rw [reverse_apply, h, mapEquiv_apply, rotX_pi_apply]
  rw [e]
  exact isotopic_mapEquiv_rotX L Real.pi

/-- The mirror images of isotopic links are isotopic. -/
theorem IsotopicB.mirror {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.mirror.IsotopicB L'.mirror :=
  h.map _ _ _ _

end Link

/-- The unknot is isotopic to its reverse. -/
theorem unknot_isotopic_reverse : unknot.IsotopicB unknot.reverse := by
  refine Link.isotopic_reverse_of_rotX_pi _ fun i t => ?_
  show unknotCurve (-t) = !₂[unknotCurve t 0, -unknotCurve t 1, -unknotCurve t 2]
  ext j
  fin_cases j <;> simp [unknotCurve]

/-- The trivial link is isotopic to its reverse. -/
theorem unlink_isotopic_reverse (n : ℕ) : (unlink n).IsotopicB (unlink n).reverse := by
  refine Link.isotopic_reverse_of_rotX_pi _ fun i t => ?_
  show unlinkCurve i (-t) = !₂[unlinkCurve i t 0, -unlinkCurve i t 1, -unlinkCurve i t 2]
  ext j
  fin_cases j <;> simp [unlinkCurve]

/-- The Hopf link is isotopic to its reverse, the Hopf link with both orientations reversed. -/
theorem hopfLink_isotopic_reverse : hopfLink.IsotopicB hopfLink.reverse := by
  refine Link.isotopic_reverse_of_rotX_pi _ fun i t => ?_
  show hopfCurve i (-t) = !₂[hopfCurve i t 0, -hopfCurve i t 1, -hopfCurve i t 2]
  ext j
  fin_cases i <;> fin_cases j <;> simp [hopfCurve]

/-- **The left trefoil is invertible**: it is isotopic to its reverse. -/
theorem leftTrefoil_isotopic_reverse : leftTrefoil.IsotopicB leftTrefoil.reverse := by
  refine Link.isotopic_reverse_of_rotX_pi _ fun i t => ?_
  show trefoilCurve (-t) = !₂[trefoilCurve t 0, -trefoilCurve t 1, -trefoilCurve t 2]
  ext j
  fin_cases j <;> simp [trefoilCurve]

/-- **The right trefoil is invertible**: it is isotopic to its reverse. -/
theorem rightTrefoil_isotopic_reverse : rightTrefoil.IsotopicB rightTrefoil.reverse :=
  leftTrefoil_isotopic_reverse.mirror

/-- **The figure-eight knot is invertible**: it is isotopic to its reverse. -/
theorem figureEight_isotopic_reverse : figureEight.IsotopicB figureEight.reverse := by
  refine Link.isotopic_reverse_of_rotX_pi _ fun i t => ?_
  show figureEightCurve (-t)
    = !₂[figureEightCurve t 0, -figureEightCurve t 1, -figureEightCurve t 2]
  ext j
  fin_cases j <;> simp [figureEightCurve]

/-- **The figure-eight knot is fully symmetric**: besides its reverse and its mirror image, the
reverse of its mirror image is isotopic to it as well. -/
theorem figureEight_isotopic_mirror_reverse : figureEight.IsotopicB figureEight.mirror.reverse :=
  figureEight_isotopic_mirror.trans figureEight_isotopic_reverse.mirror

end Knot
