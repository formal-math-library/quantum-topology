/-
The trefoil knot is not isotopic to its mirror image.
-/
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# The trefoil is chiral

The left trefoil `Knot.leftTrefoil` and its mirror image, the right trefoil `Knot.rightTrefoil`,
are different knots: no isotopy of `ℝ³`, and no isotopy of the 3-sphere, joins them.  The right
trefoil has a diagram all of whose crossings are positive, while no diagram of the left trefoil
is positive, its Jones polynomial having negative powers of `t`.

## Main statements

* `Knot.not_isotopic_toSphere_leftTrefoil_rightTrefoil`: the two trefoils of the 3-sphere are
  not isotopic.
* `Knot.not_isotopic_leftTrefoil_rightTrefoil`: the two trefoils of `ℝ³` are not isotopic.
* `Knot.not_isotopic_leftTrefoil_reverse_rightTrefoil`: the left trefoil is not isotopic to the
  reverse of the right trefoil either.
-/

open scoped Manifold

namespace Knot

/-- **The trefoil is chiral**, in the 3-sphere: the left trefoil and the right trefoil are not
isotopic there. -/
theorem not_isotopic_toSphere_leftTrefoil_rightTrefoil :
    ¬ leftTrefoil.toSphere.IsotopicB rightTrefoil.toSphere := by
  intro h
  obtain ⟨P, o, hd, hp⟩ := Diagram.PD.exists_isDiagramOfSphere_rightTrefoil_isPositive
  exact (hd.of_isotopic h.symm).not_isPositive_leftTrefoil hp

/-- **The trefoil is chiral**: the left trefoil and its mirror image, the right trefoil, are not
isotopic knots of `ℝ³`. -/
theorem not_isotopic_leftTrefoil_rightTrefoil : ¬ leftTrefoil.IsotopicB rightTrefoil :=
  fun h => not_isotopic_toSphere_leftTrefoil_rightTrefoil h.toSphere

/-- The left trefoil is not isotopic to the reverse of the right trefoil: the trefoil is neither
isotopic to its mirror image nor to the reverse of its mirror image. -/
theorem not_isotopic_leftTrefoil_reverse_rightTrefoil :
    ¬ leftTrefoil.IsotopicB rightTrefoil.reverse :=
  fun h => not_isotopic_leftTrefoil_rightTrefoil (h.trans rightTrefoil_isotopic_reverse.symm)

end Knot
