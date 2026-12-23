import Canon.Knot.Complement
import Canon.Knot.Standard
import Canon.Lemmas.Knot.TrefoilLoops

/-!
# The trefoil curve and its complement

The proofs that the trefoil is knotted use a curve `TrefoilComplement.curve` in `ℝ³` and the space
`TrefoilComplement.Compl` of the points that are not on it.  The curve is the official left trefoil
knot `Knot.leftTrefoil`, and the space is the complement of that knot.
-/

namespace Published3.Links.Trefoil

/-- **The trefoil curve.** The curve is the one component of the official left trefoil knot. -/
theorem curve_agreement : TrefoilComplement.curve = Knot.leftTrefoil 0 := rfl

/-- The points of the curve are the points of the official left trefoil knot. -/
theorem range_curve_eq_carrier :
    Set.range TrefoilComplement.curve = Knot.leftTrefoil.carrier :=
  (Set.iUnion_const (ι := Fin 1) (Set.range TrefoilComplement.curve)).symm

/-- **The complement of the trefoil.** The space of the points of `ℝ³` off the curve is the official
complement of the left trefoil knot: the homeomorphism between the two moves no point. -/
theorem compl_agreement :
    ∃ e : TrefoilComplement.Compl ≃ₜ Knot.leftTrefoil.complement,
      ∀ x, (e x : EuclideanSpace ℝ (Fin 3)) = x :=
  ⟨Homeomorph.setCongr (congrArg compl range_curve_eq_carrier), fun _ => rfl⟩

end Published3.Links.Trefoil
