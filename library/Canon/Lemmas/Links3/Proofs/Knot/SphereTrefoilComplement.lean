import Canon.Knot.Complement
import Canon.Lemmas.Links3.Proofs.Knot.TorusTrefoil

/-!
# The complement of the trefoil on the Clifford torus

The proofs that the trefoil `s ↦ (s², s³) / √2` of the 3-sphere is knotted use the space
`Knot.SphereTrefoil.Compl` of the points off the curve.  It is the official complement of the torus
knot `T(3, 2)`.
-/

namespace Published3.Links

/-- **The complement of the trefoil.** The points of the 3-sphere off the curve
`s ↦ (s², s³) / √2` form the official complement of the torus knot `T(3, 2)`: the homeomorphism
between the two moves no point. -/
theorem sphereTrefoilCompl_agreement (h : Int.gcd 3 2 = 1) :
    ∃ e : Knot.SphereTrefoil.Compl ≃ₜ (Knot.torusKnot 3 2 h).complement,
      ∀ x, (e x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x :=
  ⟨Homeomorph.setCongr (congrArg compl (range_sphereTrefoil_eq_carrier_torusKnot h)), fun _ => rfl⟩

end Published3.Links
