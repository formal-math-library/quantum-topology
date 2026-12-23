import Canon.Lemmas.Links2.KauffmanStateSum

/-!
# The state sum of a diagram

The proofs compute Kauffman's state sum of a decorated diagram by a transfer along its rows,
`BorderedKnot.StateSum.value`, for a unit `u` of a commutative ring.  This is the value at `u` of the
official state sum, a Laurent polynomial with integer coefficients in the square root of `t`.

## Main results

* `Published2.Links.KauffmanStateSum.value_eq`
-/

namespace Published2.Links.KauffmanStateSum

open BorderedKnot LaurentPolynomial MarkedSlicedDiagram StateSum

/-- **The transfer** along the rows of a diagram is the value of the state sum at a unit. -/
theorem value_eq {R : Type*} [CommRing R] (u : Rˣ)
    (D : MarkedSlicedDiagram) : (value u D.word D.dir ∅ D.upperChoice : R) =
      eval₂ (Int.castRingHom R) u (kauffmanStateSum D) := by
  have h : kauffmanStateSum D = value Knot.CrowellMurasugi.tUnit D.word D.dir ∅ D.upperChoice :=
    halvingHom_injective ((halvingHom_kauffmanStateSum D).trans
      (D.sum_signedMonomial_eq_value.trans D.value_halfUnit))
  have hu : eval₂ (Int.castRingHom R) u (Knot.CrowellMurasugi.tUnit : (LaurentPolynomial ℤ)ˣ) =
      ((u⁻¹⁻¹ : Rˣ) : R) := by
    rw [inv_inv]
    exact (eval₂_T _ _ 1).trans (by rw [zpow_one])
  rw [h, map_value _ _ hu]
  refine ((map_value (RingHom.id R) u⁻¹ (u' := u) (c := fun i => !D.upperChoice i) rfl).trans
    ?_).symm
  simp

end Published2.Links.KauffmanStateSum
