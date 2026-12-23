import Canon.Bridge.Proofs.Hyperbolic.Space

/-!
# Möbius transformations in the two models of hyperbolic 3-space

The upper half-spaces `Canon.UpperHalfSpace3` of the proofs and `Hyperbolic.UpperHalfSpace` have
the same coordinates and distance, and matrices of `SL(2, ℂ)` act on them by the same isometries.
-/

open scoped MatrixGroups

namespace Published3.Links.Moebius

/-- **Möbius transformations as isometries.**  The bijection between the two models of hyperbolic
3-space that keeps the coordinates `(z, t)` is an isometry, and it carries the isometry
`Hyperbolic.moebius g` of a matrix `g` to the isometry `Canon.UpperHalfSpace3.toIsometryEquiv g`. -/
theorem exists_isometryEquiv_toIsometryEquiv_eq :
    ∃ e : Hyperbolic.UpperHalfSpace ≃ᵢ Canon.UpperHalfSpace3,
      (∀ p, (e p).base = p.z ∧ (e p).height = p.t) ∧
        ∀ (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace),
          Canon.UpperHalfSpace3.toIsometryEquiv g (e p) = e (Hyperbolic.moebius g p) :=
  ⟨Hyperbolic.UpperHalfSpace.toOther, fun _ => ⟨rfl, rfl⟩,
    fun g p => (Hyperbolic.UpperHalfSpace.toOther_smul g p).symm⟩

end Published3.Links.Moebius
