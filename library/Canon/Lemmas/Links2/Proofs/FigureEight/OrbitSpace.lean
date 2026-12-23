import Canon.Lemmas.Links2.Proofs.Hyperbolic.RileyGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Gluing
import Canon.Published2.RileyGroup.OrbitSpace

/-!
# The orbit space of the figure-eight group

The proofs glue two ideal tetrahedra to the orbit space of the figure-eight group in their model of
hyperbolic 3-space.  It is the official orbit space of Riley's group, for the cube root of unity `ω`
of the Eisenstein integers.

## Main statement

* `Published2.Links.RileyGroup.exists_orbitSpace_homeomorph`
-/

open Canon.EisensteinInt (omegaComplex)

namespace Published2.Links.RileyGroup

/-- **The orbit spaces agree.**  There is a homeomorphism from the official orbit space of Riley's
group, for the cube root of unity `ω`, to the orbit space
`Canon.UpperHalfSpace3.FigureEight.OrbitSpace`.  It sends the orbit of each point to the orbit of
the point with the same coordinates. -/
theorem exists_orbitSpace_homeomorph :
    ∃ e : RileyGroup.OrbitSpace omegaComplex ≃ₜ Canon.UpperHalfSpace3.FigureEight.OrbitSpace,
      ∀ p, e (Quotient.mk _ p) = Quotient.mk _ (Hyperbolic.UpperHalfSpace.toOther p) := by
  have h : ∀ Γ, Γ = Hyperbolic.otherGroup (RileyGroup.kleinianGroup omegaComplex) →
      ∃ e : RileyGroup.OrbitSpace omegaComplex ≃ₜ
          MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3,
        ∀ p, e (Quotient.mk _ p) = Quotient.mk _ (Hyperbolic.UpperHalfSpace.toOther p) := by
    rintro _ rfl
    exact ⟨Hyperbolic.otherQuotientHomeomorph _, fun _ => rfl⟩
  exact h _ figureEightGroup_eq

end Published2.Links.RileyGroup
