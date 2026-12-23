import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Equivariant
import Canon.Published2.AffineEquivariant

/-!
# Maps that are equivariant for a cocycle

The proof of infinitesimal rigidity uses maps from hyperbolic space to the traceless matrices that
are equivariant for a cocycle.

## Main statements

* `Published2.Links.SpineCalculus.isEquivariant_iff`: they are the equivariant maps of the official
  notion that are twice continuously differentiable.
-/

open SpineCalculus.InfinitesimalRigidity Hyperbolic

namespace Published2.Links.SpineCalculus

/-- **Equivariant maps.** Let the group `Γ` of isometries of hyperbolic space act on the traceless
matrices through `L` and the adjoint representation. A map `f` on the half-space is equivariant for
the cocycle `c` in the sense of the proofs if and only if it is of class two and, as a function of
the points of hyperbolic space, equivariant in the official sense. -/
theorem isEquivariant_iff {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (c : Γ → Fin 3 → ℂ)
    (f : ℂ × ℝ → Fin 3 → ℂ) : IsEquivariant L c f ↔ ContDiffOn ℝ 2 f {y | 0 < y.2} ∧
      AffineEquivariant.IsEquivariant (k := ℂ)
        ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 3)).toMonoidHom.comp
          ((Units.coeHom _).comp (adjointPSL.comp L)))
        c fun p : UpperHalfSpace => f (UpperHalfSpace.coords p) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end Published2.Links.SpineCalculus
