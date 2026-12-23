import Canon.Geometry.Manifold.FlatConnection.SUnModuli

/-!
# Automorphisms of the surface group extension acting on representations

The representations of the universal central extension of a surface group with a prescribed value at
the central generator are given by their values at the generators.  An automorphism `φ` of the
extension that fixes the central generator acts on them.  In terms of homomorphisms this action is
the precomposition with `φ⁻¹`.

## Main result

* `FlatConnection.centralHolonomyVariety.smul_eq_iff_comp_inv`: the action is the precomposition
  with the inverse automorphism.
-/

namespace FlatConnection.centralHolonomyVariety

variable {g : ℕ} {G : Type*} [Group G] {d : Subgroup.center G}

/-- **The action of the automorphisms of the extension** on the representations with central value
`d`: the automorphism `φ` carries the homomorphism `ρ` to `ρ ∘ φ⁻¹`. -/
theorem smul_eq_iff_comp_inv (φ : SurfaceGroupExtension.centreAut g)
    (ρ σ : centralHolonomyVariety g G d) :
    φ • ρ = σ ↔ ∀ x : SurfaceGroupExtension g,
      PresentedGroup.toGroup σ.2.1 x = PresentedGroup.toGroup ρ.2.1 (φ.1⁻¹ x) := by
  constructor
  · rintro rfl x
    exact (PresentedGroup.toGroup.unique _ ((PresentedGroup.toGroup ρ.2.1).comp
      φ.1⁻¹.toMonoidHom) fun _ => rfl).symm
  · intro h
    refine Subtype.ext (funext fun o => ?_)
    rw [← PresentedGroup.toGroup.of σ.2.1, h]
    rfl

end FlatConnection.centralHolonomyVariety
