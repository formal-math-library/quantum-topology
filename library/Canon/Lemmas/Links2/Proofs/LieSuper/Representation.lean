/-
The two notions of a representation of a Lie superalgebra agree.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.Basic
import Canon.LieSuper.ExteriorCurrent

/-!
# Representations of Lie superalgebras

A representation `Canon.FiniteType.LieSuperalgebra.Representation` of a Lie superalgebra on a super
vector space is a linear map that is a representation in the official sense of
`LieSuperalgebraB.IsModuleRepresentation`.

## Main results

* `Published2.Links.SuperLieRepresentation.equiv`: the two notions agree on every super vector
  space.
* `Published2.Links.SuperLieRepresentation.isModuleRepresentation_iff`: the linear maps that are
  official representations are the actions of the representations of the proofs.
-/

namespace Published2.Links.SuperLieRepresentation

open Canon.FiniteType (SuperGrading)

variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  (g : Canon.FiniteType.LieSuperalgebra K L)

/-- **Representations of Lie superalgebras agree**: for every Lie superalgebra `g` and every super
vector space `V`, the representations of `g` on `V` in the sense of the proofs are the linear maps
to the endomorphisms of `V` that are official representations of `g` on `V`. A representation
corresponds to its action. -/
def equiv (G : SuperGrading K V) :
    g.Representation G ≃
      {ρ : L →ₗ[K] Module.End K V // (SuperLie.toOfficial g).IsModuleRepresentation G.part ρ} where
  toFun ρ := ⟨ρ.toLinearMap, G.isCompl, fun _ a x hx v hv => ρ.map_mem x hx a v hv,
    fun _ _ x y hx hy => ρ.map_bracket x hx y hy⟩
  invFun ρ :=
    { toLinearMap := ρ.1
      map_mem := fun i x hx a v hv => ρ.2.2.1 i a x hx v hv
      map_bracket := fun i j x hx y hy => ρ.2.2.2 i j x y hx hy }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A linear map is an official representation on a vector space with two marked subspaces exactly
if these are the even and the odd part of a super vector space on which it is the action of a
representation in the sense of the proofs. -/
theorem isModuleRepresentation_iff {P : ZMod 2 → Submodule K V} {ρ : L →ₗ[K] Module.End K V} :
    (SuperLie.toOfficial g).IsModuleRepresentation P ρ ↔
      ∃ (G : SuperGrading K V) (r : g.Representation G), G.part = P ∧ r.toLinearMap = ρ := by
  constructor
  · intro h
    exact ⟨⟨P, h.1⟩, (equiv g ⟨P, h.1⟩).symm ⟨ρ, h⟩, rfl, rfl⟩
  · rintro ⟨G, r, rfl, rfl⟩
    exact (equiv g G r).2

end Published2.Links.SuperLieRepresentation
