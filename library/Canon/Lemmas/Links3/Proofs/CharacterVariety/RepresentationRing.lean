import Canon.Bridge.Proofs.CharacterVariety.CharRing

/-!
# Homomorphisms out of the universal representation algebra

`Canon.CharacterVariety.representationRing G` is a second version of the universal representation
algebra `CharacterVariety.RepRing ℂ G`.  Under the isomorphism of the two that matches the universal
matrices, the homomorphisms attached to a representation agree, and so do the endomorphisms that
conjugation by a matrix induces.

## Main results

* `evalRepresentation_repRingEquiv`: the homomorphism of algebras of a representation.
* `conjugationAction_repRingEquiv`: conjugation.
-/

open Matrix
open scoped MatrixGroups

namespace Published3.Links.RepresentationRing

open CharacterVariety

variable {G : Type*} [Group G]

/-- **The homomorphism of a representation** in `SL₂(R)`, for any commutative `ℂ`-algebra `R`: the
isomorphism of representation algebras takes one version to the other. -/
theorem evalRepresentation_repRingEquiv {R : Type*} [CommRing R] [Algebra ℂ R] (ρ : G →* SL(2, R))
    (x : RepRing ℂ G) :
    Canon.CharacterVariety.evalRepresentation ρ (repRingEquiv G x) = RepRing.liftHom ρ x := by
  have h : (Canon.CharacterVariety.evalRepresentation ρ).comp (repRingEquiv G).toAlgHom =
      RepRing.liftHom ρ := by
    refine RepRing.algHom_ext_univMatrix ℂ G fun g => ?_
    rw [RepRing.map_liftHom_univMatrix]
    ext i j
    change Canon.CharacterVariety.evalRepresentation ρ
      ((RepRing.univMatrix ℂ G g).map (repRingEquiv G) i j) = _
    rw [map_repRingEquiv_univMatrix, Canon.CharacterVariety.evalRepresentation_universalMatrix]
  exact DFunLike.congr_fun h x

/-- **Conjugation.**  The endomorphism of the proofs for a matrix `A` of `SL₂(ℂ)`, which turns the
universal matrices `X` into `A X A⁻¹`, is the official one for `A⁻¹`, where `P` turns `X` into
`P⁻¹ X P`. -/
theorem conjugationAction_repRingEquiv (A : SL(2, ℂ)) (x : RepRing ℂ G) :
    Canon.CharacterVariety.conjugationAction G A (repRingEquiv G x) =
      repRingEquiv G (RepRing.conjHom ℂ G (SpecialLinearGroup.toGL A⁻¹) x) :=
  (repRingEquiv_conjHom G A x).symm

end Published3.Links.RepresentationRing
