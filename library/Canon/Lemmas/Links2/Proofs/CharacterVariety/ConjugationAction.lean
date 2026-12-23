import Canon.Lemmas.Links2.Proofs.CharacterVariety.UniversalRepresentation
import Canon.Published2.SL2RepRing

/-!
# The action of `SL₂(ℂ)` on the representation ring

The proofs write out the relations of the representation ring of a group `G` in `SL₂(ℂ)`, the map
from that ring to an algebra `R` that a representation of `G` in `SL₂(R)` induces, and the action of
`SL₂(ℂ)` by conjugation.  The relations are the official `Published2.SL2RepRing.relations`.  The
unique isomorphism with the official ring that carries the universal matrices to the official ones
makes the map the official `Published2.SL2RepRing.classifyingMap`, and it makes the action of a
matrix `A` the official `Published2.SL2RepRing.conjAction` of `A⁻¹`, since the proofs let `SL₂(ℂ)`
act on the right and the official action is on the left.

## Main results

* `Published2.Links.CharacterVariety.representationRelations_eq_relations`: the relations.
* `Published2.Links.CharacterVariety.classifyingMap_apply_equiv`: the map of a representation.
* `Published2.Links.CharacterVariety.conjAction_inv_apply_equiv`: the action.
-/

open Port.CharacterVariety
open CharacterVariety (RepRing)
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.CharacterVariety

variable {G : Type*} [Group G]

variable (G) in
/-- **The relations.**  The relations between the entries of the matrices of indeterminates in the
proofs are the official ones. -/
theorem representationRelations_eq_relations :
    representationRelations G = SL2RepRing.relations ℂ G :=
  rfl

/-- **The map of a representation.**  Under the isomorphism of the representation rings that carries
universal matrices to universal matrices, the map that a representation induces in the proofs is its
official classifying map. -/
theorem classifyingMap_apply_equiv (e : representationRing G ≃ₐ[ℂ] RepRing ℂ G)
    (he : ∀ g, (universalMatrix G g).map e = RepRing.univMatrix ℂ G g)
    {R : Type*} [CommRing R] [Algebra ℂ R] (ρ : G →* SL(2, R)) (x : representationRing G) :
    SL2RepRing.classifyingMap ℂ ρ (e x) = evalRepresentation ρ x := by
  suffices h : (RepRing.liftHom ρ).comp e.toAlgHom = evalRepresentation ρ from
    DFunLike.congr_fun h x
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun y => ?_)
  refine (congrArg (RepRing.liftHom ρ) (congrFun (congrFun (he y.1) y.2.1) y.2.2)).trans ?_
  exact (congrFun (congrFun (RepRing.map_liftHom_univMatrix ρ y.1) y.2.1) y.2.2).trans
    (evalRepresentation_universalMatrix ρ y.1 y.2.1 y.2.2).symm

/-- **The action.**  Under the isomorphism of the representation rings that carries universal
matrices to universal matrices, a matrix `A` acts in the proofs as `A⁻¹` acts officially: both send
the universal matrix `X(g)` to `A X(g) A⁻¹`. -/
theorem conjAction_inv_apply_equiv (e : representationRing G ≃ₐ[ℂ] RepRing ℂ G)
    (he : ∀ g, (universalMatrix G g).map e = RepRing.univMatrix ℂ G g)
    (A : SL(2, ℂ)) (x : representationRing G) :
    SL2RepRing.conjAction ℂ G (SpecialLinearGroup.toGL A⁻¹) (e x) =
      e (conjugationAction G A x) := by
  have hc (M : Matrix (Fin 2) (Fin 2) ℂ) : (M.map (algebraMap ℂ (representationRing G))).map e =
      M.map (algebraMap ℂ (RepRing ℂ G)) := by
    ext i j
    exact e.commutes _
  have h1 (g : G) : (universalMatrix G g).map (conjugationAction G A) =
      A.1.map (algebraMap ℂ (representationRing G)) * universalMatrix G g *
        A⁻¹.1.map (algebraMap ℂ (representationRing G)) := by
    rw [conjugationAction]
    refine (congrArg Subtype.val (map_evalRepresentation _ g)).trans ?_
    rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
      ← map_inv]
    rfl
  have h2 (g : G) : (universalMatrix G g).map (e.toAlgHom.comp (conjugationAction G A)) =
      A.1.map (algebraMap ℂ (RepRing ℂ G)) * RepRing.univMatrix ℂ G g *
        A⁻¹.1.map (algebraMap ℂ (RepRing ℂ G)) := by
    rw [← hc, ← hc, ← he, ← Matrix.map_mul, ← Matrix.map_mul, ← h1]
    rfl
  suffices h : (SL2RepRing.conjAction ℂ G (SpecialLinearGroup.toGL A⁻¹)).comp e.toAlgHom =
      e.toAlgHom.comp (conjugationAction G A) from DFunLike.congr_fun h x
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun y => ?_)
  refine (congrArg (SL2RepRing.conjAction ℂ G (SpecialLinearGroup.toGL A⁻¹))
    (congrFun (congrFun (he y.1) y.2.1) y.2.2)).trans ?_
  refine (congrFun (congrFun (RepRing.map_conjHom_univMatrix ℂ G
    (SpecialLinearGroup.toGL A⁻¹) y.1) y.2.1) y.2.2).trans ?_
  refine Eq.trans ?_ (congrFun (congrFun (h2 y.1) y.2.1) y.2.2).symm
  rw [← map_inv, inv_inv]
  rfl

end Published2.Links.CharacterVariety
