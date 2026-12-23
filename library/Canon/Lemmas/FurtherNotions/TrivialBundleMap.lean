import Canon.Lemmas.LanglandsStatement.BunUnipotent.TrivialPoint

/-!
# Maps between trivial torsors

A homomorphism `φ : G → G'` of group schemes gives the map `(y, g) ↦ (q y, φ g)` of trivial torsors
over a map `q` of their bases, and left multiplication by a point is a map of trivial torsors.

## Main results

* `AlgebraicGeometry.SchemeTorsor.trivial_act_lift`: the first map is equivariant along `φ`.
* `AlgebraicGeometry.SchemeTorsor.leftMulOver`: the second, over a map equal to the identity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G'] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
  {Y Y' : Over S}

/-- The map of trivial torsors given by a homomorphism is equivariant along it. -/
theorem trivial_act_lift (φ : G ⟶ G') [IsMonHom φ] (q : Y' ⟶ Y) :
    (trivial G Y').act ≫ (lift (fst Y' G ≫ q) (snd Y' G ≫ φ) : Y' ⊗ G ⟶ Y ⊗ G') =
      lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ q) (snd Y' G ≫ φ)) (snd (Y' ⊗ G) G ≫ φ) ≫
        (trivial G' Y).act := by
  change lift (fst (Y' ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
      lift (fst Y' G ≫ q) (snd Y' G ≫ φ) =
    lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ q) (snd Y' G ≫ φ)) (snd _ _ ≫ φ) ≫
      lift (fst (Y ⊗ G') G' ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp]

/-- Left multiplication by a point of the group on the trivial torsor, over a map equal to the
identity. -/
def leftMulOver (b : Y ⟶ G) {f : Y ⟶ Y} (hf : f = 𝟙 Y) : MapOver f (trivial G Y) (trivial G Y) where
  hom := (trivialLeftMul b).hom
  isPullback := hf ▸ (trivialLeftMul b).isPullback
  act_hom := (trivialLeftMul b).act_hom

end AlgebraicGeometry.SchemeTorsor

end
