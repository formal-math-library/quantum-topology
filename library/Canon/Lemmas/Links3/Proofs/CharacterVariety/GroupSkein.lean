import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Links3.Proofs.CharacterVariety.CharacterRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism
import Canon.Published3.CharacterVariety.SkeinCharRing

/-!
# The skein algebra of a group and its character ring

Some proofs use the skein algebra `Canon.GroupSkeinAlgebra` of a group, the universal character ring
`Canon.CharacterVariety.characterRing` and the homomorphism between them that sends the class of a
group element to its trace. Here we identify the two skein algebras and the two character rings, so
that the classes and the traces of the group elements correspond. The homomorphism of these proofs
then becomes the official one.

## Main results

* `Published3.Links.existsUnique_groupSkeinAlgebra_equiv`: there is exactly one isomorphism between
  the two skein algebras that matches the classes of the group elements.
* `Published3.Links.toCharRing_agreement`, `Published3.Links.equivCharRing_agreement`: the two
  homomorphisms to the character ring agree, and so do the two isomorphisms.
-/

open CharacterVariety

namespace Published3.Links

/-- **Skein algebras of groups.** For every group `G` and commutative ring `R` there is exactly one
isomorphism from the official skein algebra of `G` to `Canon.GroupSkeinAlgebra R G` that sends the
class of each element of `G` to its class. -/
theorem existsUnique_groupSkeinAlgebra_equiv (R : Type*) [CommRing R] (G : Type*) [Group G] :
    ∃! e : GroupSkeinAlgebra R G ≃ₐ[R] Canon.GroupSkeinAlgebra R G, ∀ g, e (.of R g) = .gen R g :=
  ⟨GroupSkeinAlgebra.equivPolyQuotient R G, GroupSkeinAlgebra.equivPolyQuotient_of R G,
    fun _ he => AlgEquiv.coe_toAlgHom_injective <| GroupSkeinAlgebra.algHom_ext fun g =>
      (he g).trans (GroupSkeinAlgebra.equivPolyQuotient_of R G g).symm⟩

variable (G : Type*) [Group G]

/-- **The homomorphism to the character ring.** Over the complex numbers, the official homomorphism
from the skein algebra of `G` to its character ring is
`Canon.CharacterVariety.GroupSkein.toCharacterRing G`, under the isomorphisms that match the classes
and the traces of the elements of `G`. -/
theorem toCharRing_agreement :
    ∃ (e : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] Canon.GroupSkeinAlgebra ℂ G)
      (f : CharRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.characterRing G),
      (∀ g, e (.of ℂ g) = .gen ℂ g) ∧
      (∀ g, f (CharRing.tr ℂ G g) = Canon.CharacterVariety.traceElement G g) ∧
      ∀ x, f (GroupSkein.toCharRing ℂ G x) =
        Canon.CharacterVariety.GroupSkein.toCharacterRing G (e x) := by
  obtain ⟨e, he, -⟩ := existsUnique_groupSkeinAlgebra_equiv ℂ G
  obtain ⟨f, hf, -⟩ := CharacterRing.existsUnique_charRing_equiv G
  refine ⟨e, f, he, hf, DFunLike.congr_fun (f := f.toAlgHom.comp (GroupSkein.toCharRing ℂ G))
    (g := (Canon.CharacterVariety.GroupSkein.toCharacterRing G).comp e.toAlgHom)
    (GroupSkeinAlgebra.algHom_ext fun g => ?_)⟩
  change f (GroupSkein.toCharRing ℂ G (.of ℂ g)) =
    Canon.CharacterVariety.GroupSkein.toCharacterRing G (e (.of ℂ g))
  rw [he, Canon.CharacterVariety.GroupSkein.toCharacterRing_gen, ← hf]
  exact congrArg f (GroupSkeinAlgebra.lift_of _ _ _ _ g)

/-- **The isomorphism with the character ring.** Over the complex numbers, the official isomorphism
from the skein algebra of `G` to its character ring is
`Canon.CharacterVariety.GroupSkein.equivCharacterRing G`, under the isomorphisms that match the
classes and the traces of the elements of `G`. -/
theorem equivCharRing_agreement :
    ∃ (e : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] Canon.GroupSkeinAlgebra ℂ G)
      (f : CharRing ℂ G ≃ₐ[ℂ] Canon.CharacterVariety.characterRing G),
      (∀ g, e (.of ℂ g) = .gen ℂ g) ∧
      (∀ g, f (CharRing.tr ℂ G g) = Canon.CharacterVariety.traceElement G g) ∧
      ∀ x, f (GroupSkein.equivCharRing ℂ G x) =
        Canon.CharacterVariety.GroupSkein.equivCharacterRing G (e x) :=
  toCharRing_agreement G

end Published3.Links
