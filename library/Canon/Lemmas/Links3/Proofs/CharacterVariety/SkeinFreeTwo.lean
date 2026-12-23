import Canon.Lemmas.CharacterVariety.SkeinFreeTwo
import Canon.Published3.CharacterVariety.SkeinCharRing

/-!
# The skein algebra of the free group of rank two

The isomorphism of Przytycki and Sikora between the skein algebra of a group and its universal
character ring, `Published3.GroupSkein.equivCharRing`, exists for every group.  The proofs construct
it for the free group of rank two by Fricke's polynomials, without the general theorem.

## Main result

* `Published3.Links.equivCharRingFreeGroupTwo_eq`: this is the case of the free group of rank two.
-/

namespace Published3.Links

/-- **The isomorphism for the free group of rank two** is the official one at this group. -/
theorem equivCharRingFreeGroupTwo_eq (k : Type*) [Field k] [CharZero k] :
    CharacterVariety.GroupSkeinAlgebra.equivCharRingFreeGroupTwo k =
      GroupSkein.equivCharRing k (FreeGroup (Fin 2)) :=
  AlgEquiv.ext fun _ => rfl

end Published3.Links
