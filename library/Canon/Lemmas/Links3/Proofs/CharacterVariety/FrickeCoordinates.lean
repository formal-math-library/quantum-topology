import Canon.Published3.CharacterVariety.FrickeEquiv

/-!
# Trace coordinates for the free group of rank two, in two orders

For the free group on `a` and `b`, the isomorphisms of the polynomial ring with the skein algebra
agree after exchanging the last two variables: one lists `a`, `b`, `a b`, the other `a`, `a b`,
`b`.  The isomorphisms with the character ring are the same.

## Main statements

* `Published3.Links.FrickeCoordinates.frickeHom_eq`, `frickeEquiv_eq`: the skein algebra.
* `Published3.Links.FrickeCoordinates.charRing_frickeEquiv_eq`: the character ring.
-/

open CharacterVariety MvPolynomial Published3

namespace Published3.Links.FrickeCoordinates

/-- The homomorphism to the skein algebra, over every commutative ring. -/
theorem frickeHom_eq (R : Type*) [CommRing R] :
    GroupSkeinAlgebra.frickeHom R =
      ((renameEquiv R (Equiv.swap 1 2)).trans (GroupSkein.frickeEquiv R) : _ →ₐ[R] _) := by
  refine algHom_ext fun i => ?_
  fin_cases i <;>
    simp [GroupSkeinAlgebra.frickeHom, GroupSkein.frickeEquiv, Equiv.swap_apply_of_ne_of_ne]

/-- The isomorphism of the skein algebra with the polynomial ring, over every domain. -/
theorem frickeEquiv_eq (R : Type*) [CommRing R] [IsDomain R] :
    GroupSkeinAlgebra.frickeEquiv R =
      ((renameEquiv R (Equiv.swap 1 2)).trans (GroupSkein.frickeEquiv R)).symm := by
  refine AlgEquiv.symm_bijective.injective (AlgEquiv.ext fun p => ?_)
  exact congrArg (· p) (frickeHom_eq R)

/-- The isomorphism of the universal character ring with the polynomial ring. -/
theorem charRing_frickeEquiv_eq (k : Type*) [Field k] [CharZero k] :
    CharRing.frickeEquiv k = (GroupSkein.frickeVogtEquiv k).symm := by
  have h : ((GroupSkein.frickeVogtEquiv k).trans (CharRing.frickeEquiv k) : _ →ₐ[k] _) =
      AlgHom.id k (MvPolynomial (Fin 3) k) := algHom_ext fun i => by
    fin_cases i <;>
      simp [GroupSkein.frickeVogtEquiv, CharRing.frickeEquiv_tr_of_zero,
        CharRing.frickeEquiv_tr_of_one, CharRing.frickeEquiv_tr_mul]
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨p, rfl⟩ := (GroupSkein.frickeVogtEquiv k).surjective x
  rw [AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h p

end Published3.Links.FrickeCoordinates
