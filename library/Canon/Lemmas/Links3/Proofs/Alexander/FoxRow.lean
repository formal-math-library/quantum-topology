import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.TwistedAlexander.Detection.Derivations

/-!
# Rows of Fox derivatives by a semidirect product

`TwistedAlexanderB.Detection.foxRow x w` is the row that a word `w` in elements `x j` of a group `G`
gets from its image in the semidirect product of `ℤ[G]ⁿ` and `G`.  Its entries are the Fox
derivatives `FreeGroup.foxDerivativeB j` of the word, read in `ℤ[G]` by sending the generators of
the free group to the `x j`.  For the generators of the free group itself they are the Fox
derivatives.

## Main results

* `Published3.Links.FoxRow.foxRow_apply`: words in elements of any group.
* `Published3.Links.FoxRow.foxRow_of`: words in the generators of the free group.
-/

namespace Published3.Links.FoxRow

open MonoidAlgebra TwistedAlexanderB.Detection

variable {n : Type*} [DecidableEq n]

/-- The `j`-th entry of the row of a word `w` in elements `x j` of a group is the image of the Fox
derivative of `w` with respect to the `j`-th generator under the ring homomorphism that sends the
generators of the free group to the elements `x j`. -/
theorem foxRow_apply {G : Type*} [Group G] (x : n → G) (w : FreeGroup n) (j : n) :
    foxRow x w j = mapDomainRingHom ℤ (FreeGroup.lift x)
      (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) w)) := by
  let Φ : FreeGroup n →*
      Multiplicative (n → MonoidAlgebra ℤ G) ⋊[moduleAut (n → MonoidAlgebra ℤ G)] G :=
    MonoidHom.mk' (fun w => ⟨.ofAdd fun j => mapDomainRingHom ℤ (FreeGroup.lift x)
      (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) w)), FreeGroup.lift x w⟩) fun u v => by
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective (funext fun j => ?_))
        (map_mul _ _ _)
      change mapDomainRingHom ℤ (FreeGroup.lift x)
        (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) (u * v))) =
          mapDomainRingHom ℤ (FreeGroup.lift x)
            (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) u)) +
          single (FreeGroup.lift x u) 1 * mapDomainRingHom ℤ (FreeGroup.lift x)
            (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) v))
      rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul]
      simp
  have h : foxPair x = Φ := FreeGroup.ext_hom _ _ fun a => by
    rw [foxPair, FreeGroup.lift_apply_of]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective (funext fun j => ?_))
      FreeGroup.lift_apply_of.symm
    change (Pi.single a 1 : n → MonoidAlgebra ℤ G) j = mapDomainRingHom ℤ (FreeGroup.lift x)
      (FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) (FreeGroup.of a)))
    rw [FreeGroup.foxDerivative_of_of, Pi.single_apply]
    split_ifs <;> simp_all
  exact congrArg (fun p => p.left.toAdd j) (DFunLike.congr_fun h w)

/-- The entries of the row of a word in the generators of the free group are its Fox derivatives. -/
theorem foxRow_of (w : FreeGroup n) (j : n) :
    foxRow FreeGroup.of w j = FreeGroup.foxDerivativeB j (of ℤ (FreeGroup n) w) := by
  have h : FreeGroup.lift (FreeGroup.of (α := n)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun a => FreeGroup.lift_apply_of
  rw [foxRow_apply, h, mapDomainRingHom_id, RingHom.id_apply]

end Published3.Links.FoxRow
