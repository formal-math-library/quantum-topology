/-
The tower on the complexes `A⁺ₛ` in the proofs on surgery as the official complex.
-/
import Canon.Lemmas.KnotFloer.PlusCone.TowerLift
import Canon.Lemmas.Links3.Proofs.KnotFloer.SurgeryCones

/-!
# The tower of `A⁺ₛ`

The proofs on the numbers `Vₛ` carry the complex `A⁺ₛ = C{max(i, j - s) ≥ 0}` as a tower, that is
with a lift of the variable.  It is the official complex with the shift of every basis element
against the variable.

## Main results

* `Published3.Links.SurgeryCones.aTower_eq`
-/

open KnotFloer KnotFloer.PlusCone Finsupp

namespace Published3.Links.SurgeryCones

/-- **The tower on `A⁺ₛ` is the complex of the region `max(i, j - s) ≥ 0`**, and its lift of the
variable raises the place of every basis element by one. -/
theorem aTower_eq {G : Type*} (C : KnotComplex G) (s : ℤ) :
    (aTower C s).d = (region C (aRegion s) (isUpperSet_aRegion s).ordConnected).differential ∧
      (aTower C s).U = (region C (aRegion s) (isUpperSet_aRegion s).ordConnected).U ∧
      (aTower C s).gr = (region C (aRegion s) (isUpperSet_aRegion s).ordConnected).grading ∧
      ∀ p : (aComplex C s).basis, ∃ q : (aComplex C s).basis,
        q.1 = (p.1.1, p.1.2 + 1) ∧ (aTower C s).S (single p 1) = single q 1 :=
  regionTower_eq C _ _

end Published3.Links.SurgeryCones
