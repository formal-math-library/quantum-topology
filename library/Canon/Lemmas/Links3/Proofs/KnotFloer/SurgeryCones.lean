/-
The towers in the proofs of the surgery formula as the official complexes.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# The complexes of the surgery formula

The proofs of the surgery formula in knot Floer homology carry the complexes `C{S}` as towers, that
is with a lift of the variable.  The towers are the official complexes with the shift of every basis
element against the variable.

## Main results

* `Published3.Links.SurgeryCones.regionTower_eq`, with `columnTower_eq` and `rowTower_eq`
-/

open KnotFloer KnotFloer.SurgeryFormula Finsupp

namespace Published3.Links.SurgeryCones

variable {G : Type*} (C : KnotComplex G)

/-- **The tower of a region is the complex of the region**, and its lift of the variable raises the
place of every basis element by one. -/
theorem regionTower_eq {R : Set (ℤ × ℤ)} (hR : IsUpperSet R)
    (hbot : ∀ x : G, ∃ a : ℤ, ∀ b ≤ a, (x, b) ∉ regionBasis C.alexander R) :
    (regionTower C hR hbot).d = (region C R hR.ordConnected).differential ∧
      (regionTower C hR hbot).U = (region C R hR.ordConnected).U ∧
      (regionTower C hR hbot).gr = (region C R hR.ordConnected).grading ∧
      ∀ p : (region C R hR.ordConnected).basis, ∃ q : (region C R hR.ordConnected).basis,
        q.1 = (p.1.1, p.1.2 + 1) ∧ (regionTower C hR hbot).S (single p 1) = single q 1 := by
  refine ⟨rfl, rfl, rfl, fun p => ?_⟩
  have hp : (p.1.1, p.1.2 - -1) ∈ regionBasis C.alexander R := hR (by
    simp only [Prod.mk_le_mk]
    omega) p.2
  exact ⟨⟨_, hp⟩, by simp, projection_shift_single (-1) _ _ p hp⟩

/-- The tower of the column is the complex `B⁺ = C{i ≥ 0}`. -/
theorem columnTower_eq :
    (columnTower C).d = (region C bRegion isUpperSet_bRegion.ordConnected).differential ∧
      (columnTower C).U = (region C bRegion isUpperSet_bRegion.ordConnected).U ∧
      (columnTower C).gr = (region C bRegion isUpperSet_bRegion.ordConnected).grading ∧
      ∀ p : (region C bRegion isUpperSet_bRegion.ordConnected).basis,
        ∃ q : (region C bRegion isUpperSet_bRegion.ordConnected).basis,
          q.1 = (p.1.1, p.1.2 + 1) ∧ (columnTower C).S (single p 1) = single q 1 :=
  regionTower_eq C _ _

/-- The tower of the row is the complex `C{j ≥ 0}`. -/
theorem rowTower_eq :
    (rowTower C).d = (region C bRegion' isUpperSet_bRegion'.ordConnected).differential ∧
      (rowTower C).U = (region C bRegion' isUpperSet_bRegion'.ordConnected).U ∧
      (rowTower C).gr = (region C bRegion' isUpperSet_bRegion'.ordConnected).grading ∧
      ∀ p : (region C bRegion' isUpperSet_bRegion'.ordConnected).basis,
        ∃ q : (region C bRegion' isUpperSet_bRegion'.ordConnected).basis,
          q.1 = (p.1.1, p.1.2 + 1) ∧ (rowTower C).S (single p 1) = single q 1 :=
  regionTower_eq C _ _

end Published3.Links.SurgeryCones
