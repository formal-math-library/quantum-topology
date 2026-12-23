/-
Maps to the integers are products with vectors of the symplectic lattice.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard

/-!
# Maps to the integers as products

The standard symplectic form is unimodular: a function on the lattice is the product with a vector.
So is a map of the free group on the generators `a i`, `b i` to the integers, on the exponents.

## Main results

* `FurtherProofs.PropertyP.exists_form_eq`
* `FurtherProofs.PropertyP.exists_form_expo_eq`
-/

open Surface.Johnson (Homology form expo)
open StableMappingClass.Unimodular (form_single_inl form_single_inr)

noncomputable section

namespace FurtherProofs.PropertyP

variable {g : ℕ}

/-- A vector with given products with the basis. -/
theorem exists_form_single_eq (t : Fin g ⊕ Fin g → ℤ) :
    ∃ v : Homology g, ∀ p, form v (Finsupp.single p 1) = t p :=
  ⟨Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => -t (.inr i)) fun i => t (.inl i)), fun p => by
    rcases p with i | i
    · simp [form_single_inl]
    · simp [form_single_inr]⟩

/-- A function on the symplectic lattice is the product with a vector. -/
theorem exists_form_eq (a : Homology g →+ ℤ) : ∃ v, ∀ u, a u = form v u := by
  obtain ⟨v, hv⟩ := exists_form_single_eq fun p => a (Finsupp.single p 1)
  exact ⟨v, DFunLike.congr_fun (g := (form v).toAddMonoidHom)
    (Finsupp.addHom_ext' fun p => AddMonoidHom.ext_int (hv p).symm)⟩

/-- A map of the free group to the integers is the product with a vector. -/
theorem exists_form_expo_eq (y : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ) :
    ∃ v : Homology g, ∀ w, (y w).toAdd = form v (expo w) := by
  obtain ⟨v, hv⟩ := exists_form_single_eq fun p => (y (.of p)).toAdd
  refine ⟨v, fun w => ?_⟩
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of p => rw [Surface.Johnson.expo_of, hv]
  | inv_of p ih => rw [map_inv, toAdd_inv, ih, Surface.Johnson.expo_inv, map_neg]
  | mul a b ha hb => rw [map_mul, toAdd_mul, ha, hb, Surface.Johnson.expo_mul, map_add]

end FurtherProofs.PropertyP
