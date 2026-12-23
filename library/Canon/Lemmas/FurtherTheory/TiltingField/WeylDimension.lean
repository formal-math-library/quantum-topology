/-
Dimensions of Weyl modules over different fields.
-/
import Canon.Lemmas.FurtherTheory.TiltingField.AdaptedBasis
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Dimensions of Weyl modules over different fields

The dimension of a Weyl module of dominant highest weight is the same over all fields and at all units
(`FurtherTheory.TiltingField.finrank_weylModule_eq`): the lattice over the Laurent polynomials has a basis.
-/

namespace FurtherTheory.TiltingField

open QuantumGroup Tilting TensorProduct Module

universe u

variable {I : Type u} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)

include hC in
/-- The dimension of a Weyl module of dominant highest weight is the same over all fields and at all
units. -/
theorem finrank_weylModule_eq {k k' : Type*} [Field k] [Field k'] (ζ : kˣ) (ζ' : k'ˣ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    finrank k (WeylModule C k ζ x) = finrank k' (WeylModule C k' ζ' x) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  obtain ⟨ι, _, b, -⟩ := exists_adaptedBasis C hC n 0
  rw [finrank_eq_card_basis (WeylModule.latticeBasis C k ζ _ b),
    finrank_eq_card_basis (WeylModule.latticeBasis C k' ζ' _ b)]

end FurtherTheory.TiltingField
