/-
Cells in `2Vect_k` from a modular category.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.BraidedCells
import Canon.Lemmas.TensorCat.ModularCat

/-!
# The cells of a modular category

The category of a modular category is Cauchy complete, and its braided monoidal structure is made of
cells in `2Vect_k`.

* `FurtherTheorems.CauchyTarget.ofModularCat C`: the category of `C` as an object of `2Vect_k`.
* `FurtherTheorems.CauchyTarget.ModularCells V C`: cells which give to this object the braided monoidal
  structure of `C`; they exist (`FurtherTheorems.CauchyTarget.nonempty_modularCells`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Bicategory TensorCat
open HandleCalculus.CompletedTensor

noncomputable section

namespace FurtherTheorems.CauchyTarget

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The category of a modular category is Cauchy complete. -/
theorem isCauchyComplete_modularCat (C : ModularCat.{w, v, u} k) : IsCauchyComplete C.carrier :=
  have := C.isMultifusion
  have ⟨_, _⟩ := IsLocallyFinite.abelian (k := k) (C := C.carrier)
  { toHasFiniteBiproducts := IsLocallyFinite.hasFiniteBiproducts k C.carrier
    toIsIdempotentComplete := Idempotents.isIdempotentComplete_of_abelian C.carrier }

section Cells

variable {k : Type u} [Field k] [IsAlgClosed k] (C : ModularCat.{u, u, u + 1} k)

/-- The category of a modular category as an object of `2Vect_k`. -/
abbrev ofModularCat : TwoVect.{u, u, u + 1} k :=
  ⟨{ carrier := C.carrier
     isCauchyComplete := isCauchyComplete_modularCat C }⟩

/-- The monoidal structure of a modular category, on the object of `2Vect_k`. -/
abbrev monoidalOfModularCat : MonoidalCategory (Ob (ofModularCat C)) :=
  C.monoidalCategory

attribute [local instance] monoidalOfModularCat

/-- The braiding of a modular category, on the object of `2Vect_k`. -/
abbrev braidedOfModularCat : BraidedCategory (Ob (ofModularCat C)) :=
  C.braidedCategory

attribute [local instance] braidedOfModularCat

/-- Cells in `2Vect_k` which give to the category of a modular category its braided monoidal
structure. -/
abbrev ModularCells (V : CompletedSymMonBicat k) :=
  BraidedCells V (ofModularCat C)

/-- The cells of a modular category exist. -/
theorem nonempty_modularCells (V : CompletedSymMonBicat k) : Nonempty (ModularCells C V) :=
  have := C.isMultifusion
  have : MonoidalPreadditive (Ob (ofModularCat C)) :=
    IsMultitensor.monoidalPreadditiveB (k := k) (C := C.carrier)
  have : MonoidalLinear k (Ob (ofModularCat C)) :=
    IsMultitensor.monoidalLinear (k := k) (C := C.carrier)
  nonempty_braidedCells V (ofModularCat C)

end Cells

end FurtherTheorems.CauchyTarget

end
