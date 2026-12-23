import Canon.Lemmas.Surface.FiniteOrderSimple.Separating
import Canon.Published2.HeisenbergGroup
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The Heisenberg group as a group of permutations

The detection of separating curves writes the elements of the Heisenberg group of a bilinear form
modulo `n` as permutations. They are the left translations of the official Heisenberg group.

## Main results

* `Published2.Links.HeisenbergGroup.toPerm`: the Heisenberg group embedded in the permutations.
* `Published2.Links.HeisenbergGroup.toPerm_apply`: the permutations are the left translations.
* `Published2.Links.HeisenbergGroup.mem_range_toPerm`: the image consists of the elements `heis`.
-/

namespace Published2.Links.HeisenbergGroup

open Matrix Surface.FiniteOrderSimple

variable {g n : ℕ} (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n))

/-- The official Heisenberg group of the form with matrix `B` as a group of permutations of its
elements: the pair `(v, t)` acts as `heis B v t`. -/
def toPerm : HeisenbergGroup (toBilin' B) →*
    Equiv.Perm ((Fin g ⊕ Fin g → ZMod n) × ZMod n) where
  toFun x := heis B x.1 x.2
  map_one' := heis_zero
  map_mul' x y := by
    rw [heis_mul, ← toBilin'_apply']
    rfl

/-- **The permutations are left translations**: `heis B v t` multiplies the elements of the
Heisenberg group by `(v, t)` from the left. -/
theorem toPerm_apply (x y : HeisenbergGroup (toBilin' B)) :
    toPerm B x (y.1, y.2) = ((x * y).1, (x * y).2) := by
  refine Prod.ext rfl ?_
  change x.2 + y.2 + x.1 ⬝ᵥ B *ᵥ y.1 = _
  rw [← toBilin'_apply']
  rfl

/-- Different elements of the Heisenberg group give different permutations. -/
theorem injective_toPerm : Function.Injective (toPerm B) := fun _ _ h =>
  Prod.ext (heis_inj h).1 (heis_inj h).2

/-- The elements of the Heisenberg group give exactly the permutations `heis B v t`, which therefore
form a group isomorphic to it. -/
theorem mem_range_toPerm (e : Equiv.Perm ((Fin g ⊕ Fin g → ZMod n) × ZMod n)) :
    e ∈ (toPerm B).range ↔ ∃ v t, heis B v t = e :=
  ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨v, t, h⟩ => ⟨(v, t), h⟩⟩

end Published2.Links.HeisenbergGroup
