/-
The double nerve of a preordered monoid: the one of the proofs and the official one.
-/
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Canon.Published2.MonoidDoubleNerve
import Mathlib.Algebra.Order.Group.Opposite

/-!
# The double nerve of a preordered monoid

In the proofs a chain of elements of a monoid `M` has the composites `m i j * m j l = m i l`, and in
the category of a monoid with one object the product is written in the other order.  So the double
nerve of the proofs is the official double nerve of the opposite monoid.

## Main definitions

* `Published2.Links.HigherCat.monoidNerveSetIso`: the isomorphism of bisimplicial sets.
-/

universe u

open CategoryTheory HigherCat MulOpposite

noncomputable section

namespace Published2.Links.HigherCat

variable {M : Type u} [Monoid M] {k : ℕ}

/-- The element of an arrow of a chain in the category of the opposite monoid, or `1`. -/
private def entry (F : ComposableArrows (SingleObj Mᵐᵒᵖ) k) (i j : Fin (k + 1)) : M :=
  if h : i ≤ j then unop (F.map (homOfLE h) : Mᵐᵒᵖ) else 1

private theorem entry_of_le (F : ComposableArrows (SingleObj Mᵐᵒᵖ) k) {i j : Fin (k + 1)}
    (h : i ≤ j) : entry F i j = unop (F.map (homOfLE h) : Mᵐᵒᵖ) :=
  dif_pos h

/-- A chain of elements of a monoid as a chain of arrows of the category of the opposite monoid. -/
def chainArrows (k : ℕ) : MonoidChain M k ≃ ComposableArrows (SingleObj Mᵐᵒᵖ) k where
  toFun m :=
    { obj := fun _ => SingleObj.star _
      map := fun {i j} _ => (op (m.1 i j) : Mᵐᵒᵖ)
      map_id := fun i => congrArg op (m.2.1 i i le_rfl)
      map_comp := fun {i j l} f g => congrArg op (m.2.2 i j l (leOfHom f) (leOfHom g)).symm }
  invFun F := ⟨entry F, fun i j h => by
    by_cases hij : i ≤ j
    · obtain rfl := le_antisymm hij h
      exact (entry_of_le F le_rfl).trans (congrArg unop (F.map_id i))
    · exact dif_neg hij, fun i j l h h' => by
    rw [entry_of_le F h, entry_of_le F h', entry_of_le F (h.trans h')]
    exact congrArg unop (F.map_comp (homOfLE h) (homOfLE h')).symm⟩
  left_inv m := Subtype.ext (funext₂ fun i j => by
    by_cases h : i ≤ j
    · exact dif_pos h
    · exact (dif_neg h).trans (m.2.1 i j (le_of_not_ge h)).symm)
  right_inv F := Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg op (entry_of_le F (leOfHom f)))

/-- The simplices of the two double nerves. -/
def simplexEquiv [Preorder M] (k l : ℕ) : (Fin (l + 1) →o MonoidChain M k) ≃
    {F : Fin (l + 1) → ComposableArrows (SingleObj Mᵐᵒᵖ) k //
      ∀ ⦃i j⦄ (f : i ⟶ j), Monotone (β := Mᵐᵒᵖ) fun a => (F a).map f} where
  toFun c := ⟨fun a => chainArrows k (c a), fun i j _ _ _ h => c.monotone h i j⟩
  invFun F := ⟨fun a => (chainArrows k).symm (F.1 a), fun a b h i j => by
    change entry (F.1 a) i j ≤ entry (F.1 b) i j
    by_cases hij : i ≤ j
    · rw [entry_of_le _ hij, entry_of_le _ hij]
      exact unop_le_unop.2 (F.2 (homOfLE hij) h)
    · exact ((dif_neg hij).trans (dif_neg hij).symm).le⟩
  left_inv c := OrderHom.ext _ _ (funext fun a => (chainArrows k).symm_apply_apply (c a))
  right_inv F := Subtype.ext (funext fun a => (chainArrows k).apply_symm_apply (F.1 a))

variable (M) in
/-- **The double nerve of the proofs is the official double nerve of the opposite monoid**, for
every preordered monoid: a simplex keeps its elements. -/
def monoidNerveSetIso [Preorder M] : monoidNerveSet M ≅
    ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).prod' (Pi.eval _ 1)).op ⋙
      monoidDoubleNerve Mᵐᵒᵖ :=
  NatIso.ofComponents (fun _ => (simplexEquiv _ _).toIso) fun _ => rfl

end Published2.Links.HigherCat

end
