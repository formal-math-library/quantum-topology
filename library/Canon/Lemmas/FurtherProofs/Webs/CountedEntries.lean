/-
Linear maps which count points over a part of the generators.
-/
import Canon.Lemmas.FurtherProofs.Webs.Entries
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Entries which count points

* `InstantonWeb.hasEntries_linearCombination`: the entries of a linear map which counts points, all
  of which lie over a part of the generators.
-/

open Set
open Finsupp (single)

namespace InstantonWeb

variable {X Y C D : Type*}

/-- **Linear maps whose entries are numbers of points**, all of which lie over a part of the
generators. -/
theorem hasEntries_linearCombination [Finite Y] {p : X → C} {q : Y → D} {Q : C → D → Type*}
    {n : X → Y → ZMod 2} (h : ∀ x y, (Nat.card (Q (p x) (q y)) : ZMod 2) = n x y)
    (hp : ∀ x y, Q x y → x ∈ range p) (hq : ∀ x y, Q x y → y ∈ range q) :
    HasEntries p q (Finsupp.linearCombination (ZMod 2) fun x =>
      ∑ᶠ y, single y ((Nat.card (Q x y) : ℕ) : ZMod 2)) n := by
  have h1 (x : C) (y : D) (hy : x ∉ range p ∨ y ∉ range q) :
      ((Nat.card (Q x y) : ℕ) : ZMod 2) = 0 := by
    have : IsEmpty (Q x y) := ⟨fun z => hy.elim (· (hp x y z)) (· (hq x y z))⟩
    simp
  have h2 (x : C) (y : D) : (∑ᶠ y, single y ((Nat.card (Q x y) : ℕ) : ZMod 2)) y =
      (Nat.card (Q x y) : ℕ) := by
    have h3 : (Function.support fun y => single y ((Nat.card (Q x y) : ℕ) : ZMod 2)).Finite :=
      (finite_range q).subset fun y hy => by_contra fun h4 =>
        hy ((congrArg _ (h1 x y (.inr h4))).trans (Finsupp.single_zero y))
    refine ((Finsupp.applyAddHom y).map_finsum h3).trans
      ((finsum_eq_single _ y fun z hz => ?_).trans ?_)
    · exact Finsupp.single_eq_of_ne' hz
    · exact Finsupp.single_eq_same
  refine ⟨fun x y => ?_, fun {x} hx => ?_, fun a {y} hy => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul, h2, h]
  · rw [Finsupp.linearCombination_single, one_smul]
    ext y
    rw [h2, h1 x y (.inl hx), Finsupp.zero_apply]
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finsupp.smul_apply, h2, h1 x y (.inr hy), smul_zero]

end InstantonWeb
