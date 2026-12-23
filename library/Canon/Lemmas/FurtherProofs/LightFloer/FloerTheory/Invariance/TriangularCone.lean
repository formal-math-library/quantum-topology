/-
Lemmas of `TriangularCone`, with lighter imports.
-/
import Mathlib.Order.BourbakiWitt

/-!
# Chain maps into complexes with more generators

The lemmas of `FloerTheory.Invariance.TriangularCone` that the proofs of the Floer groups use.

## Main results

* `FloerTheory.blockCoeff'`
* `FloerTheory.matchingSplit'`
* `FloerTheory.reachable_ssubset'`
-/

noncomputable section

namespace FloerTheory

variable {R : Type*}

variable {G G' B Q : Type*}
  {h : B ⊕ Q ≃ G'} {L : Set ℤ}

/-- The coefficients of the block into `B` of the map `f` on the source together with the
differential `c'` on the generators in `Q`. -/
def blockCoeff' (f : G → G' → ℤ → R) (c' : G' → G' → ℤ → R) (h : B ⊕ Q ≃ G') :
    G ⊕ Q → B → ℤ → R :=
  Sum.elim (fun x b => f x (h (.inl b))) fun q b => c' (h (.inr q)) (h (.inl b))

/-- The split of partners and pairs, each a source and a target, into the partners with the targets
and the sources. -/
def matchingSplit' (G Q : Type*) : (G ⊕ Q) ⊕ Q ≃ G ⊕ (Q ⊕ Q) :=
  (Equiv.sumAssoc G Q Q).trans ((Equiv.refl G).sumCongr (Equiv.sumComm Q Q))

/-- A relation without cycles lowers an energy: the set of the elements that can be reached. -/
theorem reachable_ssubset' {α : Type*} {r : α → α → Prop} (hr : ∀ a, ¬ Relation.TransGen r a a)
    {a b : α} (hab : r a b) : {d | Relation.TransGen r b d} ⊂ {d | Relation.TransGen r a d} :=
  ⟨fun _ hd => Relation.TransGen.head hab hd, fun hsub => hr b (hsub (.single hab))⟩

end FloerTheory
