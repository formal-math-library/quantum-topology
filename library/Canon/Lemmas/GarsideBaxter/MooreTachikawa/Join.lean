/-
Joining two Hamiltonian algebras along one leg of each.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Twisted

/-!
# Joins

For an involution `θ` of the group a join of Hamiltonian algebras of `G^α` and of `G^β` along legs
`a` and `b` is a twisted contraction of their product along this pair: the second leg is read
through `θ`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.IsJoin θ X Y a b e Z`: the join.

## Main results

* `GarsideBaxter.MooreTachikawa.IsJoin.of_isomorphic_source`: joins respect isomorphisms.
* `GarsideBaxter.MooreTachikawa.IsJoin.comm`: joins are commutative.
-/

noncomputable section

open RightComodule TensorProduct

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α α' β β' γ γ' : Type} (θ : GroupInvolution G)

/-- The Hamiltonian algebra `Z` is the join of `X` at the leg `a` and `Y` at the leg `b`, twisted by
`θ` at `b`, the leg `c` of `Z` being the leg `e c` of the product. -/
def IsJoin (X : HamiltonianAlgebra fun _ : α ↦ G) (Y : HamiltonianAlgebra fun _ : β ↦ G)
    (a : α) (b : β) (e : γ → α ⊕ β) (Z : HamiltonianAlgebra fun _ : γ ↦ G) : Prop :=
  IsTwistedContraction θ (prod X Y) (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e Z

variable {θ} {X X' : HamiltonianAlgebra fun _ : α ↦ G} {Y Y' : HamiltonianAlgebra fun _ : β ↦ G}
  {Z Z' : HamiltonianAlgebra fun _ : γ ↦ G} {a : α} {b : β} {e : γ → α ⊕ β}

/-- Joins are unique up to isomorphism. -/
theorem IsJoin.isomorphic (h : IsJoin θ X Y a b e Z) (h' : IsJoin θ X Y a b e Z') :
    Z.Isomorphic Z' :=
  IsTwistedContraction.isomorphic h h'

/-- A join may be replaced by an isomorphic algebra. -/
theorem IsJoin.of_isomorphic (h : IsJoin θ X Y a b e Z) (hZ : Z.Isomorphic Z') :
    IsJoin θ X Y a b e Z' :=
  IsTwistedContraction.of_isomorphic h hZ

/-- The factors of a join may be replaced by isomorphic algebras. -/
theorem IsJoin.of_isomorphic_source (h : IsJoin θ X Y a b e Z) (hX : X'.Isomorphic X)
    (hY : Y'.Isomorphic Y) : IsJoin θ X' Y' a b e Z :=
  IsTwistedContraction.of_isomorphic_source h (prod_congr hX hY)

/-- Relabelling a join. -/
theorem IsJoin.reindex (h : IsJoin θ X Y a b e Z) (τ : γ' ≃ γ) :
    IsJoin θ X Y a b (e ∘ τ) (Z.reindex τ) :=
  IsTwistedContraction.reindex h τ

/-- A join with a relabelled first factor. -/
theorem IsJoin.reindex_left {σ : α' ≃ α} {a' : α'} {e' : γ → α' ⊕ β}
    (h : IsJoin θ X Y a b e Z) (ha : σ a' = a) (he : ∀ c, (e' c).map σ id = e c) :
    IsJoin θ (X.reindex σ) Y a' b e' Z := by
  refine IsTwistedContraction.of_isomorphic_source ?_ (prod_reindex X Y σ (Equiv.refl β))
  rw [isTwistedContraction_reindex_iff]
  subst ha
  obtain rfl : (σ.sumCongr (Equiv.refl β)) ∘ e' = e := funext he
  exact h

/-- A join with a relabelled second factor. -/
theorem IsJoin.reindex_right {τ : β' ≃ β} {b' : β'} {e' : γ → α ⊕ β'}
    (h : IsJoin θ X Y a b e Z) (hb : τ b' = b) (he : ∀ c, (e' c).map id τ = e c) :
    IsJoin θ X (Y.reindex τ) a b' e' Z := by
  refine IsTwistedContraction.of_isomorphic_source ?_ (prod_reindex X Y (Equiv.refl α) τ)
  rw [isTwistedContraction_reindex_iff]
  subst hb
  obtain rfl : ((Equiv.refl α).sumCongr τ) ∘ e' = e := funext he
  exact h

/-- Joins are commutative. -/
theorem IsJoin.comm (h : IsJoin θ X Y a b e Z)
    (he : Function.Injective (Sum.elim e (Sum.elim (fun _ : Unit ↦ Sum.inl a)
      fun _ : Unit ↦ Sum.inr b))) : IsJoin θ Y X b a (Sum.swap ∘ e) Z := by
  refine IsTwistedContraction.of_isomorphic_source ?_ (prod_comm Y X)
  rw [isTwistedContraction_reindex_iff]
  have h' := IsTwistedContraction.swap he h
  have hc : (Equiv.sumComm β α) ∘ (Sum.swap ∘ e) = e := funext fun c ↦ Sum.swap_swap _
  rw [hc]
  exact h'

end GarsideBaxter.MooreTachikawa
