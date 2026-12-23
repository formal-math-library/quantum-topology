import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit

/-!
# Sections of the nerve of finite families of elements of a partial order

The functor from the finite families of elements of a partial order to pointed finite sets has
sections: an element `x` gives the section of the constant families at `x`.  The edges of this
section over the pointed maps under which every point other than the base point has exactly
one preimage are coCartesian; the edge over the map from `{*}` to `{*, 1}` is coCartesian only
when `x` is the least element.

## Main definitions and results

* `InfinityCat.JoinFam.constSection x`: the section of the constant families at `x`.
* `InfinityCat.JoinFam.isCoCartesianEdge_constSection_iff`: its coCartesian edges.
* `InfinityCat.JoinFam.isCoCartesianEdge_constSection_of_isInert`,
  `InfinityCat.JoinFam.eq_bot_of_isCoCartesianEdge_constSection`,
  `InfinityCat.JoinFam.isCoCartesianEdge_constSection_bot`: the three cases used.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace JoinFam

variable {L : Type w}

section Preorder

variable [Preorder L]

/-- The section of the functor from finite families of elements of `L` to pointed finite sets
given by an element `x`: it sends `{*, 1, …, n}` to the family of `n` copies of `x`. -/
def constSection (x : L) : FinPtd.{w} ⥤ JoinFam L where
  obj n := ⟨n.card, fun _ => x⟩
  map α := ⟨α, fun _ _ _ => le_rfl⟩

/-- The nerve of the section of an element is a section of the map to the nerve of pointed
finite sets. -/
theorem nerveMap_constSection_comp_proj (x : L) :
    nerveMap (constSection x) ≫ proj L = 𝟙 NFin.{w} :=
  rfl

end Preorder

variable [SemilatticeSup L] [OrderBot L]

/-- The edge of the section of `x` over a pointed map `α` is coCartesian exactly when `x` is
at most every member of the pushforward along `α` of the constant family at `x`. -/
theorem isCoCartesianEdge_constSection_iff (x : L) {m n : FinPtd.{w}} (α : m ⟶ n) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ ((constSection x).map α)) ↔
      ∀ b : Fin n.card, x ≤ push α (fun _ : Fin m.card => x) b :=
  ⟨fun h => le_push_of_isCoCartesianEdge _ h, fun h => isCoCartesianEdge_of_le_sup _ h⟩

/-- The edges of the section of `x` over the inert pointed maps are coCartesian. -/
theorem isCoCartesianEdge_constSection_of_isInert (x : L) {m n : FinPtd.{w}} (α : m ⟶ n)
    (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ ((constSection x).map α)) :=
  (isCoCartesianEdge_constSection_iff x α).2 fun b => by
    obtain ⟨a, ha, -⟩ := hα b
    exact le_push α (fun _ : Fin m.card => x) ha

/-- The edge of the section of `x` over a pointed map from `{*}` is coCartesian only when `x`
is the least element, if the target is not `{*}`. -/
theorem eq_bot_of_isCoCartesianEdge_constSection (x : L) {n : FinPtd.{w}}
    (α : FinPtd.of.{w} 0 ⟶ n) (b : Fin n.card)
    (h : IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ ((constSection x).map α))) :
    x = ⊥ :=
  le_bot_iff.1 (((isCoCartesianEdge_constSection_iff x α).1 h b).trans
    (push_le α _ fun a => a.elim0))

/-- Every edge of the section of the least element is coCartesian. -/
theorem isCoCartesianEdge_constSection_bot {m n : FinPtd.{w}} (α : m ⟶ n) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ ((constSection (⊥ : L)).map α)) :=
  (isCoCartesianEdge_constSection_iff ⊥ α).2 fun _ => bot_le

end JoinFam

end InfinityCat
