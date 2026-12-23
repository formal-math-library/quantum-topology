import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.FermionDatum

/-!
# Comparisons over a double cover

The group of the marked objects of a fusion 2-category with a fermion is a double cover of its
group. We write down cochains on such a cover that compare two data and that the deck transformation
passes.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.CentralComparison`: the comparisons.
-/

namespace FurtherProofs.EmergentFermions.FermionDatum

/-- Cochains on a double cover of two groups that compare two data and that the deck transformation
passes. -/
structure CentralComparison (d d' : FermionDatum) where
  /-- The double cover. -/
  cover : Type
  [isGroup : Group cover]
  /-- The lift of the involutions. -/
  involution : CentralInvolution cover
  /-- The deck transformation. -/
  deck : CentralInvolution cover
  /-- The projection to the first group. -/
  left : cover →* d.group
  /-- The projection to the second group. -/
  right : cover →* d'.group
  left_surjective : Function.Surjective left
  right_surjective : Function.Surjective right
  left_eq_one_iff (g : cover) : left g = 1 ↔ g = 1 ∨ g = deck.elt
  right_eq_one_iff (g : cover) : right g = 1 ↔ g = 1 ∨ g = deck.elt
  left_involution : left involution.elt = d.involution.elt
  right_involution : right involution.elt = d'.involution.elt
  /-- The marks, whose coboundary is the twist. -/
  mark : cover → ZMod 2
  mark_mul (g h : cover) : mark (g * h) = mark g + mark h + d.cochain.twist (left g) (left h)
  mark_deck : mark deck.elt = 1
  mark_involution : mark involution.elt = 1
  /-- The automorphism of the tensor product. -/
  cochain : ComparisonCochain involution
  compares : cochain.Compares (d.cochain.pullback left left_involution)
    (d'.cochain.pullback right right_involution)
  /-- The scalars of the associativity cells. -/
  scalar : cover → cover → cover → ℂˣ
  isAssocScalar : FermionDelooping.IsAssocScalar (d.cochain.pullback left left_involution)
    (d'.cochain.pullback right right_involution) cochain scalar
  isHomomorphismScalar : FermionDelooping.IsHomomorphismScalar
    (d.cochain.pullback left left_involution) (d'.cochain.pullback right right_involution) cochain
      (fun k l m p => d.scalar (left k) (left l) (left m) (left p))
      (fun k l m p => d'.scalar (right k) (right l) (right m) (right p)) scalar
  charge_deck (g : cover) : cochain.charge deck.elt g = cochain.charge g deck.elt
  /-- The scalars of the 1-morphism that the deck transformation gives. -/
  phase : cover → ℂˣ
  phase_shift (e : ZMod 2) (g : cover) : phase (involution.shift e g) = phase g
  scalar_deck (g h : cover) : scalar deck.elt g h * scalar g h deck.elt * phase (g * h) =
    scalar g deck.elt h * phase g * phase h

namespace CentralComparison

instance {d d' : FermionDatum} (E : CentralComparison d d') : Group E.cover := E.isGroup

end CentralComparison

end FurtherProofs.EmergentFermions.FermionDatum
