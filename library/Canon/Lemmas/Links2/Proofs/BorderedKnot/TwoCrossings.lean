import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Move

/-!
# The operations of one crossing below another

The proof that two crossings far from each other may change their heights computes with a formula
for the operations of one crossing below another.  These are the operations of the box tensor
product of the bimodules of the two crossings.

## Main result

* `Published2.Links.BorderedKnot.box_op_eq_pairOp`
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot CrossingLocal

attribute [local instance] Classical.propDecidable

/-- **The operations of two crossings.** Let `q` and `p` say whether the crossing of the strands `j`
and `j + 1` and the one of the strands `i` and `i + 1` below it are positive.  The operations of the
box tensor product of their bimodules are given by the formula `CrossingLocal.pairOp` of the proofs,
for all generators and all inputs. -/
theorem box_op_eq_pairOp {m k i j : ℕ} {S : Finset ℕ} (p q : Bool)
    (g h : ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box (crossingOf q m k S j)).Gen)
    (as : List (PureElement m k S)) :
    ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box (crossingOf q m k S j)).op g as h =
      pairOp p q S (kindEquiv q g.1.2) (kindEquiv p g.1.1) (kindEquiv q h.1.2) (kindEquiv p h.1.1)
        as := by
  refine (DAOperations.box_op_of_length_two (crossingOf_length p) g h as).trans ?_
  simp only [pairOp, op_eq_kindOp]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ rfl) ?_
  · exact ite_congr (propext (and_congr_right fun _ => (kindEquiv q).injective.eq_iff.symm))
      (fun _ => rfl) fun _ => rfl
  · exact Coefficients.splitSum_congr _ fun u v => Fintype.sum_equiv (kindEquiv q) _ _ fun z => rfl

end Published2.Links.BorderedKnot
