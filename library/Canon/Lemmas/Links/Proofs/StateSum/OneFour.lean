import Canon.Lemmas.StateSum.Graded.FaceSum
import Canon.Published.StateSum.OneFour

/-!
# The identity of the 1–4 Pachner move: the two definitions

The identity behind the 1–4 Pachner move for the weights of a state sum is defined twice in the
library. In `StateSum.IsOneFourOn` every triangle has the same finite set of states, whatever the
labels of its edges, and in `Published.StateSum.IsOneFour` this set may depend on the labels. The
weights of the tetrahedra take the labels of the six edges in two different orders.

## Main results

* `Published.Links.StateSum.weightEquiv`: the weights of the tetrahedra in the two orders.
* `Published.Links.StateSum.isOneFourOn_iff`: the two identities agree.
-/

namespace Published.Links.StateSum

open _root_.StateSum (TetWeights IsOneFourOn)

variable {k : Type*} [Field k] {J I₀ : Type*}

/-- A weight of tetrahedra takes the labels of the edges `(01)`, `(02)`, `(12)`, `(23)`, `(13)`,
`(03)` in this order, or in the order `(01)`, `(02)`, `(03)`, `(12)`, `(13)`, `(23)`. -/
def weightEquiv : TetWeights k J I₀ ≃ StateSum.TetrahedronWeight k fun _ _ _ : J => I₀ where
  toFun g e01 e02 e03 e12 e13 e23 := g e01 e02 e12 e23 e13 e03
  invFun g e01 e02 e12 e23 e13 e03 := g e01 e02 e03 e12 e13 e23
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The two identities of the 1–4 Pachner move agree**: `StateSum.IsOneFourOn` is
`Published.StateSum.IsOneFour` for finite sets of labels and of states, the same states for every
triangle. -/
theorem isOneFourOn_iff [Fintype J] [Fintype I₀] (de : Fin 5 → Fin 5 → J → k)
    (gp gn : TetWeights k J I₀) (c : k) :
    IsOneFourOn de gp gn c ↔ StateSum.IsOneFour de (weightEquiv gp) (weightEquiv gn) c := by
  unfold IsOneFourOn StateSum.IsOneFour
  simp (maxSteps := 10000000) only [finsum_eq_sum_of_fintype]
  exact ⟨fun h e02 e03 e04 e23 e24 e34 s234 s034 s024 s023 => h e02 e03 e04 e23 e24 e34 s023 s024
      s034 s234, fun h e02 e03 e04 e23 e24 e34 s023 s024 s034 s234 =>
      h e02 e03 e04 e23 e24 e34 s234 s034 s024 s023⟩

end Published.Links.StateSum
