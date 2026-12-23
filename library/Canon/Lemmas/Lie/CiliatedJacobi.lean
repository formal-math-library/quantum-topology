import Canon.Lemmas.Lie.InvariantFields

/-!
# The Jacobi identity over a totally ordered set of legs

For a tensor `t + c` that solves the classical Yang-Baxter equation, with `t` antisymmetric and `c`
invariant, put `t + c` on the pairs `v < w` of a totally ordered set, `t - c` on the pairs `w < v`
and `t` on the diagonal.  The triple expressions then vanish off the diagonal, so the Jacobiator
is a sum of trivectors of `c`, one for each leg.

## Main results

* `LieAlgebra.halfEdgeBracket_ordered_jacobiator`: the Jacobiator.
-/

open TensorProduct

noncomputable section

namespace LieAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {B : Type*} [CommRing B] [Algebra R B] {V : Type*} [Fintype V] [LinearOrder V]

/-- The sign of a pair in a totally ordered set. -/
def orderSign (R : Type*) [CommRing R] (v w : V) : R :=
  if v < w then 1 else if w < v then -1 else 0

omit [Fintype V] in
/-- The sign changes when the pair is reversed. -/
theorem orderSign_swap (v w : V) : orderSign R w v = -orderSign R v w := by
  rcases lt_trichotomy v w with h | rfl | h <;> simp [orderSign, *, lt_asymm]

omit [Fintype V] in
/-- The signs of a triple give the coefficient `1`, unless the three legs coincide. -/
theorem orderSign_triple (a b d : V) :
    orderSign R a b * orderSign R a d - orderSign R a b * orderSign R b d +
        orderSign R a d * orderSign R b d - 1 =
      if a = b ∧ a = d then -1 else 0 := by
  rcases lt_trichotomy a b with hab | hab | hab <;>
    rcases lt_trichotomy a d with had | had | had <;>
      rcases lt_trichotomy b d with hbd | hbd | hbd <;>
        first
        | (exfalso; order)
        | simp [orderSign, *, lt_asymm, ne_of_lt, ne_of_gt]

/-- The Jacobiator of the ordered family is minus the trivector of `c` in each leg. -/
theorem halfEdgeBracket_ordered_jacobiator {α : V → L →ₗ[R] B →ₗ[R] B} {t c : L ⊗[R] L}
    (ht : TensorProduct.comm R L L t = -t) (hcs : TensorProduct.comm R L L c = c)
    (hc : ∀ x : L, ⁅x, c⁆ = 0) (hr : IsClassicalYangBaxter R (t + c))
    (hα : ∀ v x f g, α v x (f * g) = f * α v x g + α v x f * g)
    (hlie : ∀ v w x y f, α v x (α w y f) - α w y (α v x f) =
      if v = w then α v ⁅x, y⁆ f else 0) (f g h : B) :
    let K : V → V → L ⊗[R] L := fun v w => t + orderSign R v w • c
    halfEdgeBracket α K f (halfEdgeBracket α K g h) +
        halfEdgeBracket α K g (halfEdgeBracket α K h f) +
        halfEdgeBracket α K h (halfEdgeBracket α K f g) =
      -∑ a, trivectorValue (α a) (α a) (α a) f g h (cartanTrivector R c) := by
  intro K
  have hK : ∀ v w, TensorProduct.comm R L L (K v w) = -K w v := by
    intro v w
    simp only [K, map_add, map_smul, ht, hcs, orderSign_swap v w, neg_smul]
    abel
  rw [halfEdgeBracket_jacobiator hK hα hlie, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a ?_ (by simp), Finset.sum_eq_single a ?_ (by simp)]
  · simp only [K]
    rw [yangBaxterTriple_eq hc ht hr, orderSign_triple]
    simp
  · intro d _ hd
    simp only [K]
    rw [yangBaxterTriple_eq hc ht hr, orderSign_triple, if_neg fun h => hd h.2.symm]
    simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun d _ => ?_
    simp only [K]
    rw [yangBaxterTriple_eq hc ht hr, orderSign_triple, if_neg fun h => hb h.1.symm]
    simp

end LieAlgebra
