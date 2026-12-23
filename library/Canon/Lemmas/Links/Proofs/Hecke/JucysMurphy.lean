import Canon.Lemmas.Hecke.Seminormal.JucysMurphy
import Canon.Lemmas.Links.Hecke.JucysMurphy

/-!
# Jucys–Murphy elements of the Hecke algebras: the two definitions agree

`Published.Hecke.jucysMurphy` is a weighted sum over the transpositions that exchange a strand with
a strand before it, in the Hecke algebra with the relation `T ^ 2 = a T + b`.
`HeckeAlgebraB.Seminormal.jm` is given by a recursion, in the Hecke algebra over a field with the
relation `T ^ 2 = (q - 1) T + q`. For `a = q - 1` and `b = q ≠ 0` they are the same elements.

## Main results

* `Published.Links.JucysMurphy.jm_eq_jucysMurphy`: the elements of the strands agree.
* `Published.Links.JucysMurphy.jm_eq_zero`: beyond the last strand the recursion gives zero.
-/

open HeckeAlgebraB HeckeAlgebraB.Seminormal
open Published.Hecke (jucysMurphy)

namespace Published.Links.JucysMurphy

variable {k : Type*} [Field k]

/-- **The two definitions of the Jucys–Murphy elements agree**: for an invertible element `q` of a
field, the element `HeckeAlgebraB.Seminormal.jm q m j` of the Hecke algebra on `m` strands is the
element `Published.Hecke.jucysMurphy` of the strand `j`. -/
theorem jm_eq_jucysMurphy (q : k) [Invertible q] {m : ℕ} (j : Fin m) :
    jm q m j = jucysMurphy (q - 1) q j := by
  obtain _ | n := m
  · exact j.elim0
  induction j using Fin.induction with
  | zero => rw [Published.Hecke.jucysMurphy_zero]; rfl
  | succ j ih =>
    have h : tg q (n + 1) j = T (q - 1) q (n := n + 1) j := dif_pos j.2
    rw [Published.Hecke.jucysMurphy_succ, ← ih, Fin.val_succ, jm_succ, h,
      invOf_eq_inv]
    rfl

/-- The element `HeckeAlgebraB.Seminormal.jm q m j` is zero when the Hecke algebra has no strand
`j`. -/
theorem jm_eq_zero (q : k) {m j : ℕ} (h : m ≤ j) : jm q m j = 0 := by
  obtain _ | j := j
  · rfl
  · have h' : tg q m j = 0 := dif_neg (by omega)
    rw [jm_succ, h', mul_zero, add_zero, smul_zero]

end Published.Links.JucysMurphy
