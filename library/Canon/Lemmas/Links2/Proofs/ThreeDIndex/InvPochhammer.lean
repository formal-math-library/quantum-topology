import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.QSummation
import Canon.Lemmas.Links2.QPochhammerInv

/-!
# The reciprocal q-Pochhammer symbol of the tetrahedron index

The proofs on the tetrahedron index use the reciprocal `1 / (q)_n` for every integer `n`, as a
Laurent series in `t` with `q = t ^ 2`.  It is the official reciprocal q-Pochhammer symbol at `t ^
2`.

## Main result

* `Published2.Links.ThreeDIndex.intInvPochhammer_eq_qPochhammerInv`
-/

open HahnSeries

namespace Published2.Links.ThreeDIndex

/-- **Reciprocal q-Pochhammer symbols.**  For every integer `n` the Laurent series `1 / (q)_n` of
the proofs is the official one at `q = t ^ 2`. -/
theorem intInvPochhammer_eq_qPochhammerInv (n : ℤ) :
    _root_.ThreeDIndex.intInvPochhammer n = qPochhammerInv (single 2 1 : LaurentSeries ℤ) n := by
  rcases lt_or_ge n 0 with h | h
  · rw [_root_.ThreeDIndex.intInvPochhammer_of_neg h, qPochhammerInv_of_neg _ h]
  · lift n to ℕ using h
    rw [_root_.ThreeDIndex.intInvPochhammer_natCast, qPochhammerInv_single_two]

end Published2.Links.ThreeDIndex
