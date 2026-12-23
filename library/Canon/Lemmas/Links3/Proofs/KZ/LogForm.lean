/-
The logarithmic forms of the proofs are the official Knizhnik–Zamolodchikov forms.
-/
import Canon.Lemmas.StatementNotions.FlatOneForm.KnizhnikZamolodchikov

/-!
# The logarithmic forms on the space of distinct points

`StatementNotions.logForm c i j` is the form `c d log (z i - z j)` on all of `ℂⁿ`.  On the
configurations of distinct points it is `c` times the official form
`KnizhnikZamolodchikov.oneForm i j`, which is only defined there.

## Main results

* `Published3.Links.logForm_eq_smul_oneForm`: for every factor `c` and every two distinct indices.
* `Published3.Links.logForm_one_eq_oneForm`: with the factor `1` the two forms are equal.
-/

noncomputable section

namespace Published3.Links

variable {n : ℕ}

/-- **The form `c d log (z i - z j)` is `c` times the official form**, at every configuration of
distinct points and for every two distinct indices. -/
theorem logForm_eq_smul_oneForm (c : ℂ) {i j : Fin n} (h : i ≠ j)
    (z : KnizhnikZamolodchikov.configurationSpace n) :
    StatementNotions.logForm c i j z = c • KnizhnikZamolodchikov.oneForm i j h z := by
  rw [StatementNotions.logForm, KnizhnikZamolodchikov.oneForm, smul_smul]

/-- With the factor `1` the form is the official one. -/
theorem logForm_one_eq_oneForm {i j : Fin n} (h : i ≠ j)
    (z : KnizhnikZamolodchikov.configurationSpace n) :
    StatementNotions.logForm 1 i j z = KnizhnikZamolodchikov.oneForm i j h z := by
  rw [logForm_eq_smul_oneForm 1 h, one_smul]

end Published3.Links
