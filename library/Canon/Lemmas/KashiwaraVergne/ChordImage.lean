/-
The infinitesimal braids are the simplicial images of the one on two strands.
-/
import Canon.Lemmas.KashiwaraVergne.AssociatorTder

/-!
# The infinitesimal braids as simplicial images

The special derivation `t = (y, x)` in two variables sends `x` to `[x, y]` and `y` to `[y, x]`.  Its
images under the simplicial maps which put the two variables at the places `i` and `j` are the
infinitesimal braids `t^{i,j}`.

## Main results

* `KV.infBraid_eq_ins`: `t^{i,j}` is the image of `(y, x)`.
-/

namespace KV

variable {K : Type*} [Field K] {n : ℕ} {i j : Fin n}

/-- **Infinitesimal braids are simplicial images.**  The tuple `t^{i,j}` of two distinct strands is
the image of `(y, x)` under the simplicial map which puts the first variable at the place `i` and
the second at the place `j`. -/
theorem infBraid_eq_ins (h : i ≠ j) : infBraid K n i j =
    ins (fun p => if p = i then some 0 else if p = j then some 1 else none)
      ![Ass.gen 1, Ass.gen 0] := by
  have h2 : infBraid K 2 0 1 = ![Ass.gen 1, Ass.gen 0] := by
    ext1 p
    fin_cases p <;> simp [infBraid]
  rw [← h2, ins_infBraid]
  ext1 p
  have h0 (p) : (if p = i then some (0 : Fin 2) else if p = j then some 1 else none) = some 0 ↔
      p = i := by split_ifs <;> simp_all
  have h1 (p) : (if p = i then some (0 : Fin 2) else if p = j then some 1 else none) = some 1 ↔
      p = j := by split_ifs <;> simp_all
  simp only [infBraid, strandSum, h0, h1, Finset.filter_eq', Finset.mem_univ, if_true,
    Finset.sum_singleton]

end KV
