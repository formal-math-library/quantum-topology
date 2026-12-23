import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.QuantumGroup.ClusterRealisation.PathTerm

/-!
# The terms of the path sums as ordered products

The Weyl ordered monomial of the first vertices of a path of the `D_n`-quiver is a power of `q`
times the product of the variables of these vertices, in the order of the path.

## Main results

* `QuantumGroup.ClusterRealisation.pathMonomial_eq_smul_prod`: the terms as the source prints them.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- One more vertex of a path multiplies the term by `q` times the variable of this vertex, on the
right. -/
theorem pathMonomial_succ (c : k) (s : Bool) (i : Fin n) {j : ℕ} (hj : j + 1 < 2 * (i : ℕ) + 3) :
    pathMonomial v c s i (j + 2) = ((v ^ 2 : kˣ) : k) • (pathMonomial v c s i (j + 1) *
      DiscTorus.monomial v (Pi.single (pathVertex s i ⟨j + 1, hj⟩) 1)) := by
  have h0 := form_discMatrix_swap (pathExponent s i (j + 1)) (pathExponent s i (j + 1))
  have h := form_pathExponent_self s i (Nat.lt_succ_self j) (Nat.le_of_lt_succ hj)
  rw [pathExponent_succ s i hj, map_add,
    show quiverForm (discMatrix n) (pathExponent s i (j + 1)) (pathExponent s i (j + 1)) = 0 by
      omega, zero_add] at h
  change c • DiscTorus.monomial v (pathExponent s i (j + 2)) =
    _ • ((c • DiscTorus.monomial v (pathExponent s i (j + 1))) * _)
  rw [pathExponent_succ s i hj, smul_mul_assoc, smul_comm _ c]
  refine congrArg (c • ·) ?_
  rw [DiscTorus.monomial, DiscTorus.monomial, DiscTorus.monomial, QuantumTorus.e_mul_e, h,
    smul_smul, ← Units.val_mul]
  simp

/-- The terms of the source: for `j = i' + r` the term with `j + 1` vertices is `c q ^ (i' + r)`
times the product `V_(i', -i') ⋯ V_(i', r)` of the variables along the path, or the same product of
the variables `Λ`. -/
theorem pathMonomial_eq_smul_prod (c : k) (s : Bool) (i : Fin n) {j : ℕ}
    (hj : j < 2 * (i : ℕ) + 3) :
    pathMonomial v c s i (j + 1) = (c * ((v ^ 2 : kˣ) : k) ^ j) •
      (List.ofFn fun l : Fin (j + 1) =>
        DiscTorus.monomial v (Pi.single (pathVertex s i (l.castLE hj)) 1)).prod := by
  induction j with
  | zero =>
    change c • DiscTorus.monomial v (pathExponent s i 1) = _
    rw [pathExponent_succ s i hj, pathExponent_zero, zero_add, pow_zero, mul_one]
    simp
  | succ j ih =>
    have h (f : Fin (j + 2) → DiscTorus k v n) : (List.ofFn f).prod =
        (List.ofFn fun l : Fin (j + 1) => f l.castSucc).prod * f (Fin.last _) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rw [pathMonomial_succ v c s i hj, ih (Nat.lt_of_succ_lt hj), smul_mul_assoc, smul_smul, h,
      mul_left_comm, ← pow_succ']
    rfl

end QuantumGroup.ClusterRealisation
