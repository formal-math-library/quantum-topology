/-
The counts of the rectangles with one `X` are homotopies between the variables.
-/
import Canon.Lemmas.Grid.VariableHomotopy
import Canon.Lemmas.Links3.Grid.RectangleCount

/-!
# The homotopies that count the rectangles with one `X`

Over the field with two elements, the count of the empty rectangles that contain the `X` of a given
column of a grid diagram and no other `X` is a homotopy, on the unblocked grid complex, between the
variable of the `O` in the row of this `X` and the variable of the `O` in its column.  Hence the
variables of two columns of one component of the link are homotopic by a map that is linear over the
polynomial ring.

## Main results

* `Published3.Grid.minusDifferential_rectangleCount`: the homotopy formula.
* `Published3.Grid.exists_linear_homotopy`: the variables of one component are homotopic.
-/

namespace Published3

namespace Grid

open MvPolynomial

variable {n : ℕ} (G : Grid.Diagram n)

/-- In the model of the generators `V^m x`, the count of the rectangles with one `X` is
`Grid.Diagram.countOp` for the multiplicities `1` at this `X` and `0` at the others. -/
theorem monomialEquiv_countOp_single (j : Fin n)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    Grid.monomialEquiv n (ZMod 2) (G.countOp (ZMod 2) ∅ (Pi.single j 1) v) =
      rectangleCount G (ZMod 2) (fun _ => 1)
        (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0)
        (Grid.monomialEquiv n (ZMod 2) v) :=
  monomialEquiv_eq_rectangleCount (fun x m => by
    simp [Grid.Diagram.countOp_single, Grid.Diagram.ChainCond, funext_iff, Pi.single_apply]) v

/-- **The homotopy formula.**  For the `X` of column `j`, with the `O` of column `i` in its row, the
count `H` of the rectangles with this `X` alone satisfies `∂ H + H ∂ = V_i + V_j` on the unblocked
grid complex. -/
theorem minusDifferential_rectangleCount (j : Fin n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.minusDifferential (ZMod 2) (fun _ => 1) (rectangleCount G (ZMod 2) (fun _ => 1)
          (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0) c) +
        rectangleCount G (ZMod 2) (fun _ => 1)
          (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0)
          (G.minusDifferential (ZMod 2) (fun _ => 1) c) =
      (X (G.O.symm (G.X j)) : MvPolynomial (Fin n) (ZMod 2)) • c +
        (X j : MvPolynomial (Fin n) (ZMod 2)) • c := by
  have hmul : ∀ a : Fin n, Grid.Diagram.blockedMulVar (ZMod 2) ∅ a =
      MonomialGenerators.mulVar (ZMod 2) _ a := fun a => by
    unfold Grid.Diagram.blockedMulVar
    exact if_neg (Finset.notMem_empty a)
  have hd : G.blockedBoundary (ZMod 2) (fun _ => 1) ∅ = G.countOp (ZMod 2) ∅ 0 :=
    G.blockedBoundary_one_eq_countOp ∅
  have key := G.countOp_homotopy (k := ZMod 2) ∅ j
  rw [hmul, hmul] at key
  obtain ⟨v, rfl⟩ := (Grid.monomialEquiv n (ZMod 2)).surjective c
  rw [G.minusDifferential_eq (ZMod 2) _ (Grid.isSignFunction_of_two_eq_zero (by decide) _),
    ← monomialEquiv_countOp_single, ← G.monomialEquiv_blockedBoundary (ZMod 2), hd,
    ← G.monomialEquiv_blockedBoundary (ZMod 2), hd, ← monomialEquiv_countOp_single, ← map_add,
    ← Grid.Diagram.monomialEquiv_mulVar, ← Grid.Diagram.monomialEquiv_mulVar, ← map_add]
  exact congrArg _ (LinearMap.congr_fun key v)

/-- **The variables of one component are homotopic.** For two columns `i` and `j` on one component
of the link, the multiplications by `V_i` and `V_j` on the unblocked grid complex are homotopic by a
map that is linear over the polynomial ring. -/
theorem exists_linear_homotopy {i j : Fin n} (h : G.comp i = G.comp j) :
    ∃ H : Module.End (MvPolynomial (Fin n) (ZMod 2))
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      ∀ c, G.minusDifferential (ZMod 2) (fun _ => 1) (H c) +
          H (G.minusDifferential (ZMod 2) (fun _ => 1) c) =
        ((X i : MvPolynomial (Fin n) (ZMod 2)) - X j) • c := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
  subst ht
  clear h
  induction t with
  | zero => exact ⟨0, fun c => by simp⟩
  | succ t ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨H + rectangleCount G (ZMod 2) (fun _ => 1) fun r => ∀ l, r.chain (l, G.X l) =
      if l = (G.next ^ (t + 1)) i then 1 else 0, fun c => ?_⟩
    have hnext : G.O.symm (G.X ((G.next ^ (t + 1)) i)) = (G.next ^ t) i := by
      rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    have h1 := minusDifferential_rectangleCount G ((G.next ^ (t + 1)) i) c
    rw [hnext] at h1
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_add_add_comm, hH, h1, ← add_smul,
      ← add_smul, CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_assoc,
      CharTwo.add_cancel_left (X ((G.next ^ t) i))]

end Grid

end Published3
