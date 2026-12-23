/-
The part of a cover of an invariant line in the virtual normal bundle as an edge contribution.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.EdgeFactor
import Canon.FurtherNotions.CoverClass

/-!
# Covers of invariant lines in a threefold

The Euler classes of the moving parts of `H⁰(f^*T)` and `H¹(f^*T)` for a cover `f` of an invariant
line are the products of weights in `GromovWitten.edgeContribution`, which also counts the
automorphisms of the cover.

## Main results

* `FurtherNotions.coverClass_eq_prod`: the contribution of a cover, weight by weight.
* `FurtherNotions.coverClass_eq_edgeContribution`: the two forms.
* `FurtherNotions.coverClass_sub`: the summands of the tangent bundle in another order.
-/

open Finset GromovWitten FurtherNotions.EdgeWeights

namespace FurtherNotions

/-- The factor of a cover, weight by weight. -/
theorem coverClass_eq_prod {K : Type*} [Field K] [DecidableEq K] {r : ℕ} (t : K) (a : Fin r → K)
    (l : Fin r → ℤ) (d : ℕ) :
    coverClass t a l d = ∏ i, (∏ k ∈ Ioo (l i * d) 0, (a i - k * (t / d))) /
      ∏ k ∈ Icc 0 (l i * d) with a i - (k : ℤ) * (t / d) ≠ 0, (a i - k * (t / d)) :=
  prod_congr rfl fun i _ => by rw [det_obstructionAction, movingDet_globalAction]

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **A cover of an invariant line in a threefold** contributes its degree times the contribution of
an edge, where no weight on the sections of the normal bundle is zero. -/
theorem coverClass_eq_edgeContribution {a : Fin 3 → K} (ha : a 0 ≠ 0) {l : Fin 3 → ℤ} (hl : l 0 = 2)
    {d : ℕ} (hd : d ≠ 0) (h : ∀ i ≠ 0, ∀ k ∈ Icc 0 (l i * d), a i - (k : K) * (a 0 / d) ≠ 0) :
    coverClass (a 0) a l d = d * edgeContribution (a 0) (a 1) (a 2) (l 1) (l 2) d := by
  classical
  have := algebraRat.charZero K
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd
  have h0 : ∀ i ≠ 0, movingDet (globalAction (a 0 / d) (a i) (l i * d)) =
      LinearMap.det (globalAction (a 0 / d) (a i) (l i * d)) := fun i hi => by
    rw [movingDet_globalAction, det_globalAction, filter_true_of_mem (h i hi)]
  have h2 : LinearMap.det (obstructionAction (a 0 / d) (a 0) (2 * d)) = 1 := by
    rw [det_obstructionAction, Ioo_eq_empty (by omega), prod_empty]
  rw [edgeContribution_eq_det ha _ _ _ _ hd, coverClass, Fin.prod_univ_three, h0 1 one_ne_zero,
    h0 2 (by decide), hl, h2]
  field_simp

omit [Algebra ℚ K] in
/-- The summands of the tangent bundle may be counted from the direction `j` on. -/
theorem coverClass_sub {r : ℕ} [NeZero r] (t : K) (a : Fin r → K) (l : Fin r → ℤ) (d : ℕ)
    (j : Fin r) : coverClass t a (fun i => l (i - j)) d = coverClass t (fun i => a (j + i)) l d :=
  let F (x : K) (m : ℤ) := LinearMap.det (obstructionAction (t / d) x (m * d)) /
    movingDet (globalAction (t / d) x (m * d))
  (Equiv.prod_comp (Equiv.addLeft j) fun i => F (a i) (l (i - j))).symm.trans
    (prod_congr rfl fun i _ => congrArg (F (a (j + i))) (congrArg l (add_sub_cancel_left j i)))

end FurtherNotions
