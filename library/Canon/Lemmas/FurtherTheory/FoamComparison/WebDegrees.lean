/-
The degrees of the factorization of a web modulo two.
-/
import Canon.FoamCategories.CrossingWeb
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.ZMod.Basic

/-!
# Degrees of factorizations modulo two

* `FurtherTheory.FoamComparison.intCast_genDegree`: a set of rows has the degree of its size.
* `FurtherTheory.FoamComparison.shift_crossingWeb_self`: the shifts of the resolutions of a
  crossing of two strands of one colour.
-/

open FoamCat

namespace FurtherTheory.FoamComparison

/-- The degree of a monomial is even. -/
theorem intCast_weight_varDegree {S : Type} {c : S → ℕ} (u : (Σ s, Fin (c s)) →₀ ℕ) :
    ((Finsupp.weight MarkedWeb.varDegree u : ℤ) : ZMod 2) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [Finsupp.weight_apply, Finsupp.sum, Int.cast_sum]
  exact Finset.sum_eq_zero fun v _ => by simp [MarkedWeb.varDegree, h2]

/-- The degree modulo `2` of the basis element of a set of rows. -/
theorem intCast_genDegree {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (n : ℕ)
    (S : Finset (Fin W.numRows)) :
    ((W.genDegree n S : ℤ) : ZMod 2) = W.shift + (n + 1) * S.card := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hr : ∀ r, ((W.rowDegree n r : ℤ) : ZMod 2) = n + 1 := fun r => by
    simp [MarkedWeb.rowDegree, h2, CharTwo.sub_eq_add]
  rw [MarkedWeb.genDegree, Int.cast_add, Int.cast_sum, Finset.sum_congr rfl fun r _ => hr r,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The shifts of the resolutions of a crossing of two strands of the colour `a`. -/
theorem shift_crossingWeb_self {a : ℕ} (t : CrossingState a a) :
    (crossingWeb a a t).shift = -((t.1 : ℤ) * (a - (t.1 : ℤ)) + a * (t.1 : ℤ)) := by
  have ht : (t.1 : ℕ) ≤ a := Nat.lt_succ_iff.1 t.1.isLt
  refine (congrArg Neg.neg (Fin.sum_univ_four fun v => ((MarkedWeb.pairProductSum
    (((crossingWeb a a t).outs v).map (crossingWeb a a t).colour) : ℕ) : ℤ))).trans ?_
  simp [crossingWeb, MarkedWeb.pairProductSum, MarkedWeb.colour, cornerColour, Nat.cast_sub ht]

end FurtherTheory.FoamComparison
