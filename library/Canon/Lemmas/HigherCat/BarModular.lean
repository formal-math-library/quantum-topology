import Canon.Lemmas.HigherCat.BarGamma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel

/-!
# Box functions from modular functions

Let `N x y` be an element of an abelian group for all vertices `x` and `y` of a grid, such that
cutting a box in two at the height `z` in one direction gives `N(whole) + N(cut) = N(below) +
N(above)`, where `cut` is the box that is degenerate at `z` in this direction.  This holds for the
Euler characteristic of the parts of a space over overlapping intervals.  Then the alternating sum
of `N` over the boxes with lower corner `x` that are degenerate in some of the directions is a box
function.

## Main definitions and results

* `HigherCat.relativeSum N`: the alternating sum.
* `HigherCat.isBoxFunction_relativeSum`: it is a box function.
-/

universe u

open Function

namespace HigherCat

variable {d : ℕ} {K K' : Fin d → SimplexCategory} {A : Type u} [AddCommGroup A]

/-- The alternating sum of `N` over the boxes with lower corner `x` whose upper corner is that of
`y` in some directions and that of `x` in the others. -/
def relativeSum (N : GridVertex K → GridVertex K → A) (x y : GridVertex K) : A :=
  ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
    (-1 : ℤ) ^ S.card • N x (S.piecewise x (x ⊔ y))

/-- The boxes of the sum in pairs of one box and its degeneration in the direction `i`. -/
theorem relativeSum_eq (N : GridVertex K → GridVertex K → A) (x y : GridVertex K) (i : Fin d) :
    relativeSum N x y = ∑ S ∈ (Finset.univ.erase i).powerset, (-1 : ℤ) ^ S.card •
      (N x (S.piecewise x (x ⊔ y)) - N x (update (S.piecewise x (x ⊔ y)) i (x i))) := by
  generalize hs : (Finset.univ : Finset (Fin d)).erase i = s
  have hi : i ∉ s := hs ▸ Finset.notMem_erase i _
  rw [relativeSum, ← Finset.insert_erase (Finset.mem_univ i), hs, Finset.sum_powerset_insert hi,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.card_insert_of_notMem fun h => hi (Finset.mem_powerset.1 hS h),
    Finset.piecewise_insert, pow_succ, smul_sub, sub_eq_add_neg, mul_neg_one, neg_smul]

/-- **Box functions from modular functions.** -/
theorem isBoxFunction_relativeSum {N : GridVertex K → GridVertex K → A}
    (hN : ∀ (i : Fin d) (x y : GridVertex K) (z : Fin ((K i).len + 1)), x i ≤ z → z ≤ y i →
      N x y + N (update x i z) (update y i z) = N x (update y i z) + N (update x i z) y) :
    IsBoxFunction A (relativeSum N) := by
  refine ⟨fun x y ⟨i, hi⟩ => ?_, fun i x y z hx hy => ?_⟩
  · rw [relativeSum_eq N x y i]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h : S.piecewise x (x ⊔ y) i = x i := by
      by_cases hS : i ∈ S <;> simp [hS, hi]
    rw [← h, update_eq_self, sub_self, smul_zero]
  · simp only [relativeSum_eq N _ _ i]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS : i ∉ S := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.1 hS h)
    have h1 : S.piecewise x (x ⊔ update y i z) = update (S.piecewise x (x ⊔ y)) i z := by
      refine funext fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp [hS, hx]
      · by_cases hjS : j ∈ S <;> simp [hj, hjS]
    have h2 : S.piecewise (update x i z) (update x i z ⊔ y) = S.piecewise x (x ⊔ y) := by
      refine funext fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp [hS, hy, hx.trans hy]
      · by_cases hjS : j ∈ S <;> simp [hj, hjS]
    have h3 : S.piecewise x (x ⊔ y) i = y i := by simp [hS, hx.trans hy]
    rw [← smul_add, h1, h2, update_idem, update_self]
    have := hN i x (S.piecewise x (x ⊔ y)) z hx (h3 ▸ hy)
    congr 1
    rw [eq_sub_of_add_eq this]
    abel

/-- The alternating sum is compatible with morphisms of multi-indices. -/
theorem relativeSum_map (θ : K ⟶ K') (N : GridVertex K' → GridVertex K' → A) (x y : GridVertex K) :
    relativeSum N (GridVertex.map θ x) (GridVertex.map θ y) =
      relativeSum (fun x y => N (GridVertex.map θ x) (GridVertex.map θ y)) x y :=
  Finset.sum_congr rfl fun S _ => congrArg (fun w => (-1 : ℤ) ^ S.card • N (GridVertex.map θ x) w)
    (funext fun i => by
      by_cases hi : i ∈ S
      · simp [GridVertex.map, hi]
      · simp [GridVertex.map, hi, (θ i).toOrderHom.monotone.map_sup])

/-- The alternating sum is additive. -/
theorem relativeSum_sum {ι : Type*} (s : Finset ι) (N : ι → GridVertex K → GridVertex K → A)
    (x y : GridVertex K) :
    relativeSum (fun x y => ∑ i ∈ s, N i x y) x y = ∑ i ∈ s, relativeSum (N i) x y := by
  simp only [relativeSum, Finset.smul_sum]
  exact Finset.sum_comm

/-- If `N` vanishes on the degenerate boxes with lower corner `x`, its alternating sum is `N`. -/
theorem relativeSum_eq_self {N : GridVertex K → GridVertex K → A} {x y : GridVertex K} (h : x ≤ y)
    (hN : ∀ w, (∃ i, w i = x i) → N x w = 0) : relativeSum N x y = N x y := by
  rw [relativeSum, Finset.sum_eq_single ∅]
  · simp [sup_eq_right.2 h]
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    rw [hN _ ⟨i, by simp [hi]⟩, smul_zero]
  · simp

end HigherCat
