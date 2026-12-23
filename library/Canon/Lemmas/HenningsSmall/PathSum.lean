/-
Sums of integers over the later places of paths.
-/
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Ring

/-!
# Sums over the later places of a path

When beads on the strands of a closed braid are multiplied along a component, a bead is moved
past all beads that come after it on its component. The degree that it crosses is the sum of
the degrees at the later places.

## Main definitions

* `HenningsSmall.tailSum l d p`: the sum of `d` over the places after `p` in the list `l`.
* `HenningsSmall.tailPair l x d`: the sum over `l` of `x` times the later sum of `d`.
-/

namespace HenningsSmall

variable {ι : Type*} [DecidableEq ι]

/-- The sum of `d` over the places that come after `p` in the list `l`. -/
def tailSum : List ι → (ι → ℤ) → ι → ℤ
  | [], _, _ => 0
  | a :: l, d, p => if p = a then (l.map d).sum else tailSum l d p

/-- The sum over the places of `l` of `x` times the sum of `d` over the later places. -/
def tailPair : List ι → (ι → ℤ) → (ι → ℤ) → ℤ
  | [], _, _ => 0
  | a :: l, x, d => x a * (l.map d).sum + tailPair l x d

/-- The later sum is additive. -/
theorem tailSum_add (l : List ι) (d e : ι → ℤ) (p : ι) :
    tailSum l (d + e) p = tailSum l d p + tailSum l e p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tailSum]
    split
    · exact List.sum_map_add
    · exact ih

/-- The later sum of weights that vanish on the list is zero. -/
theorem tailSum_eq_zero_of_forall {l : List ι} {d : ι → ℤ} (h : ∀ r ∈ l, d r = 0) (p : ι) :
    tailSum l d p = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tailSum]
    split
    · exact List.sum_eq_zero fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact h r (List.mem_cons_of_mem _ hr)
    · exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- On a list without repetitions the pairing is the sum of the products with the later sums. -/
theorem tailPair_eq_sum {l : List ι} (hl : l.Nodup) (x d : ι → ℤ) :
    tailPair l x d = (l.map fun p => x p * tailSum l d p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    simp only [tailPair, List.map_cons, List.sum_cons, tailSum, if_true, ih hl]
    congr 2
    refine List.map_congr_left fun p hp => ?_
    rw [if_neg (ne_of_mem_of_not_mem hp ha)]

/-- The sum of a list of values concentrated at one place. -/
theorem sum_map_single {l : List ι} (hl : l.Nodup) (s : ι) (e : ℤ) :
    (l.map (Pi.single s e : ι → ℤ)).sum = if s ∈ l then e else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.sum_cons, ih hl]
    by_cases h : s = a
    · subst h
      simp [ha]
    · simp [Ne.symm h, h]

/-- The places before `s` see the whole weight concentrated at `s`, the others none of it. -/
theorem tailSum_single {l₁ l₂ : List ι} {s : ι} (hl : (l₁ ++ s :: l₂).Nodup) (e : ℤ) (p : ι) :
    tailSum (l₁ ++ s :: l₂) (Pi.single s e) p = if p ∈ l₁ then e else 0 := by
  induction l₁ with
  | nil =>
    obtain ⟨hs, hl⟩ := List.nodup_cons.1 hl
    have h0 : ∀ r ∈ l₂, (Pi.single s e : ι → ℤ) r = 0 := fun r hr =>
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hr hs) _
    simp only [List.nil_append, tailSum, List.not_mem_nil, if_false, sum_map_single hl, if_neg hs,
      tailSum_eq_zero_of_forall h0, ite_self]
  | cons a l ih =>
    rw [List.cons_append, List.nodup_cons] at hl
    simp only [List.cons_append, tailSum, sum_map_single hl.2, ih hl.2, List.mem_cons,
      List.mem_append, true_or, or_true, if_true]
    split <;> simp_all

end HenningsSmall
