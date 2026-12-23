import Canon.GaussDiagram.Formula.LongFiniteType
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.WellFounded

/-!
# The double points of a singular long knot and their order

The order in which the double points are listed, and that of the two passages through each, is
read off from the curve, so a singular long knot is determined by its curve; and a curve with
transversal double points numbered and named in any way underlies a singular long knot.

## Main results

* `Knot.SingularLongKnot.ext_toFun`: equal curves give equal singular long knots.
* `Knot.SingularLongKnot.exists_of_branch`: any numbering can be brought into the order of the
  line.
-/

open scoped ContDiff

namespace Knot.SingularLongKnot

variable {k : ℕ}

/-- Every first passage of one singular long knot is a first passage of another on the same
curve, and its second passage is the second passage there. -/
theorem exists_branch_eq_of_toFun_eq {k' : ℕ} (K : SingularLongKnot k)
    (K' : SingularLongKnot k') (h : K.toFun = K'.toFun) (j : Fin k) :
    ∃ j', ∀ c, K.branch j c = K'.branch j' c := by
  have he := (K.eq_iff' (K.branch j true) (K.branch j false)).2
    (Or.inr ⟨j, true, rfl, rfl⟩)
  rw [h] at he
  rcases (K'.eq_iff' _ _).1 he with h' | ⟨j', c, h₁, h₂⟩
  · exact absurd h' (K.branch_lt' j).ne
  · have hlt := K.branch_lt' j
    cases c
    · rw [h₁, h₂] at hlt
      exact absurd hlt (not_lt.2 (K'.branch_lt' j').le)
    · exact ⟨j', fun c => by cases c <;> [exact h₂; exact h₁]⟩

/-- A singular long knot is determined by its curve. -/
theorem ext_toFun {K K' : SingularLongKnot k} (h : K.toFun = K'.toFun) : K = K' := by
  have hrange : (Set.range fun j => K.branch j true) = Set.range fun j => K'.branch j true := by
    refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨j, rfl⟩
    · obtain ⟨j', hj⟩ := K.exists_branch_eq_of_toFun_eq K' h j
      exact ⟨j', (hj true).symm⟩
    · obtain ⟨j', hj⟩ := K'.exists_branch_eq_of_toFun_eq K h.symm j
      exact ⟨j', (hj true).symm⟩
  have htrue := congrFun ((K.branch_strictMono'.range_inj K'.branch_strictMono').1 hrange)
  have hb : K.branch = K'.branch := by
    funext j c
    obtain ⟨j', hj⟩ := K.exists_branch_eq_of_toFun_eq K' h j
    rw [hj c, (K'.branch_injective' j' true j true ((hj true).symm.trans (htrue j))).1]
  cases K; cases K'
  simp only at h hb
  subst h; subst hb
  rfl

/-- A curve with `k` transversal double points, numbered and named in any way, underlies a
singular long knot, whose double points are the given ones renumbered. -/
theorem exists_of_branch (f : ℝ → EuclideanSpace ℝ (Fin 3)) (b : Fin k → Bool → ℝ)
    (hf : ContDiff ℝ ∞ f) (hd : ∀ t, deriv f t ≠ 0)
    (heq : ∀ s t, f s = f t ↔ s = t ∨ ∃ j c, s = b j c ∧ t = b j !c)
    (hb : ∀ j c j' c', b j c = b j' c' → j = j' ∧ c = c')
    (ht : ∀ j, LinearIndependent ℝ ![deriv f (b j true), deriv f (b j false)])
    (hline : ∃ R : ℝ, ∀ t, R ≤ |t| → f t = LongKnot.line t) :
    ∃ K : SingularLongKnot k, K.toFun = f ∧ ∃ (e : Fin k ≃ Fin k) (d : Fin k → Bool),
      ∀ j c, K.branch j c = b (e j) (if c then d j else !d j) := by
  have hne : ∀ j, b j true ≠ b j false := fun j h => Bool.noConfusion (hb j true j false h).2
  let first : Fin k → ℝ := fun j => b j (decide (b j true < b j false))
  let e : Fin k ≃ Fin k := Tuple.sort first
  let d : Fin k → Bool := fun j => decide (b (e j) true < b (e j) false)
  have hd' : ∀ j c, (if c then d j else !d j) = (if d j then c else !c) := fun j c => by
    cases c <;> cases d j <;> rfl
  refine ⟨{
    toFun := f
    branch := fun j c => b (e j) (if c then d j else !d j)
    contDiff' := hf
    deriv_ne_zero' := hd
    eq_iff' := fun s t => (heq s t).trans (or_congr_right ⟨?_, ?_⟩)
    branch_injective' := fun j c j' c' h => ?_
    branch_lt' := fun j => ?_
    branch_strictMono' := ?_
    transversal' := fun j => ?_
    eq_line' := hline }, rfl, e, d, fun _ _ => rfl⟩
  · rintro ⟨j, c, rfl, rfl⟩
    refine ⟨e.symm j, if d (e.symm j) then c else !c, ?_, ?_⟩ <;>
      cases c <;> cases h : d (e.symm j) <;> simp
  · rintro ⟨j, c, rfl, rfl⟩
    exact ⟨e j, _, rfl, by cases c <;> cases d j <;> rfl⟩
  · obtain ⟨h1, h2⟩ := hb _ _ _ _ h
    obtain rfl := e.injective h1
    refine ⟨rfl, ?_⟩
    cases c <;> cases c' <;> cases hh : d j <;> simp [hh] at h2 ⊢
  · rcases lt_or_gt_of_ne (hne (e j)) with h | h
    · simpa [d, h] using h
    · simpa [d, not_lt.2 h.le] using h
  · refine Monotone.strictMono_of_injective (fun i j hij => ?_) fun i j h => ?_
    · simpa [first, d] using Tuple.monotone_sort first hij
    · exact e.injective (hb _ _ _ _ h).1
  · cases hj : d j
    · simpa [hj] using (LinearIndependent.pair_symm_iff).1 (ht (e j))
    · simpa [hj] using ht (e j)

end Knot.SingularLongKnot
