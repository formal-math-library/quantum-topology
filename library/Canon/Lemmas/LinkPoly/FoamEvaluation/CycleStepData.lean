/-
Steps between webs round a cycle that bounds on one side.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepSymm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Cycle steps

A step round a convex polygon needs the polygon empty of segments.  For a foam that is not to lie
in space less is needed: a closed cycle of segments without repetition such that at each of its
points the segment that leaves it, if there is one, is on the outer side.  The region it bounds may
have any shape, segments inside it, or be the outer one.

* `GlFoam.IsCycleStep`: two webs differ by a flow round such a cycle.
* `GlFoam.IsCycleStep.exists_flowStep`: points off all lines of the sides, near any given one.
* `GlFoam.IsCycleStep.centre`: one of them, the centre of the membrane.
* `GlFoam.IsCycleStep.symm`: a step read backwards.
-/

namespace GlFoam

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {left : Bool}

open Classical in
/-- The webs `Γ` and `Γ'` differ by the flow `m` round the cycle `P` of three or more different
points, which bounds on its left if `left` is true and on its right otherwise: at every point of
the cycle another segment there is met, turning left, after the one of the cycle to the inner side
of which the other side of the cycle lies.  Segments of the two webs coincide up to direction or
meet at most in common ends, and at most three leave any point. -/
structure IsCycleStep (Γ Γ' : PlaneWeb) (m : ℕ) (P : Fin n → ℝ × ℝ) (left : Bool) : Prop where
  /-- The membrane is not empty. -/
  pos : 0 < m
  /-- The cycle has three points at least. -/
  three_le : 3 ≤ n
  /-- The points of the cycle differ. -/
  injective : Function.Injective P
  /-- The flows differ by `m` round the cycle. -/
  step : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) *
    (((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
      (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card)
  /-- Segments of the two webs coincide up to direction or meet at most in common ends. -/
  meet : ∀ x y, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) =
        {unionTail Γ Γ' y, unionHead Γ Γ' y} ∨
    segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ∩
        segment ℝ (unionTail Γ Γ' y) (unionHead Γ Γ' y) ⊆
      ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) ∩
        {unionTail Γ Γ' y, unionHead Γ Γ' y}
  /-- Another segment at a point of the cycle lies on the outer side. -/
  outside : ∀ j q, q ≠ P (j + 1) → q ≠ P (j - 1) → Γ.Joins (P j) q ∨ Γ'.Joins (P j) q →
    if left then TurnsLeft (P (j + 1) - P j) (P (j - 1) - P j) (q - P j)
    else TurnsLeft (P (j - 1) - P j) (P (j + 1) - P j) (q - P j)
  /-- At most three segments leave a point. -/
  valence : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3

/-- The sign of the inner side: `1` to the left and `-1` to the right. -/
def innerSign (left : Bool) : ℝ :=
  if left then 1 else -1

/-- The point `X` is on the inner side of the side `k` of the cycle. -/
def IsInner (P : Fin n → ℝ × ℝ) (left : Bool) (X : ℝ × ℝ) (k : Fin n) : Prop :=
  0 < innerSign left * det2 (P (k + 1) - P k) (X - P k)

/-- A curve of degree two that is not in a line leaves finitely many lines. -/
theorem exists_off_lines {ι : Type} [Finite ι] (p a b : ℝ × ℝ) (hab : det2 a b ≠ 0)
    (base dir : ι → ℝ × ℝ) (hdir : ∀ i, dir i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ∀ i, det2 (dir i) (p + t • a + t ^ 2 • b - base i) ≠ 0 := by
  classical
  let f : ι → Polynomial ℝ := fun i => Polynomial.C (det2 (dir i) (p - base i)) +
    Polynomial.C (det2 (dir i) a) * Polynomial.X + Polynomial.C (det2 (dir i) b) * Polynomial.X ^ 2
  have hf : ∀ i, f i ≠ 0 := by
    intro i e
    have h1 := congrArg (fun q => Polynomial.coeff q 1) e
    have h2 := congrArg (fun q => Polynomial.coeff q 2) e
    simp [f, Polynomial.coeff_C] at h1 h2
    have h0 : ∀ x y : ℝ, det2 (x, y) a = 0 → det2 (x, y) b = 0 → (x, y) = (0 : ℝ × ℝ) := by
      intro x y ha hb
      simp only [det2] at ha hb hab
      have hx : (a.1 * b.2 - a.2 * b.1) * x = 0 := by linear_combination a.1 * hb - b.1 * ha
      have hy : (a.1 * b.2 - a.2 * b.1) * y = 0 := by linear_combination a.2 * hb - b.2 * ha
      exact Prod.ext ((mul_eq_zero.1 hx).resolve_left hab) ((mul_eq_zero.1 hy).resolve_left hab)
    exact hdir i (h0 _ _ h1 h2)
  have hfin : (⋃ i, {t : ℝ | (f i).IsRoot t}).Finite :=
    Set.finite_iUnion fun i => Polynomial.finite_setOfPred_isRoot (hf i)
  obtain ⟨t, ht, hbad⟩ := ((Set.Ioo_infinite hδ).sdiff hfin).nonempty
  refine ⟨t, ht, fun i e => hbad (Set.mem_iUnion.2 ⟨i, ?_⟩)⟩
  show (f i).eval t = 0
  rw [← e]
  simp [f, det2]
  ring

namespace IsCycleStep

variable (h : IsCycleStep Γ Γ' m P left)
include h

/-- Off the lines of the sides and through no end a point makes a flow step. -/
theorem toFlowStep {X : ℝ × ℝ} (hside : ∀ k, det2 (P (k + 1) - P k) (X - P k) ≠ 0)
    (hend : ∀ x, X ≠ unionTail Γ Γ' x ∧ X ≠ unionHead Γ Γ' x) : IsFlowStep Γ Γ' m P X :=
  ⟨h.pos, h.three_le, h.injective, hside, hend, h.step, h.meet, h.valence⟩

/-- On every short piece of a curve of degree two that is not in a line there is a centre. -/
theorem exists_flowStep (p a b : ℝ × ℝ) (hab : det2 a b ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, IsFlowStep Γ Γ' m P (p + t • a + t ^ 2 • b) := by
  have ha : a ≠ 0 := fun e => hab (by simp [e, det2])
  obtain ⟨t, ht, hoff⟩ := exists_off_lines p a b hab
    (Sum.elim P (Sum.elim (unionTail Γ Γ') (unionHead Γ Γ')))
    (Sum.elim (fun k => P (k + 1) - P k) fun _ => a)
    (by
      rintro (k | x)
      · exact sub_ne_zero.2 fun e => (fin_succ_ne h.three_le k).1 (h.injective e)
      · exact ha) hδ
  refine ⟨t, ht, h.toFlowStep (fun k => hoff (Sum.inl k)) fun x => ⟨fun e => ?_, fun e => ?_⟩⟩
  · exact hoff (Sum.inr (Sum.inl x)) (by simp [e, det2])
  · exact hoff (Sum.inr (Sum.inr x)) (by simp [e, det2])

/-- There is a centre. -/
theorem exists_centre : ∃ X, IsFlowStep Γ Γ' m P X :=
  let ⟨_, _, hX⟩ := h.exists_flowStep 0 (1, 0) (0, 1) (by simp [det2]) one_pos
  ⟨_, hX⟩

/-- The centre of the membrane: a point off the lines of the sides at which no segment ends. -/
noncomputable def centre : ℝ × ℝ :=
  h.exists_centre.choose

/-- The centre makes a flow step. -/
theorem flowStep : IsFlowStep Γ Γ' m P h.centre :=
  h.exists_centre.choose_spec

/-- A cycle step read backwards is a step round the reversed cycle, which bounds on the other
side. -/
theorem symm : IsCycleStep Γ' Γ m (P ∘ Fin.rev) (!left) := by
  have hrev : ∀ j : Fin n, (j + 1).rev = j.rev - 1 ∧ (j - 1).rev = j.rev + 1 := fun j =>
    ⟨by rw [eq_sub_iff_add_eq, rev_add_one_add_one], by
      rw [← rev_add_one_add_one (j - 1), sub_add_cancel]⟩
  refine ⟨h.pos, h.three_le, h.injective.comp Fin.rev_injective, flow_rev h.step,
    fun x y => ?_, fun j q hn hp hq => ?_, valence_swap h.valence⟩
  · rw [(union_swap Γ Γ' x).1, (union_swap Γ Γ' x).2, (union_swap Γ Γ' y).1,
      (union_swap Γ Γ' y).2]
    exact h.meet x.swap y.swap
  · simp only [Function.comp_apply, hrev] at hn hp hq ⊢
    have := h.outside j.rev q hp hn hq.symm
    cases left <;> simpa using this

end IsCycleStep

end GlFoam
