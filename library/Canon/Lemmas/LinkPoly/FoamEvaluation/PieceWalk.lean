/-
Steps round closed walks along the pieces of a drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepData
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWeb

/-!
# Walks along the pieces

A closed walk that uses no piece twice passes each point once.  Two webs on the pieces that differ
by a multiple of it differ by a cycle step, if at every corner of the walk the other pieces lie
outside.

* `GlFoam.TurnsLeft.rotate`: the order of three directions is cyclic.
* `GlFoam.DrawnDiagram.walkFlow`, `GlFoam.DrawnDiagram.IsClearCorner`: walks along pieces.
* `GlFoam.DrawnDiagram.isThinning_walk`, `GlFoam.DrawnDiagram.isCycleStep_walk`: the step.
-/

namespace GlFoam

/-- Three vectors met in a cyclic order are met in the rotated one. -/
theorem TurnsLeft.rotate {a b c : ℝ × ℝ} (h : TurnsLeft a b c) : TurnsLeft b c a := by
  rcases h with h | h | h
  exacts [.inr (.inr h), .inl h, .inr (.inl h)]

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- Where a step along a piece starts: at its tail if it follows the piece, at its head if not. -/
noncomputable def stepStart (s : D.Piece × Bool) : ℝ × ℝ :=
  bif s.2 then D.pieceTail s.1 else D.pieceHead s.1

/-- Where a step along a piece ends. -/
noncomputable def stepEnd (s : D.Piece × Bool) : ℝ × ℝ :=
  bif s.2 then D.pieceHead s.1 else D.pieceTail s.1

/-- A step joins the ends of its piece. -/
theorem stepEnds (s : D.Piece × Bool) :
    s(D.stepStart s, D.stepEnd s) = s(D.pieceTail s.1, D.pieceHead s.1) := by
  obtain ⟨x, b⟩ := s
  cases b
  · exact Sym2.eq_swap
  · rfl

/-- A step moves. -/
theorem stepStart_ne_stepEnd (s : D.Piece × Bool) : D.stepStart s ≠ D.stepEnd s := by
  obtain ⟨x, b⟩ := s
  cases b
  · exact (D.pieceTail_ne_pieceHead x).symm
  · exact D.pieceTail_ne_pieceHead x

/-- The corner between the steps `s` and `s'` of a walk that bounds on its left if `left` is true
and on its right otherwise: `s'` starts where `s` ends, and any other piece in `S` there is on
the outer side. -/
def IsClearCorner (S : D.Piece → Prop) (left : Bool) (s s' : D.Piece × Bool) : Prop :=
  D.stepEnd s = D.stepStart s' ∧ ∀ z, S z → ∀ q,
    s(D.pieceTail z, D.pieceHead z) = s(D.stepStart s', q) → z ≠ s.1 → z ≠ s'.1 →
      if left then TurnsLeft (D.stepEnd s' - D.stepStart s') (D.stepStart s - D.stepStart s')
        (q - D.stepStart s')
      else TurnsLeft (D.stepStart s - D.stepStart s') (D.stepEnd s' - D.stepStart s')
        (q - D.stepStart s')

/-- A step read backwards starts at its end. -/
theorem stepStart_not {D : DrawnDiagram} (s : D.Piece × Bool) :
    D.stepStart (s.1, !s.2) = D.stepEnd s :=
  Bool.cond_not s.2 _ _

/-- A step read backwards ends at its start. -/
theorem stepEnd_not {D : DrawnDiagram} (s : D.Piece × Bool) :
    D.stepEnd (s.1, !s.2) = D.stepStart s :=
  Bool.cond_not s.2 _ _

/-- A corner read backwards bounds on the other side. -/
theorem IsClearCorner.reverse {D : DrawnDiagram} {S : D.Piece → Prop} {left : Bool}
    {s s' : D.Piece × Bool} (h : D.IsClearCorner S left s s') :
    D.IsClearCorner S (!left) (s'.1, !s'.2) (s.1, !s.2) := by
  refine ⟨by rw [stepEnd_not, stepStart_not, h.1], fun z hz q hq h₁ h₂ => ?_⟩
  rw [stepStart_not, h.1] at hq ⊢
  rw [stepEnd_not, stepStart_not]
  have := h.2 z hz q hq h₂ h₁
  cases left <;> exact this

open Classical in
/-- At most three pieces that can be present meet at a point. -/
theorem card_piecesAt_le {s : Finset D.Piece} {p : ℝ × ℝ} (hv : ∀ x ∈ s, D.IsValidPiece x)
    (hp : ∀ x ∈ s, D.pieceTail x = p ∨ D.pieceHead x = p) : s.card ≤ 3 := by
  let other : D.Piece → ℝ × ℝ := fun x =>
    if D.pieceTail x = p then D.pieceHead x else D.pieceTail x
  have hend : ∀ x ∈ s, s(D.pieceTail x, D.pieceHead x) = s(p, other x) := by
    intro x hx
    simp only [other]
    split_ifs with h
    · rw [h]
    · rw [(hp x hx).resolve_left h, Sym2.eq_swap]
  have hinj : Set.InjOn other s := fun x hx y hy e =>
    D.piece_eq_of_ends (hv x hx) (hv y hy) ((hend x hx).trans (by rw [e]; exact (hend y hy).symm))
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  refine le_trans (Set.ncard_le_ncard ?_ ?_) (D.ncard_neighbours_le p)
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact ⟨x, fun e he => hv x hx e he, Sym2.eq_iff.1 (hend x hx)⟩
  · refine ((Set.finite_range D.pieceHead).union (Set.finite_range D.pieceTail)).subset ?_
    rintro q ⟨a, -, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
    exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]

/-- The flow along a piece of the steps of a walk. -/
def walkFlow {n : ℕ} (w : Fin n → D.Piece × Bool) (x : D.Piece) : ℤ :=
  ∑ j, if (w j).1 = x then (bif (w j).2 then 1 else -1) else 0

variable {n : ℕ} {w : Fin n → D.Piece × Bool}

/-- A piece used once carries one unit in the sense of its step. -/
theorem walkFlow_apply (hinj : Function.Injective fun j => (w j).1) (j : Fin n) :
    D.walkFlow w (w j).1 = bif (w j).2 then 1 else -1 := by
  rw [walkFlow, Finset.sum_eq_single j (fun i _ hi => if_neg fun e => hi (hinj e)) (by simp),
    if_pos rfl]

/-- A piece off the walk carries nothing. -/
theorem walkFlow_of_notMem {x : D.Piece} (hx : ∀ j, (w j).1 ≠ x) : D.walkFlow w x = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (hx j)

open Classical in
/-- A sum over pieces against the flow of a walk is a sum over its steps. -/
theorem sum_walkFlow (F : D.Piece → ℤ) :
    ∑ x, D.walkFlow w x * F x = ∑ j, (bif (w j).2 then 1 else -1) * F (w j).1 := by
  simp only [walkFlow, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [ite_mul]

variable [NeZero n]

open Classical in
/-- A multiple of a closed walk added to thicknesses on the pieces of a resolution gives such
thicknesses again, if the sums are natural numbers and zero off the resolution. -/
theorem isThinning_walk {r r' : D.State} {g g' : D.Piece → ℕ} (hg : D.IsThinning r g) {m : ℤ}
    (hclosed : ∀ j, D.stepEnd (w j) = D.stepStart (w (j + 1)))
    (hflow : ∀ x, (g' x : ℤ) = g x + m * D.walkFlow w x)
    (hvanish : ∀ x, D.pieceThickness r' x = 0 → g' x = 0) : D.IsThinning r' g' := by
  refine ⟨hvanish, fun p => ?_⟩
  simp only [hflow, add_mul, Finset.sum_add_distrib, hg.flow p, zero_add, mul_assoc,
    ← Finset.mul_sum]
  rw [D.sum_walkFlow]
  have e : ∀ j, (bif (w j).2 then (1 : ℤ) else -1) *
      ((if D.pieceHead (w j).1 = p then 1 else 0) - if D.pieceTail (w j).1 = p then 1 else 0) =
        (if D.stepStart (w (j + 1)) = p then 1 else 0) -
          if D.stepStart (w j) = p then 1 else 0 := by
    intro j
    rw [← hclosed]
    unfold stepStart stepEnd
    cases (w j).2 <;> simp
  simp only [e, Finset.sum_sub_distrib]
  rw [mul_eq_zero, sub_eq_zero]
  exact .inr (Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
    (fun j => if D.stepStart (w (j + 1)) = p then 1 else 0)
    (fun j => if D.stepStart (w j) = p then 1 else 0) fun _ => rfl)

variable (hv : ∀ j, D.IsValidPiece (w j).1) (hinj : Function.Injective fun j => (w j).1)
  (hclosed : ∀ j, D.stepEnd (w j) = D.stepStart (w (j + 1)))

include hv hinj hclosed

/-- A closed walk that uses no piece twice has three or more steps. -/
theorem three_le_walk : 3 ≤ n := by
  by_contra hn
  have := NeZero.pos n
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · exact D.stepStart_ne_stepEnd (w 0) (hclosed 0).symm
  · refine absurd (hinj (a₁ := 0) (a₂ := 1) (D.piece_eq_of_ends (hv 0) (hv 1) ?_)) Fin.zero_ne_one
    rw [← D.stepEnds, ← D.stepEnds, hclosed 0, show (0 : Fin 2) + 1 = 1 from rfl,
      hclosed 1, show (1 : Fin 2) + 1 = 0 from rfl, Sym2.eq_swap]

/-- It passes each point once, as only three pieces meet at a point. -/
theorem walk_start_injective : Function.Injective fun j => D.stepStart (w j) := by
  classical
  intro i j hij
  by_contra hne
  have hpred : ∀ k : Fin n, D.stepEnd (w (k - 1)) = D.stepStart (w k) := fun k => by
    rw [hclosed, sub_add_cancel]
  have hadj : ∀ a b : Fin n, D.stepStart (w a) = D.stepStart (w b) → a - 1 ≠ b := by
    rintro a b hab rfl
    exact D.stepStart_ne_stepEnd (w (a - 1)) (hab.symm.trans (hpred a).symm)
  have h₁ : ∀ a : Fin n, a - 1 ≠ a := fun a => hadj a a rfl
  have h4 : ({i - 1, i, j - 1, j} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (h₁ j)]
    · simp [hne, (hadj j i hij.symm).symm]
    · simp [h₁ i, hadj i j hij, sub_left_inj, hne]
  have := D.card_piecesAt_le (s := ({i - 1, i, j - 1, j} : Finset (Fin n)).image fun k => (w k).1)
    (p := D.stepStart (w i)) (fun x hx => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ hinj, h4] at this
    omega
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact hv k
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have key : D.stepStart (w k) = D.stepStart (w i) ∨ D.stepEnd (w k) = D.stepStart (w i) := by
      rcases hk with rfl | rfl | rfl | rfl
      exacts [.inr (hpred i), .inl rfl, .inr ((hpred j).trans hij.symm), .inl hij.symm]
    unfold stepStart stepEnd at key
    revert key
    cases (w k).2
    exacts [fun key => key.symm, id]

omit hv hinj hclosed

variable {r r' : D.State} {g g' : D.Piece → ℕ} {S : D.Piece → Prop} {left : Bool} {m : ℕ}

open Classical in
/-- Two webs on pieces that differ by a multiple of a closed walk differ by a cycle step round
it, when the other pieces at its corners are on the outer side. -/
theorem isCycleStep_walk (hg : D.IsThinning r g) (hg' : D.IsThinning r' g')
    (hS : ∀ x, g x ≠ 0 ∨ g' x ≠ 0 → S x) (hvalid : ∀ x, S x → D.IsValidPiece x) (hm : 0 < m)
    (hw : ∀ j, S (w j).1) (hinj : Function.Injective fun j => (w j).1)
    (hflow : ∀ x, (g' x : ℤ) = g x + m * D.walkFlow w x)
    (hcorner : ∀ j, D.IsClearCorner S left (w j) (w (j + 1))) :
    IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') m (fun j => D.stepStart (w j)) left := by
  have hv := fun j => hvalid _ (hw j)
  have hclosed := fun j => (hcorner j).1
  have hsrc : ∀ x, ∃ z, S z ∧ unionTail (D.pieceWeb hg) (D.pieceWeb hg') x = D.pieceTail z ∧
      unionHead (D.pieceWeb hg) (D.pieceWeb hg') x = D.pieceHead z := by
    rintro (e | e)
    exacts [⟨_, hS _ (.inl (thickness_supportAt e)), rfl, rfl⟩,
      ⟨_, hS _ (.inr (thickness_supportAt e)), rfl, rfl⟩]
  refine ⟨hm, D.three_le_walk hv hinj hclosed, D.walk_start_injective hv hinj hclosed,
    fun p q => ?_, fun x y => ?_, fun j q h₁ h₂ hq => ?_, ncard_union_pieceWeb_le hg hg'⟩
  · rw [netFlow_pieceWeb, netFlow_pieceWeb]
    simp only [hflow, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [D.sum_walkFlow, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hclosed j]
    unfold stepStart stepEnd
    cases (w j).2 <;> simp [and_comm]
  · obtain ⟨a, ha, hat, hah⟩ := hsrc x
    obtain ⟨b, hb, hbt, hbh⟩ := hsrc y
    rw [hat, hah, hbt, hbh]
    by_cases hab : a = b
    · exact .inl (by subst hab; rfl)
    · exact .inr (D.piece_meet_of_isPlain hab (hvalid a ha) (hvalid b hb))
  · obtain ⟨x, hx⟩ := exists_union_of_joins hq
    obtain ⟨z, hz, hzt, hzh⟩ := hsrc x
    rw [hzt, hzh, Set.pair_eq_pair_iff] at hx
    have hzq : s(D.pieceTail z, D.pieceHead z) = s(D.stepStart (w j), q) := Sym2.eq_iff.2 hx
    have hprev := hcorner (j - 1)
    rw [sub_add_cancel] at hprev
    have hne₁ : z ≠ (w (j - 1)).1 := by
      rintro rfl
      rw [← D.stepEnds, hprev.1, Sym2.eq_swap] at hzq
      exact h₂ (Sym2.congr_right.1 hzq.symm)
    have hne₂ : z ≠ (w j).1 := by
      rintro rfl
      rw [← D.stepEnds, hclosed j] at hzq
      exact h₁ (Sym2.congr_right.1 hzq.symm)
    have := hprev.2 z hz q hzq hne₁ hne₂
    rwa [hclosed j] at this

end DrawnDiagram

end GlFoam
