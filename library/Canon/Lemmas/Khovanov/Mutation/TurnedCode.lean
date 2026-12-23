/-
The turned code of a mutation in a disc: its smoothings, its colouring, and the inverse turn.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnRelations

/-!
# The code with the disc turned

Smoothings and circles of the turned code are read on the darts of the first one, the turned code
has a colouring that agrees with the first one outside, and the inverse turn is again a turn of
the same kind.  So the relations between the arrows of the two codes correspond in both
directions.

* `Diagram.PD.DiscMutation.smooth_dart`: the smoothings correspond.
* `Diagram.PD.DiscMutation.symm`: the inverse turn.
* `Diagram.PD.DiscMutation.sum_dartDiff_turn_iff`: the relations correspond.
-/

namespace Diagram

namespace PD

open KhovanovOdd

variable {D D' : PD}

/-- The state of a colouring, read at any dart of a crossing. -/
theorem checkerState_eq_apply {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) :
    D.checkerState χ d.1 = (D.isOver d != χ d) := by
  obtain ⟨c, j⟩ := d
  have four : ∀ u : ZMod 4, u = 0 ∨ u = 0 + 1 ∨ u = 0 + 1 + 1 ∨ u = 0 + 1 + 1 + 1 := by decide
  have hr : ∀ u, χ (c, u + 1) = !χ (c, u) := fun u => colour_rot h1 h2 (c, u)
  unfold checkerState
  rcases four j with rfl | rfl | rfl | rfl <;> simp only [hr, D.isOver_rot] <;>
    cases D.isOver (c, 0) <;> cases χ (c, 0) <;> rfl

namespace DiscMutation

variable (M : DiscMutation D D')

/-- The permutation of the four points is an involution. -/
theorem perm_perm (k : ZMod 4) : M.perm (M.perm k) = k := by
  rcases M.axis with ⟨-, e⟩ | ⟨-, e | e⟩ <;> rw [e] <;> revert k <;> decide

/-- The turn carries the opposite dart to the opposite dart. -/
theorem dart_opp (d : D.Dart) : M.dart (D.opp d) = D'.opp (M.dart d) := by
  have e : D.opp d = D.rot (D.rot d) :=
    Prod.ext rfl (show d.2 + 2 = d.2 + 1 + 1 by rw [add_assoc]; rfl)
  rw [e, M.dart_rot, M.dart_rot]
  show (if M.inside d.1 && M.reverses then _ else _) = _
  cases M.inside d.1 && M.reverses
  · exact Prod.ext rfl (show (M.dart d).2 + 1 + 1 = (M.dart d).2 + 2 by rw [add_assoc]; rfl)
  · exact Prod.ext rfl (show (M.dart d).2 - 1 - 1 = (M.dart d).2 + 2 by
      rw [sub_sub, sub_eq_add_neg]; congr 1)

/-- The turn carries the dart before to the dart before, or after where it reverses. -/
theorem dart_sub_one (c : D.Crossing) (j : ZMod 4) :
    M.dart (c, j - 1) = if M.inside c && M.reverses then D'.rot (M.dart (c, j))
      else ((M.dart (c, j)).1, (M.dart (c, j)).2 - 1) := by
  have e := M.dart_rot ((c, j - 1) : D.Dart)
  rw [show D.rot (c, j - 1) = (c, j) from Prod.ext rfl (sub_add_cancel _ _)] at e
  change M.dart (c, j) = if M.inside c && M.reverses then _ else _ at e
  cases hb : M.inside c && M.reverses <;> rw [hb] at e <;> rw [e] <;>
    exact Prod.ext rfl (by simp [PD.rot])

/-- **The smoothings correspond.** -/
theorem smooth_dart (s : D.State) (d : D.Dart) :
    D'.smooth (M.state s) (M.dart d) = M.dart (D.smooth s d) := by
  unfold PD.smooth
  obtain ⟨c, j⟩ := d
  rw [M.isOver_dart, M.dart_fst, M.state_apply]
  have hrot := M.dart_rot (c, j)
  simp only [PD.rot] at hrot
  have hsub := M.dart_sub_one c j
  simp only [PD.rot] at hsub
  simp only at hrot hsub ⊢
  cases hb : M.inside c && M.reverses
  · rw [hb] at hrot hsub
    simp only [Bool.bne_false] at *
    split_ifs with h
    · rw [hrot, if_neg (by simp), M.dart_fst]
    · rw [hsub, if_neg (by simp), M.dart_fst]
  · rw [hb] at hrot hsub
    by_cases h : D.isOver (c, j) = s c
    · rw [if_pos h, if_neg (by rw [h]; cases s c <;> decide), hrot, if_pos rfl, M.dart_fst]
    · rw [if_neg h, if_pos (by rw [Bool.eq_not.2 h]; cases s c <;> decide), hsub, if_pos rfl,
        M.dart_fst]

/-- Functions on the circles of the turned code, read on the darts, are constant on cut circles. -/
theorem isCutConst_dart {s : D.State} {f : D'.Dart → ℤ}
    (hf : IsCircleConst D' (M.state s) f) : M.IsCutConst s fun d => f (M.dart d) := by
  have hle : M.cutSetoid s ≤ Setoid.ker fun d => f (M.dart d) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show f (M.dart x) = f (M.dart (M.cutEdge x))
      rw [cutEdge]
      split_ifs with h
      · rw [← M.edge_dart x h]
        exact hf _ _ (D'.dartCircle_edge _ _).symm
      · rfl
    · show f (M.dart x) = f (M.dart (D.smooth s x))
      rw [← M.smooth_dart]
      exact hf _ _ (D'.dartCircle_smooth _ _).symm
  exact fun x y h => hle h

/-- They agree at the inner end at a point and the outer end at its image. -/
theorem apply_dart_innerEnd {s : D.State} {f : D'.Dart → ℤ}
    (hf : IsCircleConst D' (M.state s) f) (k : ZMod 4) :
    f (M.dart (M.innerEnd k)) = f (M.dart (M.outerEnd (M.perm k))) := by
  rw [← M.edge_dart_innerEnd]
  exact hf _ _ (D'.dartCircle_edge _ _).symm

/-- The index in the turned code of a dart of the first one. -/
def turnIndex (i : D.Crossing → ZMod 4) (c' : D'.Crossing) : ZMod 4 :=
  (M.dart (M.crossing.symm c', i (M.crossing.symm c'))).2

/-- The image of a dart at the index. -/
theorem dart_index (i : D.Crossing → ZMod 4) (c : D.Crossing) :
    M.dart (c, i c) = (M.crossing c, M.turnIndex i (M.crossing c)) := by
  rw [turnIndex, M.crossing.symm_apply_apply]
  exact Prod.ext (M.dart_fst _) rfl

/-- The colouring of the turned code. -/
def turnColour (χ : D.Dart → Bool) (d' : D'.Dart) : Bool :=
  χ (M.dart.symm d') != (M.inside (M.dart.symm d').1 && M.reverses)

/-- The colouring of the turned code on a corresponding dart. -/
theorem turnColour_dart (χ : D.Dart → Bool) (d : D.Dart) :
    M.turnColour χ (M.dart d) = (χ d != (M.inside d.1 && M.reverses)) := by
  rw [turnColour, M.dart.symm_apply_apply]

section Colour

variable {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
  (h2 : ∀ d, χ (D.edge d) = !χ d) (h3 : ∀ k, χ (M.outerEnd k) = χ (M.innerEnd (k + 1)))

include h2 h3 in
/-- The colours of the inner ends alternate. -/
theorem colour_innerEnd_eq (k : ZMod 4) :
    χ (M.innerEnd k) = (χ (M.innerEnd 0) != decide (k = 1 ∨ k = 3)) := by
  have h := M.colour_innerEnd h2 h3
  have four : ∀ u : ZMod 4, u = 0 ∨ u = 0 + 1 ∨ u = 0 + 1 + 1 ∨ u = 0 + 1 + 1 + 1 := by decide
  rcases four k with rfl | rfl | rfl | rfl
  · rw [decide_eq_false (by decide)]
    cases χ (M.innerEnd 0) <;> rfl
  · rw [h, decide_eq_true (by decide)]
    cases χ (M.innerEnd 0) <;> rfl
  · rw [h, h, decide_eq_false (by decide)]
    cases χ (M.innerEnd 0) <;> rfl
  · rw [h, h, h, decide_eq_true (by decide)]
    cases χ (M.innerEnd 0) <;> rfl

include h2 h3 in
/-- The colouring of the turned code changes at the two ends of every arc. -/
theorem turnColour_edge (d' : D'.Dart) :
    M.turnColour χ (D'.edge d') = !M.turnColour χ d' := by
  obtain ⟨d, rfl⟩ := M.dart.surjective d'
  have hperm : ∀ k, (χ (M.innerEnd k) != χ (M.innerEnd (M.perm k))) = M.reverses := by
    intro k
    rw [M.colour_innerEnd_eq h2 h3 k, M.colour_innerEnd_eq h2 h3 (M.perm k)]
    have key : ∀ (b : Bool) (u : ZMod 4), ((b != decide (u = 1 ∨ u = 3)) !=
        (b != decide (u + 2 = 1 ∨ u + 2 = 3))) = false ∧
      ((b != decide (u = 1 ∨ u = 3)) != (b != decide (1 - u = 1 ∨ 1 - u = 3))) = true ∧
      ((b != decide (u = 1 ∨ u = 3)) != (b != decide (3 - u = 1 ∨ 3 - u = 3))) = true := by decide
    rcases M.axis with ⟨e, e'⟩ | ⟨e, e' | e'⟩ <;> rw [e, e']
    · exact (key _ k).1
    · exact (key _ k).2.1
    · exact (key _ k).2.2
  have hcross : ∀ k, M.turnColour χ (M.dart (M.outerEnd (M.perm k))) =
      !M.turnColour χ (M.dart (M.innerEnd k)) := by
    intro k
    rw [turnColour_dart, turnColour_dart, M.inside_innerEnd, M.inside_outerEnd,
      ← M.edge_innerEnd, h2, ← hperm k]
    cases χ (M.innerEnd k) <;> cases χ (M.innerEnd (M.perm k)) <;> rfl
  by_cases h : M.inside (D.edge d).1 = M.inside d.1
  · rw [M.edge_dart d h, turnColour_dart, turnColour_dart, h, h2]
    cases χ d <;> cases M.inside d.1 && M.reverses <;> rfl
  · obtain ⟨k, rfl | rfl⟩ := M.edge_crossing d h
    · rw [M.edge_dart_innerEnd]
      exact hcross k
    · have e := M.edge_dart_innerEnd (M.perm k)
      rw [M.perm_perm] at e
      rw [← e, D'.edge_edge]
      have e' := hcross (M.perm k)
      rw [M.perm_perm] at e'
      rw [e, e', Bool.not_not]

include h1 h2 h3 in
/-- The colouring of the turned code is constant around faces. -/
theorem turnColour_face (d' : D'.Dart) :
    M.turnColour χ (D'.rot (D'.edge d')) = M.turnColour χ d' := by
  have hrot : ∀ x : D'.Dart, M.turnColour χ (D'.rot x) = !M.turnColour χ x := by
    intro x
    obtain ⟨d, rfl⟩ := M.dart.surjective x
    obtain ⟨c, j⟩ := d
    have e := M.dart_rot (c, j)
    have e' := M.dart_sub_one c j
    have hs : χ (c, j - 1) = !χ (c, j) := by
      have := colour_rot h1 h2 ((c, j - 1) : D.Dart)
      rw [show D.rot (c, j - 1) = (c, j) from Prod.ext rfl (sub_add_cancel _ _)] at this
      rw [this, Bool.not_not]
    simp only at e e'
    cases hb : M.inside c && M.reverses <;>
      simp only [hb, Bool.false_eq_true, if_false, if_true] at e e'
    · rw [← e, turnColour_dart, turnColour_dart, colour_rot h1 h2]
      simp only [PD.rot, hb]
      cases χ (c, j) <;> rfl
    · rw [← e', turnColour_dart, turnColour_dart, hs]
      simp only [hb]
      cases χ (c, j) <;> rfl
  rw [hrot, M.turnColour_edge h2 h3, Bool.not_not]

include h2 h3 in
/-- The colouring of the turned code agrees on the two sides of every segment of the circle. -/
theorem turnColour_outerEnd (k : ZMod 4) :
    M.turnColour χ (M.dart (M.outerEnd k)) =
      M.turnColour χ (M.dart (M.innerEnd (M.perm (k + 1)))) := by
  rw [turnColour_dart, turnColour_dart, M.inside_innerEnd, M.inside_outerEnd, h3 k,
    M.colour_innerEnd_eq h2 h3 (k + 1), M.colour_innerEnd_eq h2 h3 (M.perm (k + 1))]
  have key : ∀ (b : Bool) (u : ZMod 4),
      ((b != decide (u = 1 ∨ u = 3)) != false) =
        ((b != decide (u + 2 = 1 ∨ u + 2 = 3)) != false) ∧
      ((b != decide (u = 1 ∨ u = 3)) != false) =
        ((b != decide (1 - u = 1 ∨ 1 - u = 3)) != true) ∧
      ((b != decide (u = 1 ∨ u = 3)) != false) =
        ((b != decide (3 - u = 1 ∨ 3 - u = 3)) != true) := by decide
  rcases M.axis with ⟨e, e'⟩ | ⟨e, e' | e'⟩ <;> rw [e, e'] <;>
    simp only [Bool.false_and, Bool.true_and]
  · exact (key _ _).1
  · exact (key _ _).2.1
  · exact (key _ _).2.2

end Colour

/-- The inner end of a point and the outer end of its image lie in one piece of the turned
code. -/
theorem pieceSetoid_dart_innerEnd (k : ZMod 4) :
    D'.pieceSetoid (M.dart (M.innerEnd k)).1 (M.dart (M.outerEnd (M.perm k))).1 :=
  Relation.ReflTransGen.single ⟨(M.dart (M.innerEnd k)).2, by
    rw [show ((M.dart (M.innerEnd k)).1, (M.dart (M.innerEnd k)).2) = M.dart (M.innerEnd k) from
        rfl,
      M.edge_dart_innerEnd]⟩

/-- **The inverse turn.** -/
def symm : DiscMutation D' D where
  crossing := M.crossing.symm
  dart := M.dart.symm
  inside c := M.inside (M.crossing.symm c)
  innerEnd k := M.dart (M.innerEnd (M.perm k))
  outerEnd k := M.dart (M.outerEnd k)
  perm := M.perm
  reverses := M.reverses
  axis := M.axis
  dart_fst d := by
    obtain ⟨d, rfl⟩ := M.dart.surjective d
    rw [M.dart.symm_apply_apply, M.dart_fst, M.crossing.symm_apply_apply]
  dart_rot d := by
    obtain ⟨⟨c, j⟩, rfl⟩ := M.dart.surjective d
    simp only [M.dart.symm_apply_apply, M.dart_fst, M.crossing.symm_apply_apply]
    refine M.dart.injective ?_
    have e := M.dart_rot (c, j)
    have e' := M.dart_sub_one c j
    simp only at e e'
    cases hb : M.inside c && M.reverses <;>
      simp only [hb, Bool.false_eq_true, if_false, if_true] at e e' ⊢ <;>
      rw [M.dart.apply_symm_apply]
    · exact e.symm
    · exact e'.symm
  isOver_dart d := by
    obtain ⟨d, rfl⟩ := M.dart.surjective d
    rw [M.dart.symm_apply_apply, M.dart_fst, M.crossing.symm_apply_apply, M.isOver_dart]
    cases D.isOver d <;> cases M.inside d.1 && M.reverses <;> rfl
  innerEnd_injective j k h := by
    have e := congrArg M.perm (M.innerEnd_injective (M.dart.injective h))
    rwa [M.perm_perm, M.perm_perm] at e
  inside_innerEnd k := by rw [M.dart_fst, M.crossing.symm_apply_apply, M.inside_innerEnd]
  inside_outerEnd k := by rw [M.dart_fst, M.crossing.symm_apply_apply, M.inside_outerEnd]
  edge_innerEnd k := by rw [M.edge_dart_innerEnd, M.perm_perm]
  edge_crossing d h := by
    obtain ⟨d, rfl⟩ := M.dart.surjective d
    by_cases hd : M.inside (D.edge d).1 = M.inside d.1
    · rw [M.edge_dart d hd, M.dart_fst, M.dart_fst, M.crossing.symm_apply_apply,
        M.crossing.symm_apply_apply] at h
      exact absurd hd h
    · obtain ⟨k, rfl | rfl⟩ := M.edge_crossing d hd
      · exact ⟨M.perm k, Or.inl (by rw [M.perm_perm])⟩
      · exact ⟨k, Or.inr rfl⟩
  edge_dart_innerEnd k := by
    rw [M.dart.symm_apply_apply, M.dart.symm_apply_apply, M.edge_innerEnd]
  edge_dart d h := by
    obtain ⟨d, rfl⟩ := M.dart.surjective d
    by_cases hd : M.inside (D.edge d).1 = M.inside d.1
    · rw [M.edge_dart d hd, M.dart.symm_apply_apply, M.dart.symm_apply_apply]
    · exfalso
      obtain ⟨k, rfl | rfl⟩ := M.edge_crossing d hd
      · rw [M.edge_dart_innerEnd, M.dart_fst, M.dart_fst, M.crossing.symm_apply_apply,
          M.crossing.symm_apply_apply, M.inside_innerEnd, M.inside_outerEnd] at h
        exact absurd h (by decide)
      · have e := M.edge_dart_innerEnd (M.perm k)
        rw [M.perm_perm] at e
        rw [← e, D'.edge_edge, e, M.dart_fst, M.dart_fst, M.crossing.symm_apply_apply,
          M.crossing.symm_apply_apply, M.inside_innerEnd, M.inside_outerEnd] at h
        exact absurd h (by decide)
  exists_colouring := by
    obtain ⟨χ, h1, h2, h3⟩ := M.exists_colouring
    exact ⟨M.turnColour χ, M.turnColour_face h1 h2 h3, M.turnColour_edge h2 h3,
      M.turnColour_outerEnd h2 h3⟩
  sameFace k := (M.sameFace_dart k).imp id fun h h' => h
    (Setoid.trans' D'.pieceSetoid (Setoid.symm' _ (by
        simpa only [M.perm_perm] using M.pieceSetoid_dart_innerEnd (M.perm k)))
      (Setoid.trans' D'.pieceSetoid h' (by
        simpa only [M.perm_perm] using M.pieceSetoid_dart_innerEnd (M.perm (k + 1)))))
  sameFace_dart k := (M.sameFace k).imp
    (fun h => by rw [M.dart.symm_apply_apply, M.dart.symm_apply_apply, M.perm_perm]; exact h)
    fun h h' => h (by
      rw [M.dart.symm_apply_apply, M.dart.symm_apply_apply] at h'
      have adj : ∀ j, D.pieceSetoid (M.innerEnd j).1 (M.outerEnd j).1 := fun j =>
        Relation.ReflTransGen.single ⟨(M.innerEnd j).2, by
          rw [show ((M.innerEnd j).1, (M.innerEnd j).2) = M.innerEnd j from rfl, M.edge_innerEnd]⟩
      exact Setoid.trans' D.pieceSetoid (adj k)
        (Setoid.trans' D.pieceSetoid h' (Setoid.symm' _ (adj (k + 1)))))
  loops_eq := M.loops_eq.symm

section Relations

variable {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
  (h2 : ∀ d, χ (D.edge d) = !χ d) (h3 : ∀ k, χ (M.outerEnd k) = χ (M.innerEnd (k + 1)))

include h1 h2 h3 in
/-- A relation gives a relation in the turned code. -/
theorem sum_dartDiff_turn {s : D.State} {i : D.Crossing → ZMod 4} {x : D.Crossing → ℤ}
    (h : ∑ c, x c • dartDiff s c (i c) = 0) :
    ∑ c', (M.colourSign χ s (M.crossing.symm c') * x (M.crossing.symm c')) •
      dartDiff (M.state s) c' (M.turnIndex i c') = 0 := by
  rw [sum_smul_dartDiff_eq_zero_iff] at h ⊢
  intro f hf
  rw [← M.crossing.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    (M.sum_turn_eq_zero h1 h2 h3 h (M.isCutConst_dart hf) (M.apply_dart_innerEnd hf))
  have e := M.dart_index i c
  have e2 : M.dart (c, i c + 2) = (M.crossing c, M.turnIndex i (M.crossing c) + 2) :=
    (M.dart_opp (c, i c)).trans (by rw [e]; rfl)
  simp only [M.crossing.symm_apply_apply, ← e, ← e2]

include h1 h2 h3 in
/-- **The relations between the arrows correspond.** -/
theorem sum_dartDiff_turn_iff (s : D.State) (i : D.Crossing → ZMod 4) (x : D.Crossing → ℤ) :
    ∑ c, x c • dartDiff s c (i c) = 0 ↔
      ∑ c', (M.colourSign χ s (M.crossing.symm c') * x (M.crossing.symm c')) •
        dartDiff (M.state s) c' (M.turnIndex i c') = 0 := by
  refine ⟨M.sum_dartDiff_turn h1 h2 h3, fun h => ?_⟩
  have hχ : ∀ k, M.turnColour χ (M.dart (M.outerEnd k)) =
      M.turnColour χ (M.dart (M.innerEnd (M.perm (k + 1)))) := M.turnColour_outerEnd h2 h3
  have h' := M.symm.sum_dartDiff_turn (χ := M.turnColour χ) (M.turnColour_face h1 h2 h3)
    (M.turnColour_edge h2 h3) hχ h
  have hstate : M.symm.state (M.state s) = s := by
    funext c
    exact M.state_apply s c
  have hindex : M.symm.turnIndex (M.turnIndex i) = i := by
    funext c
    show (M.dart.symm (M.crossing.symm.symm c, M.turnIndex i (M.crossing.symm.symm c))).2 = i c
    rw [Equiv.symm_symm, ← M.dart_index, M.dart.symm_apply_apply]
  rw [hindex] at h'
  rw [sum_smul_dartDiff_eq_zero_iff] at h' ⊢
  intro f hf
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h' f (by rw [hstate]; exact hf))
  show x c * _ = (M.symm.colourSign (M.turnColour χ) (M.state s) (M.crossing.symm.symm c) *
    (M.colourSign χ s (M.crossing.symm (M.crossing.symm.symm c)) *
      x (M.crossing.symm (M.crossing.symm.symm c)))) * _
  rw [Equiv.symm_symm, M.crossing.symm_apply_apply]
  have hside : ∀ ψ : D.Dart → Bool, M.symm.sideSign (M.turnColour ψ) = M.sideSign ψ := by
    intro ψ
    show (if M.reverses = false then (-1 : ℤ) else
      if M.turnColour ψ (M.dart (M.outerEnd 1)) = decide (M.perm 0 = 1) then 1 else -1) = _
    rw [M.turnColour_dart, M.inside_outerEnd, Bool.false_and, Bool.bne_false]
    rfl
  have hopp : D'.oppColouring (M.turnColour χ) = M.turnColour (D.oppColouring χ) := by
    funext d
    simp only [oppColouring, turnColour]
    cases χ (M.dart.symm d) <;> cases M.inside (M.dart.symm d).1 && M.reverses <;> rfl
  have hchk : D'.checkerState (M.turnColour χ) (M.crossing c) = D.checkerState χ c := by
    rw [show M.crossing c = (M.dart (c, 0)).1 from (M.dart_fst (c, 0)).symm,
      checkerState_eq_apply (M.turnColour_face h1 h2 h3) (M.turnColour_edge h2 h3),
      checkerState, M.turnColour_dart, M.isOver_dart]
    cases D.isOver (c, 0) <;> cases χ (c, 0) <;> cases M.inside c && M.reverses <;> rfl
  have hc : M.symm.colourSign (M.turnColour χ) (M.state s) (M.crossing c) =
      M.colourSign χ s c := by
    show (if M.inside (M.crossing.symm (M.crossing c)) then _ else (1 : ℤ)) = _
    rw [M.crossing.symm_apply_apply, M.state_apply, hchk, hopp, hside, hside]
    rfl
  have hsq : M.colourSign χ s c * M.colourSign χ s c = 1 := by
    simp only [colourSign, sideSign]
    split_ifs <;> norm_num
  rw [hc, ← mul_assoc, hsq, one_mul]

end Relations

end DiscMutation

end PD

end Diagram
