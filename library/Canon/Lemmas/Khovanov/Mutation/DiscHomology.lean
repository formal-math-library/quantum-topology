/-
Odd Khovanov homology is unchanged by turning a disc of a diagram.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedCode
import Canon.Lemmas.Khovanov.Odd.ArrowKernel

/-!
# Mutation of codes keeps odd Khovanov homology

Bloom's theorem on diagrams: with arrows at the crossings of the turned code chosen by the colours
of the regions, the relations between the arrows are those of the first code in every state, and
the pieces correspond in number; so the two odd complexes are isomorphic.

* `Diagram.PD.DiscMutation.nonempty_piece_equiv`: the pieces.
* `Diagram.PD.DiscMutation.nonempty_homologyEquiv`: the homology, over every ring.
-/

namespace Diagram

namespace PD

open KhovanovOdd
open OddKhovanov hiding turnSign

universe u

variable {D D' : PD}

namespace DiscMutation

variable (M : DiscMutation D D')

/-- Crossings joined by arcs that do not cross the circle. -/
def sidePiece : Setoid D.Crossing :=
  Relation.EqvGen.setoid fun c c' => ∃ d : D.Dart, d.1 = c ∧ (M.cutEdge d).1 = c'

/-- Crossings joined off the circle lie on the same side. -/
theorem inside_eq_of_sidePiece {c c' : D.Crossing} (h : M.sidePiece c c') :
    M.inside c = M.inside c' := by
  have hle : M.sidePiece ≤ Setoid.ker M.inside := by
    refine Setoid.eqvGen_le ?_
    rintro _ _ ⟨d, rfl, rfl⟩
    show M.inside d.1 = M.inside (M.cutEdge d).1
    exact M.inside_eq_of_cutSetoid (s := fun _ => false) (Relation.EqvGen.rel _ _ (Or.inl rfl))
  exact hle h

/-- Darts on one cut circle are at crossings joined off the circle. -/
theorem sidePiece_of_cutSetoid {s : D.State} {x y : D.Dart} (h : M.cutSetoid s x y) :
    M.sidePiece x.1 y.1 := by
  have hle : M.cutSetoid s ≤ Setoid.comap Prod.fst M.sidePiece := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact Relation.EqvGen.rel _ _ ⟨x, rfl, rfl⟩
    · show M.sidePiece x.1 (D.smooth s x).1
      rw [D.smooth_fst]
  exact hle h

/-- The division of the four inner ends by the sides' pieces is kept by the turn. -/
theorem sidePiece_perm {j k : ZMod 4}
    (h : M.sidePiece (M.innerEnd j).1 (M.innerEnd k).1) :
    M.sidePiece (M.innerEnd (M.perm j)).1 (M.innerEnd (M.perm k)).1 := by
  obtain ⟨χ, h1, h2, h3⟩ := M.exists_colouring
  obtain ⟨m, hm, hmatch⟩ := M.exists_innerMatch h1 h2 h3 fun _ => false
  have hp : ∀ l, M.sidePiece (M.innerEnd l).1 (M.innerEnd (m l)).1 := fun l =>
    M.sidePiece_of_cutSetoid ((hmatch l (m l)).2 (Or.inr rfl))
  have hperm : M.perm = (fun k => k + 2) ∨ M.perm = (fun k => 1 - k) ∨
      M.perm = fun k => 3 - k := M.axis.elim (fun a => Or.inl a.2) fun a => Or.inr a.2
  by_cases hk : k = j ∨ k = m j
  · rcases hk with rfl | rfl
    · exact Setoid.refl' _ _
    · have e : M.perm (m j) = m (M.perm j) := by
        clear * - hperm hm
        revert j
        rcases hperm with e | e | e <;> rcases hm with e' | e' <;> rw [e, e'] <;>
          intro j <;> revert j <;> decide
      rw [e]
      exact hp _
  · have hall : ∀ l, M.sidePiece (M.innerEnd j).1 (M.innerEnd l).1 := by
      intro l
      have hl : (l = j ∨ l = m j) ∨ l = k ∨ l = m k := by
        clear * - hm hk
        revert hk
        revert j k l
        rcases hm with rfl | rfl <;> decide
      rcases hl with (rfl | rfl) | rfl | rfl
      · exact Setoid.refl' _ _
      · exact hp j
      · exact h
      · exact Setoid.trans' _ h (hp k)
    exact Setoid.trans' _ (Setoid.symm' _ (hall (M.perm j))) (hall (M.perm k))

open Classical in
/-- A crossing inside that is joined to an inner end, replaced by the inner end at the image
point; other crossings stay. -/
noncomputable def turnPiece (c : D.Crossing) : D.Crossing :=
  if h : ∃ k, M.sidePiece c (M.innerEnd k).1 then (M.innerEnd (M.perm h.choose)).1 else c

/-- At a crossing joined to an inner end. -/
theorem turnPiece_of_sidePiece {c : D.Crossing} {k : ZMod 4}
    (h : M.sidePiece c (M.innerEnd k).1) :
    M.sidePiece (M.turnPiece c) (M.innerEnd (M.perm k)).1 := by
  have he : ∃ k, M.sidePiece c (M.innerEnd k).1 := ⟨k, h⟩
  rw [turnPiece, dif_pos he]
  exact M.sidePiece_perm (Setoid.trans' _ (Setoid.symm' _ he.choose_spec) h)

/-- Pieces off the circle of the turned code. -/
theorem pieceSetoid_crossing_of_sidePiece {c c' : D.Crossing} (h : M.sidePiece c c') :
    D'.pieceSetoid (M.crossing c) (M.crossing c') := by
  have hle : M.sidePiece ≤ Setoid.comap M.crossing D'.pieceSetoid := by
    refine Setoid.eqvGen_le ?_
    rintro _ _ ⟨d, rfl, rfl⟩
    show D'.pieceSetoid (M.crossing d.1) (M.crossing (M.cutEdge d).1)
    rw [cutEdge]
    split_ifs with hd
    · refine Relation.ReflTransGen.single ⟨(M.dart d).2, ?_⟩
      rw [← M.dart_fst d, show ((M.dart d).1, (M.dart d).2) = M.dart d from rfl, M.edge_dart d hd,
        M.dart_fst]
    · exact Setoid.refl' _ _
  exact hle h

/-- Crossings of one piece go to one piece of the turned code. -/
theorem pieceSetoid_turnPiece {c c' : D.Crossing} (h : D.pieceSetoid c c') :
    D'.pieceSetoid (M.crossing (M.turnPiece c)) (M.crossing (M.turnPiece c')) := by
  induction h with
  | refl => exact Setoid.refl' _ _
  | @tail b b' _ hb ih =>
    refine Setoid.trans' _ ih ?_
    obtain ⟨i, rfl⟩ := hb
    by_cases hin : M.inside (D.edge (b, i)).1 = M.inside b
    · have hR : M.sidePiece b (D.edge (b, i)).1 :=
        Relation.EqvGen.rel _ _ ⟨(b, i), rfl, by
          rw [cutEdge,
            if_pos (show M.inside (D.edge (b, i)).1 = M.inside ((b, i) : D.Dart).1 from hin)]⟩
      by_cases he : ∃ k, M.sidePiece b (M.innerEnd k).1
      · obtain ⟨k, hk⟩ := he
        exact M.pieceSetoid_crossing_of_sidePiece (Setoid.trans' _ (M.turnPiece_of_sidePiece hk)
          (Setoid.symm' _ (M.turnPiece_of_sidePiece
            (Setoid.trans' _ (Setoid.symm' _ hR) hk))))
      · have he' : ¬∃ k, M.sidePiece (D.edge (b, i)).1 (M.innerEnd k).1 := fun ⟨k, hk⟩ =>
          he ⟨k, Setoid.trans' _ hR hk⟩
        rw [turnPiece, turnPiece, dif_neg he, dif_neg he']
        exact M.pieceSetoid_crossing_of_sidePiece hR
    · have houter : ∀ k, M.turnPiece (M.outerEnd k).1 = (M.outerEnd k).1 := fun k =>
        dif_neg fun ⟨j, hj⟩ => by
          have := M.inside_eq_of_sidePiece hj
          rw [M.inside_innerEnd, M.inside_outerEnd] at this
          exact absurd this (by decide)
      have hends : ∀ k, D'.pieceSetoid (M.crossing (M.turnPiece (M.innerEnd k).1))
          (M.crossing (M.turnPiece (M.outerEnd k).1)) := fun k => by
        rw [houter]
        refine Setoid.trans' _ (M.pieceSetoid_crossing_of_sidePiece
          (M.turnPiece_of_sidePiece (Setoid.refl' _ (M.innerEnd k).1))) ?_
        have e := M.pieceSetoid_dart_innerEnd (M.perm k)
        rwa [M.perm_perm, M.dart_fst, M.dart_fst] at e
      obtain ⟨k, hk | hk⟩ := M.edge_crossing (b, i) hin
      · rw [hk, show b = (M.innerEnd k).1 from congrArg Prod.fst hk, M.edge_innerEnd]
        exact hends k
      · rw [hk, show b = (M.outerEnd k).1 from congrArg Prod.fst hk, M.edge_outerEnd]
        exact Setoid.symm' _ (hends k)

include M in
/-- The pieces of the first code map onto those of the turned code. -/
theorem exists_surjective_pieces :
    ∃ f : Quotient D.pieceSetoid → Quotient D'.pieceSetoid, Function.Surjective f := by
  refine ⟨Quotient.map (fun c => M.crossing (M.turnPiece c))
    fun _ _ h => M.pieceSetoid_turnPiece h, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h c' =>
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    by_cases he : ∃ k, M.sidePiece c (M.innerEnd k).1
    · obtain ⟨k, hk⟩ := he
      refine ⟨Quotient.mk _ (M.innerEnd (M.perm k)).1, Quotient.sound ?_⟩
      have e := M.turnPiece_of_sidePiece (Setoid.refl' _ (M.innerEnd (M.perm k)).1)
      rw [M.perm_perm] at e
      exact M.pieceSetoid_crossing_of_sidePiece (Setoid.trans' _ e (Setoid.symm' _ hk))
    · refine ⟨Quotient.mk _ c, Quotient.sound ?_⟩
      show D'.pieceSetoid (M.crossing (M.turnPiece c)) _
      rw [turnPiece, dif_neg he]

include M in
/-- **The two codes have as many pieces.** -/
theorem nonempty_piece_equiv : Nonempty (Piece D ≃ Piece D') := by
  obtain ⟨f, hf⟩ := M.exists_surjective_pieces
  obtain ⟨g, hg⟩ := M.symm.exists_surjective_pieces
  have h : Nat.card (Quotient D.pieceSetoid) = Nat.card (Quotient D'.pieceSetoid) :=
    le_antisymm (Nat.card_le_card_of_surjective g hg) (Nat.card_le_card_of_surjective f hf)
  obtain ⟨e⟩ := Finite.card_eq.1 h
  exact ⟨Equiv.sumCongr e (finCongr M.loops_eq.symm)⟩

include M in
/-- **Some arrows of the turned code have the relations of the first one.** -/
theorem exists_arrows (a : Arrows D) :
    ∃ a' : Arrows D', ∀ s x, arrowSum a s x = 0 ↔
      arrowSum a' (M.state s) (x ∘ M.crossing.symm) = 0 := by
  obtain ⟨χ, h1, h2, h3⟩ := M.exists_colouring
  let i : D.Crossing → ZMod 4 := fun _ => 0
  choose η hη using fun c => exists_arrow_unit a c (i c)
  let base : Arrows D' := fun _ => false
  choose ξ hξ using fun c' => exists_arrow_unit base c' (M.turnIndex i c')
  let w : D.Crossing → ℤ := fun c => M.colourSign χ (fun _ => false) c
  let flip : Arrows D' := fun c' =>
    decide ((ξ c' : ℤ) ≠ w (M.crossing.symm c') * η (M.crossing.symm c'))
  refine ⟨flip, fun s x => ?_⟩
  have hflip : ∀ c', arrowVec flip (M.state s) c' =
      (if flip c' then (-1 : ℤ) else 1) • arrowVec base (M.state s) c' := by
    intro c'
    simp only [arrowVec, Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head, base]
    cases flip c'
    · simp
    · simp only [if_true, Bool.false_eq_true, if_false, neg_smul, one_smul, neg_sub]
  have hw1 : ∀ t c, M.colourSign χ t c = 1 ∨ M.colourSign χ t c = -1 := fun t c => by
    simp only [colourSign, sideSign]
    split_ifs <;> simp
  have hscalar : ∀ c, (if flip (M.crossing c) then (-1 : ℤ) else 1) *
      ((ξ (M.crossing c) * turnSign D' (M.crossing c) (M.turnIndex i (M.crossing c)) (s c) : ℤˣ) :
        ℤ) =
      M.colourSign χ s c * ((η c * turnSign D c (i c) (s c) : ℤˣ) : ℤ) := by
    intro c
    have hf : (if flip (M.crossing c) then (-1 : ℤ) else 1) * (ξ (M.crossing c) : ℤ) =
        w c * η c := by
      simp only [flip, M.crossing.symm_apply_apply, decide_eq_true_eq]
      rcases Int.units_eq_one_or (ξ (M.crossing c)) with e | e <;>
        rcases Int.units_eq_one_or (η c) with e' | e' <;>
        rcases hw1 (fun _ => false) c with e'' | e'' <;> simp [e, e', w, e'']
    have hs : M.colourSign χ s c =
        w c * if s c && (M.inside c && M.reverses) then -1 else 1 := by
      simp only [w, colourSign]
      cases M.inside c
      · simp
      · by_cases hr : M.reverses = false
        · simp [sideSign, hr]
        · rw [Bool.not_eq_false] at hr
          have hop : M.sideSign (D.oppColouring χ) = -M.sideSign χ := by
            simp only [sideSign, oppColouring, hr]
            rw [if_neg (by decide), if_neg (by decide)]
            exact (show ∀ u v : Bool,
                (if (!u) = v then (1 : ℤ) else -1) = -(if u = v then 1 else -1)
              by decide) _ _
          cases s c <;> cases D.checkerState χ c <;> simp [hop, hr]
    have ht : (turnSign D' (M.crossing c) (M.turnIndex i (M.crossing c)) (s c) : ℤ) =
        (if s c && (M.inside c && M.reverses) then -1 else 1) * turnSign D c (i c) (s c) := by
      rw [turnSign, turnSign, ← M.dart_index, M.isOver_dart]
      cases s c <;> cases D.isOver (c, i c) <;> cases M.inside c && M.reverses <;> rfl
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, hf, ht, hs]
    ring
  let y : D.Crossing → ℤ := fun c => x c * ((η c * turnSign D c (i c) (s c) : ℤˣ) : ℤ)
  have hl : arrowSum a s x = ∑ c, y c • dartDiff s c (i c) := by
    rw [arrowSum_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [hη, smul_smul]
  have hr : arrowSum flip (M.state s) (x ∘ M.crossing.symm) =
      ∑ c', (M.colourSign χ s (M.crossing.symm c') * y (M.crossing.symm c')) •
        dartDiff (M.state s) c' (M.turnIndex i c') := by
    rw [arrowSum_apply]
    refine Finset.sum_congr rfl fun c' _ => ?_
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    rw [hflip, hξ, M.state_apply, smul_smul, smul_smul]
    congr 1
    simp only [y, Function.comp_apply, M.crossing.symm_apply_apply]
    linear_combination (x c) * hscalar c
  rw [hl, hr]
  exact M.sum_dartDiff_turn_iff h1 h2 h3 s i y

include M in
/-- **Turning a disc keeps odd Khovanov homology**: two oriented codes that differ by a mutation
in a disc, with equal signs at corresponding crossings, have isomorphic odd Khovanov homology for
all arrows and anticommuting signs, over every ring. -/
theorem nonempty_homologyEquiv (R : Type u) [CommRing R] (o : D.Orientation)
    (o' : D'.Orientation) (hsign : ∀ c, D'.sign o' (M.crossing c) = D.sign o c)
    {a : Arrows D} {a' : Arrows D'} {ε : OddKhovanov.Edge D → ℤˣ}
    {ε' : OddKhovanov.Edge D' → ℤˣ} (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε')
    (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R] homology R D' o' a' ε' i j) := by
  obtain ⟨θ⟩ := M.nonempty_piece_equiv
  obtain ⟨a₀, ha₀⟩ := M.exists_arrows a
  exact nonempty_homologyEquiv_of_arrowKernel R M.crossing θ ha₀ o o' hsign hε hε' i j

end DiscMutation

end PD

end Diagram
