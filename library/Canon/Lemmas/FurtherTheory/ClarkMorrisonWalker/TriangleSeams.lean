/-
The surfaces with minimal seams of a third move are unique.
-/
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleSides
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.UniqueSeams
import Canon.Lemmas.Logic.QuickDecide

/-!
# The seams of a third move are unique

Let two pictures of the triangles before and after a third move join the same ends, or let one of
them have a circle and both join two of the ends.  On each strand of these pictures, glued at the
ends, any two marks differ in colour or direction.  So there is at most one surface with minimal
seams between these states, for all heights and directions and inside any diagram.

## Main results

* `FurtherTheory.eq_of_isSpanned_moveSide`
-/

noncomputable section

namespace FurtherTheory

open BarNatan _root_.ClarkMorrisonWalker _root_.ClarkMorrisonWalker.Triangle Sum
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleStart)
attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin
  QuickDecide.forallFunSucc QuickDecide.forallFunZero QuickDecide.forallSigma QuickDecide.forallSum

/-- The number of the strand of two pictures, glued at the ends, through an end: the lower end of an
arc that both have, or `7`. -/
def endNo (i i' : Bool) (u u' : Fin 3 → Bool) (q : Fin 6) : ℕ :=
  if (sideModel i u).pair q = (sideModel i' u').pair q then min q ((sideModel i u).pair q) else 7

theorem endNo_pair (i i' u u' q) :
    endNo i i' u u' ((sideModel i u).pair q) = endNo i i' u u' q := by
  unfold endNo
  rw [Smoothing.pair_pair]
  by_cases h : (sideModel i u).pair q = (sideModel i' u').pair q
  · rw [if_pos h, if_pos (by rw [h, Smoothing.pair_pair]), min_comm]
  · rw [if_neg h, if_neg fun h' => h ?_]
    rw [← Smoothing.pair_pair (sideModel i' u') ((sideModel i u).pair q), ← h']

/-- An end of the disk on the strand through a point, if the strand is no circle. -/
def strandEnd (i : Bool) (u : Fin 3 → Bool) : ArcEnd (Fin 3) (fun _ => 4) 6 → Option (Fin 6) :=
  Sum.elim some fun y => leadsTo i u 7 (inr y)

/-- The number of the strand through a point of the first picture, `6` for a circle. -/
def strandNo (i i' : Bool) (u u' : Fin 3 → Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) : ℕ :=
  (strandEnd i u x).elim 6 (endNo i i' u u')

/-- The two ends of a strand give it the same number. -/
theorem strandNo_eq_of_map (i i' u u') {x y : ArcEnd (Fin 3) (fun _ => 4) 6}
    (h : strandEnd i u y = (strandEnd i u x).map (sideModel i u).pair) :
    strandNo i i' u u' y = strandNo i i' u u' x := by
  unfold strandNo
  rw [h]
  cases strandEnd i u x
  exacts [rfl, endNo_pair ..]

theorem strandNo_pair (i i' u u' x) :
    strandNo i i' u u' ((sideArcs i).pair x) = strandNo i i' u u' x := by
  have h : ∀ i u x, strandEnd i u ((sideArcs i).pair x) = strandEnd i u x ∨
      strandEnd i u ((sideArcs i).pair x) = (strandEnd i u x).map (sideModel i u).pair := by
    decide +kernel
  exact (h i u x).elim (fun h => congrArg (Option.elim · 6 _) h) (strandNo_eq_of_map i i' u u')

theorem strandNo_turn (i i' u u' k p) :
    strandNo i i' u u' (inr ⟨k, turn (u k) p⟩) = strandNo i i' u u' (inr ⟨k, p⟩) := by
  have h : ∀ i u k p p', turn (u k) p = p' →
      strandEnd i u (inr ⟨k, p'⟩) = (strandEnd i u (inr ⟨k, p⟩)).map (sideModel i u).pair := by
    decide +kernel
  exact strandNo_eq_of_map i i' u u' (h i u k p _ rfl)

theorem endNo_comm (i i' u u' q) : endNo i i' u u' q = endNo i' i u' u q := by
  unfold endNo
  split_ifs with h₁ h₂ h₂
  exacts [by rw [h₁], absurd h₁.symm h₂, absurd h₂.symm h₁, rfl]

/-- A dart of a crossing on an arc to the boundary of the disk, and the end to which it leads. -/
def outerDart (i : Bool) (k : Fin 3) : Fin 4 × Fin 6 :=
  cond i (![(0, 0), (1, 2), (2, 4)] k) (![(2, 3), (0, 0), (0, 1)] k)

theorem pair_outerDart : ∀ i k,
    (sideArcs i).pair (inr ⟨k, (outerDart i k).1⟩) = inl (outerDart i k).2 := by
  decide +kernel

/-- The colour of a crossing, up to that of the end `0`. -/
def sideColour (i a b c : Bool) (k : Fin 3) : Bool :=
  (!decide ((outerDart i k).2.val % 2 = 1)) ^^
    (triangleStart a b c (inr ⟨k, (outerDart i k).1⟩) ^^
      !triangleStart a b c (inr ⟨k, (outerDart i k).1 + 1⟩))

/-- Two marks of the states, named by side, crossing and kind, on one strand differ in colour or
direction. -/
def SideMarksDiffer (i i' : Bool) (u u' : Fin 3 → Bool) (a b c : Bool) : Prop :=
  ∀ (z z' : Bool) (k k' : Fin 3) (t t' : Bool), (z, k, t) ≠ (z', k', t') →
    isAgainst a b c (cond z u' u) k = true → isAgainst a b c (cond z' u' u) k' = true →
    (t ^^ z) = (t' ^^ z') →
    sideColour (cond z i' i) a b c k = sideColour (cond z' i' i) a b c k' →
    ∀ p p' : Fin 4, triangleStart a b c (inr ⟨k, p⟩) = !t →
      triangleStart a b c (inr ⟨k', p'⟩) = !t' →
      strandNo (cond z i' i) (cond z i i') (cond z u' u) (cond z u u') (inr ⟨k, p⟩) ≠
        strandNo (cond z' i' i) (cond z' i i') (cond z' u' u) (cond z' u u') (inr ⟨k', p'⟩)

theorem SideMarksDiffer.symm {i i' u u' a b c} (h : SideMarksDiffer i i' u u' a b c) :
    SideMarksDiffer i' i u' u a b c := by
  intro z z' k k' t t' hne hk hk' ht
  have := h (!z) (!z') k k' t t' fun e => hne (by simpa using e)
  cases z <;> cases z' <;> exact this hk hk' (by simpa using ht)

/-- A dart of a crossing that is smoothed against the directions has its number and its direction in
common with the dart `0` or `2`. -/
theorem exists_strandNo_eq {a b c u k} (h : isAgainst a b c u k = true) (p : Fin 4) :
    ∃ s : Bool, triangleStart a b c (inr ⟨k, cond s 2 0⟩) = triangleStart a b c (inr ⟨k, p⟩) ∧
      ∀ i i' u', strandNo i i' u u' (inr ⟨k, cond s 2 0⟩) = strandNo i i' u u' (inr ⟨k, p⟩) := by
  have key : ∀ a b c (w : Bool) (k : Fin 3) (p : Fin 4), isAgainst a b c (fun _ => w) k = true →
      ∃ s : Bool, triangleStart a b c (inr ⟨k, cond s 2 0⟩) = triangleStart a b c (inr ⟨k, p⟩) ∧
        (cond s 2 0 = p ∨ cond s 2 0 = turn w p) := by
    decide +kernel
  obtain ⟨s, hs, h | h⟩ := key a b c (u k) k p h
  exacts [⟨s, hs, fun _ _ _ => by rw [h]⟩, ⟨s, hs, fun _ _ _ => by rw [h, strandNo_turn]⟩]

theorem sideMarksDiffer (i : Bool) (u u' : Fin 3 → Bool)
    (h₁ : ∃ q, (sideModel i u).pair q = (sideModel (!i) u').pair q)
    (h₂ : (∀ q, (sideModel i u).pair q = (sideModel (!i) u').pair q) ∨
      Fintype.card (sideModel i u).Loop + Fintype.card (sideModel (!i) u').Loop = 1) (a b c) :
    SideMarksDiffer i (!i) u u' a b c := by
  have key : ∀ u u' : Fin 3 → Bool,
      (∃ q, (sideModel false u).pair q = (sideModel true u').pair q) →
      ((∀ q, (sideModel false u).pair q = (sideModel true u').pair q) ∨
        Fintype.card (sideModel false u).Loop + Fintype.card (sideModel true u').Loop = 1) →
      ∀ a b c z k, cond z (isAgainst a b c u' k) (isAgainst a b c u k) = true → ∀ s : Bool,
      ∀ z' k', cond z' (isAgainst a b c u' k') (isAgainst a b c u k') = true →
        sideColour z a b c k = sideColour z' a b c k' → ∀ s' : Bool,
        (triangleStart a b c (inr ⟨k, cond s 2 0⟩) ^^ z) =
          (triangleStart a b c (inr ⟨k', cond s' 2 0⟩) ^^ z') →
        cond z (strandNo true false u' u (inr ⟨k, cond s 2 0⟩))
            (strandNo false true u u' (inr ⟨k, cond s 2 0⟩)) =
          cond z' (strandNo true false u' u (inr ⟨k', cond s' 2 0⟩))
            (strandNo false true u u' (inr ⟨k', cond s' 2 0⟩)) → z = z' ∧ k = k' := by
    decide +kernel
  have h : ∀ u u' : Fin 3 → Bool, (∃ q, (sideModel false u).pair q = (sideModel true u').pair q) →
      ((∀ q, (sideModel false u).pair q = (sideModel true u').pair q) ∨
        Fintype.card (sideModel false u).Loop + Fintype.card (sideModel true u').Loop = 1) →
      SideMarksDiffer false true u u' a b c := by
    intro u u' h₁ h₂ z z' k k' t t' hne hk hk' ht hc p p' hp hp' hno
    obtain ⟨s, hs, hn⟩ := exists_strandNo_eq hk p
    obtain ⟨s', hs', hn'⟩ := exists_strandNo_eq hk' p'
    have h := key u u' h₁ h₂ a b c z k (by cases z <;> exact hk) s z' k' (by cases z' <;> exact hk')
      (by cases z <;> cases z' <;> exact hc) s'
      (by rw [hs, hs', hp, hp', Bool.not_xor, Bool.not_xor, ht])
      (by cases z <;> cases z' <;> exact (hn ..).trans (hno.trans (hn' ..).symm))
    obtain ⟨rfl, rfl⟩ := h
    exact hne (by simpa using ht)
  cases i
  exacts [h u u' h₁ h₂, (h u' u (h₁.imp fun _ => Eq.symm) (h₂.imp (fun h q => (h q).symm)
    fun h => (Nat.add_comm _ _).trans h)).symm]

section Side

variable {a b c i : Bool} {u u' : Fin 3 → Bool}
  {L L' : OrientedTangleDiagram [a, b, c, !a, !b, !c]} {v : L.State} {w : L'.State}
  {e : Fin L.numCrossings → Fin 3} {e' : Fin L'.numCrossings → Fin 3}

/-- The colours of the crossings of a side. -/
theorem IsMoveSide.crossingColour_eq (h : IsMoveSide i u L v e)
    {χ : ArcEnd (Fin L.numCrossings) (fun _ => 4) [a, b, c, !a, !b, !c].length → Bool}
    (hχ : Alternates L.arcs χ) (k : Fin L.numCrossings) :
    crossingColour L χ k = (χ (inl (0 : Fin 6)) ^^ sideColour i a b c (e k)) := by
  have ends : ∀ f : Fin 6 → Bool, (∀ q, f (finRotate 6 q) = !f q) →
      ∀ q, f q = (f 0 ^^ decide (q.val % 2 = 1)) := by decide
  have hrot : ∀ q : Fin 6, χ (inl (finRotate 6 q)) = !χ (inl q) := fun q => by
    have h : χ (inl ((finRotate 6).symm (finRotate 6 q))) = !χ (inl (finRotate 6 q)) :=
      hχ.2 (inl (finRotate 6 q))
    rw [Equiv.symm_apply_apply] at h
    rw [h, Bool.not_not]
  let p := (outerDart i (e k)).1
  have hp : L.arcs.pair (inr ⟨k, p⟩) = inl (outerDart i (e k)).2 := by
    have h₁ := (h.pair (inr ⟨k, p⟩)).trans (pair_outerDart i (e k))
    rcases hx : L.arcs.pair (inr ⟨k, p⟩) with q | y
    · rw [hx] at h₁
      exact congrArg inl (inl_injective h₁)
    · rw [hx] at h₁
      exact absurd h₁ inr_ne_inl
  have h₂ := hχ.1 (inr ⟨k, p⟩)
  rw [hp] at h₂
  have h₃ := ends (fun q => χ (inl q)) hrot (outerDart i (e k)).2
  have h₄ := curveColour_dart L hχ k p
  unfold curveColour at h₄
  rw [h.start, h.start] at h₄
  have h₅ : χ (inr ⟨k, p⟩) =
      !(χ (inl (0 : Fin 6)) ^^ decide ((outerDart i (e k)).2.val % 2 = 1)) := by
    rw [← h₃]
    exact (Bool.not_not _).symm.trans (congrArg Bool.not h₂.symm)
  rw [h₅] at h₄
  unfold sideColour
  revert h₄
  generalize crossingColour L χ k = x₁
  generalize χ (inl (0 : Fin 6)) = x₂
  generalize triangleStart a b c (inr ⟨e k, p⟩) = x₃
  generalize triangleStart a b c (inr ⟨e k, p + 1⟩) = x₄
  generalize decide ((outerDart i (e k)).2.val % 2 = 1) = x₅
  revert x₁ x₂ x₃ x₄ x₅
  decide

/-- The number of the strand is constant along the strands of two glued sides. -/
theorem strandNo_strandStep {i' : Bool} (h : IsMoveSide i u L v e) (h' : IsMoveSide i' u' L' w e') :
    ∀ x y, _root_.ClarkMorrisonWalker.StrandStep L L' v w x y →
      Sum.elim (fun x => strandNo i i' u u' (pointNo e x))
          (fun x => strandNo i' i u' u (pointNo e' x)) x =
        Sum.elim (fun x => strandNo i i' u u' (pointNo e x))
          (fun x => strandNo i' i u' u (pointNo e' x)) y := by
  rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨k, p, rfl, rfl⟩ | ⟨k, p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩)
  · exact ((congrArg (strandNo i _ u u') (h.pair x)).trans (strandNo_pair i _ u u' _)).symm
  · exact ((congrArg (strandNo _ i u' u) (h'.pair x)).trans (strandNo_pair _ i u' u _)).symm
  · exact ((congrArg (fun p => strandNo i _ u u' (inr ⟨e k, p⟩)) (h.turn k p)).trans
      (strandNo_turn i _ u u' _ _)).symm
  · exact ((congrArg (fun p => strandNo _ i u' u (inr ⟨e' k, p⟩)) (h'.turn k p)).trans
      (strandNo_turn _ i u' u _ _)).symm
  · exact endNo_comm i _ u u' q

/-- **Marks on one strand of the two sides differ in colour or direction** if the pictures join the
same ends, or join two of them and have one circle. -/
theorem marksDiffer_of_isSide (h : IsMoveSide i u L v e) (h' : IsMoveSide (!i) u' L' w e')
    (hq : ∃ q, (sideModel i u).pair q = (sideModel (!i) u').pair q)
    (hc : (∀ q, (sideModel i u).pair q = (sideModel (!i) u').pair q) ∨
      Fintype.card (sideModel i u).Loop + Fintype.card (sideModel (!i) u').Loop = 1) :
    MarksDiffer L L' v w := by
  have hd := sideMarksDiffer i u u' hq hc a b c
  refine marksDiffer_of_label _ (strandNo_strandStep h h') (Sum.elim (fun x => sideColour i a b c
    (e x.1)) fun x => sideColour (!i) a b c (e' x.1))
    (fun χ χ' hχ hχ' hends => ⟨χ (inl (0 : Fin 6)), ?_⟩) ?_
  · rintro (⟨k, t⟩ | ⟨k, t⟩)
    · exact h.crossingColour_eq hχ k
    · exact (h'.crossingColour_eq hχ' k).trans (congrArg (· ^^ _) (hends _).symm)
  · rintro (⟨k, t⟩ | ⟨k, t⟩) (⟨k', t'⟩ | ⟨k', t'⟩) _ _ hne ⟨hk, p, rfl, hp⟩ ⟨hk', p', rfl, hp'⟩
      hs hcol
    · exact hd false false (e k) (e k') t t' (fun e' => hne (by
        simp only [Prod.mk.injEq] at e'
        rw [h.injective e'.2.1, e'.2.2])) ((h.isAgainst_eq _).2 hk)
        ((h.isAgainst_eq _).2 hk') (by simpa [markEnters] using hs) hcol p p'
        ((h.start k p).symm.trans hp) ((h.start k' p').symm.trans hp')
    · exact hd false true (e k) (e' k') t t' (fun e' => by simp at e')
        ((h.isAgainst_eq _).2 hk)
        ((h'.isAgainst_eq _).2 hk') (by simpa [markEnters] using hs) hcol p p'
        ((h.start k p).symm.trans hp) ((h'.start k' p').symm.trans hp')
    · exact hd true false (e' k) (e k') t t' (fun e' => by simp at e')
        ((h'.isAgainst_eq _).2 hk)
        ((h.isAgainst_eq _).2 hk') (by simpa [markEnters] using hs) hcol p p'
        ((h'.start k p).symm.trans hp) ((h.start k' p').symm.trans hp')
    · exact hd true true (e' k) (e' k') t t' (fun e' => hne (by
        simp only [Prod.mk.injEq] at e'
        rw [h'.injective e'.2.1, e'.2.2])) ((h'.isAgainst_eq _).2 hk)
        ((h'.isAgainst_eq _).2 hk') (by simpa [markEnters] using hs) hcol p p'
        ((h'.start k p).symm.trans hp) ((h'.start k' p').symm.trans hp')

end Side

section MoveSide

variable {h : Equiv.Perm (Fin 3)} {a b c : Bool}

variable {d : ℕ} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {i i' : Bool}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c i).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c i).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c i).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c i).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c i').1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c i').1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c i').1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c i').1 T) J'}
  {u : Fin (D.composite (withActive (moveSide h a b c i).1 T) J ν hJ).numCrossings → Bool}
  {w : Fin (D.composite (withActive (moveSide h a b c i').1 T) J' ν' hJ').numCrossings → Bool}

/-- **From one side of a third move to the other the surface with minimal seams is unique** between
states whose pictures meet and join two of the ends alike. -/
theorem eq_of_isSpanned_moveSide {R : Type} [CommRing R] {ω : Rˣ} (hi : i ≠ i')
    (hmeet : PicturesMeet (moveSide h a b c i).1 (moveSide h a b c i').1 (holeState _ T u)
      (holeState _ T w))
    (hq : ∃ q, ((moveSide h a b c i).1.smoothing (holeState _ T u)).pair q =
      ((moveSide h a b c i').1.smoothing (holeState _ T w)).pair q)
    {y y' : stateObject R ω (D.composite (withActive _ T) J ν hJ) u ⟶
      stateObject R ω (D.composite (withActive _ T) J' ν' hJ') w}
    (hy : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' u w y)
    (hy' : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' u w y') : y = y' := by
  obtain rfl := Bool.eq_not_of_ne hi.symm
  obtain ⟨h₁, h₂⟩ := smoothing_moveSide i (holeState (moveSide h a b c i).1 T u)
  obtain ⟨h₁', h₂'⟩ := smoothing_moveSide (!i) (holeState (moveSide h a b c (!i)).1 T w)
  have hle : ∀ i u, Fintype.card (sideModel i u).Loop ≤ 1 := by decide +kernel
  have hu := h₂.trans_le (hle _ _)
  have hw := h₂'.trans_le (hle _ _)
  have hc : (((moveSide h a b c i).1.smoothing (holeState _ T u)).pair =
        ((moveSide h a b c (!i)).1.smoothing (holeState _ T w)).pair ∧
      Fintype.card ((moveSide h a b c i).1.smoothing (holeState _ T u)).Loop +
        Fintype.card ((moveSide h a b c (!i)).1.smoothing (holeState _ T w)).Loop = 0) ∨
      Fintype.card ((moveSide h a b c i).1.smoothing (holeState _ T u)).Loop +
        Fintype.card ((moveSide h a b c (!i)).1.smoothing (holeState _ T w)).Loop = 1 := by
    rcases hmeet with hs | ⟨hl, hn⟩ | ⟨hl, hn⟩
    · exact .inl ⟨hs.1, by
        rw [Fintype.card_eq_zero_iff.2 hs.2.1, Fintype.card_eq_zero_iff.2 hs.2.2]⟩
    all_goals
      have e := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hn)
      have := Fintype.card_pos_iff.2 hl
      omega
  refine eq_of_isSpannedWithMinimalSeams ?_ (marksDiffer_of_isSide (isMoveSide_moveSide i _)
    (isMoveSide_moveSide (!i) _) (hq.imp fun q hq => ?_)
    (hc.imp (fun e q => ?_) fun e => ?_)) hy hy'
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  · rw [← h₁, ← h₁', hq]
  · rw [← h₁, ← h₁', e.1]
  · rw [← h₂, ← h₂', e]

end MoveSide

end FurtherTheory
