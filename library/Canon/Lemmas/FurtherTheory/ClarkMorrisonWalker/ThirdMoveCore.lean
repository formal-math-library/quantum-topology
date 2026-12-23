/-
The chain maps of a third move between the states without the small circle.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CopyCircles
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleTriples

/-!
# The core of a third move

Both sides of a third move retract onto the states that are left when the small circle cancels with
the two states next to it.  Between these states a chain map of the move is diagonal: each state
goes to the one with the same picture.

## Main results

* `ClarkMorrisonWalker.IsThirdMoveEntry.cases`: what an entry can be.
-/

noncomputable section

open BarNatan CategoryTheory Function Sum
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace ClarkMorrisonWalker

namespace Triangle

variable {h : Equiv.Perm (Fin 3)} {a b c : Bool}

/-- States of the retracts that show one picture slide to each other. -/
theorem eq_slideState_of_showsSamePicture {v w : Fin 3 → Bool} (hv : IsRetractState h v)
    (hw : IsRetractState h w) (hp : ShowsSamePicture (triangle h a b c) (triangle' h a b c) v w) :
    w = slideState h v := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v w : Fin 3 → Bool, IsRetractState h v →
      IsRetractState h w → (∀ q, (triModelL ((TangleDiagram.triangle h).overState v)).pair q =
        (triModelR ((TangleDiagram.triangle' h).overState w)).pair q) → w = slideState h v := by
    decide +kernel
  exact key h v w hv hw fun q => ((FurtherTheory.smoothing_moveSide false v).1 q).symm.trans
    ((congrFun hp.1 q).trans ((FurtherTheory.smoothing_moveSide true w).1 q))

/-- The cancelled states are parallel, and extreme apart from that with the circle. -/
theorem isExtreme_cancelledState : ∀ (h : Equiv.Perm (Fin 3)) (i : Fin 3),
    ¬IsOrthogonal h (cancelledState h i) ∧ (i ≠ 1 → IsExtreme h (cancelledState h i)) := by
  unfold IsExtreme
  decide +kernel

/-- The straight state is parallel and not extreme, and the slide keeps the orthogonal layer. -/
theorem straightState_layer : ∀ h : Equiv.Perm (Fin 3), ¬IsOrthogonal h (straightState h) ∧
    ¬IsExtreme h (straightState h) ∧ ∀ v, IsOrthogonal h v → IsOrthogonal h (slideState h v) := by
  unfold IsExtreme
  decide +kernel

/-- The normal state is orthogonal. -/
theorem isOrthogonal_normalState : IsOrthogonal h (normalState h a b c) := by
  simp [IsOrthogonal, normalState]

/-- No edge leads from the state with the circle to the retract if the orthogonal layer comes first,
and none the other way if it comes last. -/
theorem edge_circle : ∀ (h : Equiv.Perm (Fin 3)) (v : Fin 3 → Bool), IsRetractState h v →
    (IsOrthogonalFirst h →
      ¬∃ k, cancelledState h 1 k = false ∧ v = update (cancelledState h 1) k true) ∧
    (¬IsOrthogonalFirst h → ¬∃ k, v k = false ∧ cancelledState h 1 = update v k true) := by
  unfold IsOrthogonalFirst
  decide +kernel

variable (h a b c) in
/-- The cancelled states of either side. -/
theorem isCircleTriple_cancelledState :
    FurtherTheory.IsCircleTriple (moveSide h a b c false).1 (cancelledState h) ∧
      FurtherTheory.IsCircleTriple (moveSide h a b c true).1 (cancelledState h) := by
  have e := edge_cancelledState h
  obtain ⟨h₁, h₂, -⟩ := loop_triangle h a b c
  exact ⟨⟨cancelledState_injective h, isInnerCircle_moveSide h a b c false h₁, (e 0 0).2.2.2.1,
      (e 0 0).2.2.2.2, fun i j => (e i j).1⟩,
    ⟨cancelledState_injective h, isInnerCircle_moveSide h a b c true h₂, (e 0 0).2.2.2.1,
      (e 0 0).2.2.2.2, fun i j => (e i j).1⟩⟩

/-- No state of the retracts has a circle, on either side. -/
theorem isEmpty_loop_moveSide {v : Fin 3 → Bool} (hv : IsRetractState h v) :
    IsEmpty ((moveSide h a b c false).1.smoothing v).Loop ∧
      IsEmpty ((moveSide h a b c true).1.smoothing v).Loop := by
  refine ⟨isEmpty_loop_of_isRetractState h a b c hv, ?_⟩
  obtain ⟨e, hs, -⟩ := slideState_slideState h v
  have := (loop_triangle h a b c).2.2 _ (hs.2 hv)
  rwa [e] at this

end Triangle

open Triangle

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

section Entry

variable
  {s : Fin (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ).numCrossings → Bool}
  {t : Fin (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ').numCrossings → Bool}
  {x : stateObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) s ⟶
    stateObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ') t}
  (hx : IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t x)

include hx

/-- An entry that is not zero joins states with one picture or is a multiple of a surface with a
disc. -/
theorem IsThirdMoveEntry.cases : x = 0 ∨
    AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T s t ∧
      (ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1
          (holeState (moveSide h a b c false).1 T s) (holeState (moveSide h a b c true).1 T t) ∨
        ∃ (k : R) (y : _), IsDiscSurface D T J ν hJ J' ν' hJ' s t y ∧ x = k • y) := by
  unfold IsThirdMoveEntry at hx
  by_cases ho : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T s t
  swap
  · rw [if_pos ho] at hx
    exact .inl hx
  rw [if_neg (not_not_intro ho)] at hx
  refine Or.imp_right (And.intro ho) ?_
  split_ifs at hx
  all_goals first
    | exact .inl hx
    | exact hx.imp_right (.imp_left fun ⟨_, _, h, _⟩ => h.2.1)
    | exact .inr (.inl ‹_›)
    | exact .inr (.inr hx)

/-- The entries at the ends of the parallel layers and against the differentials are zero. -/
theorem IsThirdMoveEntry.eq_zero
    (h₀ : ¬IsOrthogonal h (holeState (moveSide h a b c false).1 T s) ∧
        ¬IsOrthogonal h (holeState (moveSide h a b c true).1 T t) ∧
          (IsExtreme h (holeState (moveSide h a b c false).1 T s) ∨
            IsExtreme h (holeState (moveSide h a b c true).1 T t)) ∨
      IsOrthogonal h (holeState (moveSide h a b c false).1 T s) ∧
        ¬IsOrthogonal h (holeState (moveSide h a b c true).1 T t) ∧ ¬IsOrthogonalFirst h ∨
      ¬IsOrthogonal h (holeState (moveSide h a b c false).1 T s) ∧
        IsOrthogonal h (holeState (moveSide h a b c true).1 T t) ∧ IsOrthogonalFirst h) :
    x = 0 := by
  unfold IsThirdMoveEntry at hx
  by_cases ho : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T s t
  · rw [if_neg (not_not_intro ho)] at hx
    rcases h₀ with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · rwa [if_neg h₁, if_neg h₂, if_pos h₃] at hx
    · rwa [if_pos h₁, if_neg h₂, if_neg h₃] at hx
    · rwa [if_neg h₁, if_pos h₂, if_pos h₃] at hx
  · rwa [if_pos ho] at hx

/-- Between states of the retracts only those with one picture have an entry. -/
theorem IsThirdMoveEntry.eq_zero_or
    (hs : IsRetractState h (holeState (moveSide h a b c false).1 T s))
    (ht : IsRetractState h (holeState (moveSide h a b c true).1 T t)) : x = 0 ∨
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T s t ∧
        holeState (moveSide h a b c true).1 T t =
          slideState h (holeState (moveSide h a b c false).1 T s) := by
  refine hx.cases.imp_right fun ⟨ho, hx⟩ => ⟨ho, ?_⟩
  rcases hx with hp | ⟨k, y, hy, -⟩
  · exact eq_slideState_of_showsSamePicture hs ht hp
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨u, hu, -⟩ := h₁.circle.2.1
  obtain ⟨u', hu', -⟩ := h₂.circle.2.1
  have e := (isEmpty_loop_moveSide (a := a) (b := b) (c := c) hs).1
  have e' := (isEmpty_loop_moveSide (a := a) (b := b) (c := c) ht).2
  obtain ⟨-, -, ⟨hl, -⟩ | ⟨hl, -⟩⟩ := FurtherTheory.exists_hasDiscAt_of_isDiscSurface hu hu'
    (isInnerCircle_moveSide h a b c false) (card_loop_moveSide_le h a b c false _)
    (isInnerCircle_moveSide h a b c true) (card_loop_moveSide_le h a b c true _) hy
  · exact e.elim hl.some
  · exact e'.elim hl.some

/-- Between states of the retracts with one picture the entry is a unit times the cylinder. -/
theorem IsThirdMoveEntry.exists_isUnit
    (ho : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T s t)
    (hs : IsRetractState h (holeState (moveSide h a b c false).1 T s))
    (ht : holeState (moveSide h a b c true).1 T t =
      slideState h (holeState (moveSide h a b c false).1 T s)) :
    ∃ k, IsUnit k ∧ (holeState (moveSide h a b c false).1 T s = normalState h a b c →
      k = normalCoefficient h a b c ω) ∧ IsMinimalMultiple D T J ν hJ J' ν' hJ' k s t x := by
  have hp := showsSamePicture_slideState a b c hs
  rw [← ht] at hp
  unfold IsThirdMoveEntry at hx
  rw [if_neg (not_not_intro ho)] at hx
  obtain ⟨h₁, h₂, h₃⟩ := straightState_layer h
  rcases hs with hs | hs
  · rwa [if_pos hs, if_pos (ht ▸ h₃ _ hs), if_pos hp] at hx
  · have hs' : ¬IsOrthogonal h (holeState (moveSide h a b c false).1 T s) := hs ▸ h₁
    have ht' : holeState (moveSide h a b c true).1 T t = straightState h := by
      rw [ht, hs]
      exact (slideState_slideState h (straightState h)).2.2
    rw [if_neg hs', if_neg (ht' ▸ h₁), if_neg (not_or.2 ⟨hs ▸ h₂, ht' ▸ h₂⟩), if_pos hp] at hx
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, hk, fun e => absurd (e ▸ isOrthogonal_normalState) hs', hx⟩

/-- Next to a state with the circle an entry is a multiple of a surface with a disc there. -/
theorem IsThirdMoveEntry.exists_hasDiscAt {u u'} (hu : IsInnerDart (moveSide h a b c false).1 u)
    (hu' : IsInnerDart (moveSide h a b c true).1 u')
    (hl : Nonempty ((moveSide h a b c false).1.smoothing (holeState _ T s)).Loop ∨
      Nonempty ((moveSide h a b c true).1.smoothing (holeState _ T t)).Loop) :
    x = 0 ∨ ∃ (k : R) (Y : _), x = k • DisCob.ofSurface Y ∧
      (Nonempty ((moveSide h a b c false).1.smoothing (holeState _ T s)).Loop ∧
        Y.HasDiscAt (inl (FurtherTheory.holeCycle D T J ν hJ s u)) ∨
      Nonempty ((moveSide h a b c true).1.smoothing (holeState _ T t)).Loop ∧
        Y.HasDiscAt (inr (FurtherTheory.holeCycle D T J' ν' hJ' t u'))) := by
  rcases hx.cases with rfl | ⟨-, hp | ⟨k, y, hy, rfl⟩⟩
  · exact .inl rfl
  · exact absurd hl (not_or.2 ⟨not_nonempty_iff.2 hp.2.1, not_nonempty_iff.2 hp.2.2⟩)
  · obtain ⟨Y, rfl, hY⟩ := FurtherTheory.exists_hasDiscAt_of_isDiscSurface hu hu'
      (isInnerCircle_moveSide h a b c false) (card_loop_moveSide_le h a b c false _)
      (isInnerCircle_moveSide h a b c true) (card_loop_moveSide_le h a b c true _) hy
    exact .inr ⟨k, Y, rfl, hY⟩

end Entry

section Edge

variable {s₀ : List Bool} {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}

/-- The edges of a cube between different states of the hole. -/
theorem statesDiff_eq_zero_of_holeState
    {s t : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    (h : ¬∃ k, holeState L T s k = false ∧ holeState L T t = update (holeState L T s) k true)
    (hne : holeState L T s ≠ holeState L T t) :
    statesDiff R ω (D.composite (withActive L T) J ν hJ) s t = 0 := by
  obtain ⟨v, o, rfl⟩ : ∃ v o, joinState L T v o = s := ⟨_, _, joinState_parts s⟩
  obtain ⟨w, o', rfl⟩ : ∃ w o', joinState L T w o' = t := ⟨_, _, joinState_parts t⟩
  rw [holeState_joinState, holeState_joinState] at h hne
  exact statesDiff_joinState_eq_zero (fun e => h e.2) fun e => hne e.1

end Edge

/-- The states in no triple are those of the retracts, on both sides. -/
theorem tripleJoin_cancelledState_ne :
    (∀ v, (∀ z, FurtherTheory.tripleJoin (L := (moveSide h a b c false).1) (T := T)
        (cancelledState h) z ≠ v) ↔ IsRetractState h (holeState (moveSide h a b c false).1 T v)) ∧
      ∀ w, (∀ z, FurtherTheory.tripleJoin (L := (moveSide h a b c true).1) (T := T)
        (cancelledState h) z ≠ w) ↔ IsRetractState h (holeState (moveSide h a b c true).1 T w) :=
  ⟨fun _ => FurtherTheory.tripleJoin_ne_iff.trans (isRetractState_iff h _).symm,
    fun _ => FurtherTheory.tripleJoin_ne_iff.trans (isRetractState_iff h _).symm⟩

section Core

variable {f : statesObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) ⟶
    statesObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ')}
  (hf : ∀ s t, IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t (f s t))
  {t : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
    (FurtherTheory.tripleJoin (cancelledState h))} {u} (hu : FurtherTheory.HasDiscs t u)
  {t' : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
    (FurtherTheory.tripleJoin (cancelledState h))} {u'} (hu' : FurtherTheory.HasDiscs t' u')

include hf hu hu'

/-- **Between states of the retracts the corrections of a third move vanish.** -/
theorem ofRest_comp_toRest_apply {v w}
    (hv : IsRetractState h (holeState (moveSide h a b c false).1 T v))
    (hw : IsRetractState h (holeState (moveSide h a b c true).1 T w)) :
    (t.ofRest ≫ f ≫ t'.toRest) v w = f v w := by
  let L := (moveSide h a b c false).1
  let L' := (moveSide h a b c true).1
  let q : Fin 3 × _ → _ := FurtherTheory.tripleJoin (L := L) (T := T) (cancelledState h)
  let q' : Fin 3 × _ → _ := FurtherTheory.tripleJoin (L := L') (T := T) (cancelledState h)
  have hq : ∀ z, holeState L T (q z) = cancelledState h z.1 := fun z => holeState_joinState
  have hq' : ∀ z, holeState L' T (q' z) = cancelledState h z.1 := fun z => holeState_joinState
  have rest : ∀ z, q z ≠ v := fun z e =>
    (isRetractState_iff h _).1 hv z.1 ((hq z).symm.trans (congrArg _ e))
  have rest' : ∀ z, q' z ≠ w := fun z e =>
    (isRetractState_iff h _).1 hw z.1 ((hq' z).symm.trans (congrArg _ e))
  have par : ∀ z, ¬IsOrthogonal h (holeState L T (q z)) := fun z =>
    (hq z).symm ▸ (isExtreme_cancelledState h z.1).1
  have par' : ∀ z, ¬IsOrthogonal h (holeState L' T (q' z)) := fun z =>
    (hq' z).symm ▸ (isExtreme_cancelledState h z.1).1
  -- after a birth on the other side nothing is left
  have top : ∀ s o, f s (q' (2, o)) ≫ t'.birth o ≫
      statesDiff R ω (D.composite (withActive L' T) J' ν' hJ') (q' (1, o)) w = 0 := fun s o => by
    by_cases h₁ : IsOrthogonal h (holeState L T s) ∧ IsOrthogonalFirst h
    · rw [statesDiff_eq_zero_of_holeState (J := J') (ν := ν') (hJ := hJ') (s := q' (1, o)) (t := w)
        (by rw [hq']; exact (edge_circle h _ hw).1 h₁.2)
        (by rw [hq']; exact (isRetractState_iff h _).1 hw 1), Limits.comp_zero, Limits.comp_zero]
    · rw [(hf s (q' (2, o))).eq_zero ?_, Limits.zero_comp]
      by_cases h₂ : IsOrthogonal h (holeState L T s)
      · exact .inr (.inl ⟨h₂, par' _, fun e => h₁ ⟨h₂, e⟩⟩)
      · exact .inl ⟨h₂, par' _, .inr ((hq' (2, o)).symm ▸
          (isExtreme_cancelledState h 2).2 (by decide))⟩
  have loop : ∀ o, Nonempty (L.smoothing (holeState L T (q (1, o)))).Loop ∧
      Nonempty (L'.smoothing (holeState L' T (q' (1, o)))).Loop := fun o => by
    rw [hq, hq']
    exact ⟨(loop_triangle h a b c).1, (loop_triangle h a b c).2.1⟩
  have potential := fun (X : OrientedTangleDiagram []) s =>
    FurtherTheory.exists_markPotential X.toCode.1 X.toCode.2 s
  -- a disc on the circle meets a cap, a birth or both
  have cap : ∀ {s}, IsEmpty (L.smoothing (holeState L T s)).Loop → ∀ o,
      f s (q' (1, o)) ≫ t'.cap o = 0 := fun {s} hs o => by
    rcases (hf s (q' (1, o))).exists_hasDiscAt hu.inner hu'.inner (.inr (loop o).2) with
      e | ⟨k, Y, e, ⟨hl, -⟩ | ⟨-, hY⟩⟩
    · rw [e, Limits.zero_comp]
    · exact hs.elim hl.some
    · rw [e, Linear.smul_comp, hu'.comp_cap (potential _ _) hY, smul_zero]
  have birth : ∀ {s}, IsEmpty (L'.smoothing (holeState L' T s)).Loop → ∀ o,
      t.birth o ≫ f (q (1, o)) s = 0 := fun {s} hs o => by
    rcases (hf (q (1, o)) s).exists_hasDiscAt hu.inner hu'.inner (.inl (loop o).1) with
      e | ⟨k, Y, e, ⟨-, hY⟩ | ⟨hl, -⟩⟩
    · rw [e, Limits.comp_zero]
    · rw [e, Linear.comp_smul, hu.birth_comp (potential _ _) hY, smul_zero]
    · exact hs.elim hl.some
  have both : ∀ o o', t.birth o ≫ f (q (1, o)) (q' (1, o')) ≫ t'.cap o' = 0 := fun o o' => by
    rcases (hf (q (1, o)) (q' (1, o'))).exists_hasDiscAt hu.inner hu'.inner (.inl (loop o).1) with
      e | ⟨k, Y, e, ⟨-, hY⟩ | ⟨-, hY⟩⟩
    · rw [e, Limits.zero_comp, Limits.comp_zero]
    · rw [e, Linear.smul_comp, Linear.comp_smul, ← Category.assoc, hu.birth_comp (potential _ _) hY,
        Limits.zero_comp, smul_zero]
    · rw [e, Linear.smul_comp, hu'.comp_cap (potential _ _) hY, smul_zero, Limits.comp_zero]
  have hG : ∀ s, (f ≫ t'.toRest) s w = f s w - ∑ o, f s (q' (1, o)) ≫ t'.cap o ≫
      statesDiff R ω (D.composite (withActive L' T) J' ν' hJ') (q' (0, o)) w := fun s =>
    (t'.comp_toRest_apply f s rest').trans (congrArg (f s w - ·) (Finset.sum_congr rfl fun o _ =>
      (congrArg (_ + ·) (top s o)).trans (add_zero _)))
  have hv₀ := (isEmpty_loop_moveSide (a := a) (b := b) (c := c) hv).1
  have hw₀ := (isEmpty_loop_moveSide (a := a) (b := b) (c := c) hw).2
  refine (t.ofRest_comp_apply (f ≫ t'.toRest) rest w).trans
    ((sub_eq_self.2 (Finset.sum_eq_zero fun o _ => ?_)).trans
      ((hG v).trans (sub_eq_self.2 (Finset.sum_eq_zero fun o _ => ?_))))
  · have h₁ : statesDiff R ω (D.composite (withActive L T) J ν hJ) v (q (1, o)) ≫ t.cap o ≫
        (f ≫ t'.toRest) (q (0, o)) w = 0 := by
      by_cases h₀ : IsOrthogonalFirst h
      · have h₂ : ∀ s, f (q (0, o)) s = 0 := fun s => (hf _ _).eq_zero (by
          by_cases hs : IsOrthogonal h (holeState L' T s)
          · exact .inr (.inr ⟨par _, hs, h₀⟩)
          · exact .inl ⟨par _, hs, .inl ((hq (0, o)).symm ▸
              (isExtreme_cancelledState h 0).2 (by decide))⟩)
        rw [show (f ≫ t'.toRest) (q (0, o)) w = 0 from
          Finset.sum_eq_zero fun s _ => (congrArg (· ≫ _) (h₂ s)).trans Limits.zero_comp,
          Limits.comp_zero, Limits.comp_zero]
      · refine (congrArg (· ≫ _) (statesDiff_eq_zero_of_holeState ?_ ?_)).trans Limits.zero_comp
        · rw [hq]
          exact (edge_circle h _ hv).2 h₀
        · rw [hq]
          exact ((isRetractState_iff h _).1 hv 1).symm
    have h₂ : t.birth o ≫ (f ≫ t'.toRest) (q (1, o)) w = 0 := by
      refine (congrArg (t.birth o ≫ ·) (hG (q (1, o)))).trans ((Preadditive.comp_sub _ _ _).trans
        ((congrArg₂ (· - ·) (birth hw₀ o) ((Preadditive.comp_sum _ _ _).trans
          (Finset.sum_eq_zero fun o' _ => ?_))).trans (sub_zero _)))
      have := congrArg (· ≫ statesDiff R ω (D.composite (withActive L' T) J' ν' hJ') (q' (0, o')) w)
        (both o o')
      simpa only [Category.assoc, Limits.zero_comp] using this
    exact (congrArg₂ (· + ·) h₁ ((congrArg (_ ≫ ·) h₂).trans Limits.comp_zero)).trans (add_zero _)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cap hv₀ o)).trans Limits.zero_comp)

end Core

end ClarkMorrisonWalker
