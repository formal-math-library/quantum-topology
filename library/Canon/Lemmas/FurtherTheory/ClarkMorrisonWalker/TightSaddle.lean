/-
The saddles of the disoriented cube are tight.
-/
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Tight
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# The saddles of the disoriented cube are tight

The circles of the disoriented smoothing at a state, with and without marks, are the circles of
the state.  A saddle changes their number by one, so it is tight.

## Main results

* `FurtherTheory.natCard_endCycle`: the number of circles of a disoriented smoothing.
* `FurtherTheory.isTight_saddleSurface`: a saddle is tight.
-/

namespace FurtherTheory

open ClarkMorrisonWalker DisorientedSurface Diagram Diagram.PD Function Sum

variable {D : PD} {o : D.Orientation} {s : D.State}

/-- The arcs of a disoriented resolution join the two sides of each mark. -/
theorem smooth_sideDart_of_isDisorientedAt {c : D.Crossing} (h : D.IsDisorientedAt o s c)
    (k b : Bool) : D.smooth s (D.sideDart o c k b) = D.sideDart o c k (!b) := by
  have e : D.smooth s (D.sideDart o c k b) = D.opp (D.sideDart o c (!k) b) := by
    have key : ∀ (i : ZMod 4) (a t : Bool), (if a = !t then i + 1 else i - 1) =
        (if a = t then i + 1 else i - 1) + 2 := by decide
    have hs : ∀ (u : D.State) (d : D.Dart), (D.smooth u d).2 =
        if D.isOver d = u d.1 then d.2 + 1 else d.2 - 1 := fun u d => apply_ite Prod.snd _ _ _
    rw [← D.smooth_sideDart o c k b]
    refine Prod.ext (by simp only [smooth_fst, opp]) ?_
    rw [opp, hs, hs, sideDart_fst, Bool.eq_not.2 h]
    exact key _ _ _
  obtain ⟨hk, hb⟩ := D.out_sideDart o c (!k) b
  rw [e]
  refine D.eq_sideDart o ((o.out_opp _).trans ((congrArg (!·) hk).trans (Bool.not_not _))) ?_
  refine Eq.trans (congrArg o.out ?_) ((o.out_opp (D.rot (D.sideDart o c (!k) b))).trans
    (congrArg (!·) hb))
  exact Prod.ext rfl (add_right_comm _ _ _)

variable (D o s) in
/-- The circle of a state through a point of the diagram. -/
abbrev circleAt : D.Dart ⊕ Fin D.loops → D.Circle s := Sum.elim (D.dartCircle s) (D.loopCircle s)

variable (D o s) in
/-- The circle of a state through a circle without marks or a mark of its smoothing. -/
def pointCircle : (D.disorientedSmoothing o s).Point → D.Circle s
  | inl C => C.1
  | inr (inl c) => D.dartCircle s (D.sideDart o c.1 false true)
  | inr (inr c) => D.dartCircle s (D.sideDart o c.1 true true)

/-- Both sides of a mark are on one circle. -/
theorem dartCircle_sideDart {c : D.Crossing} (h : D.IsDisorientedAt o s c) (k b : Bool) :
    D.dartCircle s (D.sideDart o c k b) = D.dartCircle s (D.sideDart o c k true) := by
  cases b
  · rw [← D.dartCircle_smooth, smooth_sideDart_of_isDisorientedAt h]
    rfl
  · rfl

/-- The circle along a piece of a smoothing. -/
def pieceCycle {S : DisorientedSmoothing} : Piece S → S.EndCycle :=
  Sum.elim (fun C => Quot.mk _ (inl C)) fun x => Quot.mk _ (inr (inl x.1))

variable (D o s) in
/-- The circle of a smoothing as one of its state. -/
def cycleCircle : (D.disorientedSmoothing o s).EndCycle → D.Circle s :=
  Quot.lift (pointCircle D o s) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    have h₁ := dartCircle_eq_of_eqvGen (liesOn_sideDart_source (o := o) (s := s) (c := x.1) x.2)
    have h₂ := dartCircle_eq_of_eqvGen (liesOn_sideDart_sink x)
    rw [dartCircle_sideDart x.1.2] at h₁
    rw [dartCircle_sideDart ((D.disorientedSmoothing o s).interval x).1.2] at h₂
    exact h₁.symm.trans h₂)

/-- The circle along the piece through a point is that through the point. -/
theorem cycleCircle_pieceCycle {p : D.Dart ⊕ Fin D.loops} {a : Piece (D.disorientedSmoothing o s)}
    (ha : D.LiesOnPiece o s p a) : cycleCircle D o s (pieceCycle a) = circleAt D s p := by
  rcases a with C | x
  · exact ha.symm
  · rcases p with d | l
    · have h₁ := dartCircle_eq_of_eqvGen (liesOn_sideDart_source (o := o) (s := s) (c := x.1) x.2)
      rw [dartCircle_sideDart x.1.2] at h₁
      exact h₁.symm.trans (dartCircle_eq_of_eqvGen ha)
    · exact ha.elim

variable (D o s) in
/-- The circle of a smoothing through a point of the diagram. -/
noncomputable def cycleAt (p : D.Dart ⊕ Fin D.loops) : (D.disorientedSmoothing o s).EndCycle :=
  pieceCycle (exists_liesOn (o := o) (s := s) p).choose

theorem cycleAt_eq {p : D.Dart ⊕ Fin D.loops} {a : Piece (D.disorientedSmoothing o s)}
    (ha : D.LiesOnPiece o s p a) : cycleAt D o s p = pieceCycle a :=
  congrArg pieceCycle (liesOn_unique (exists_liesOn p).choose_spec ha)

/-- The circle through a side of a mark is that of the mark. -/
theorem cycleAt_sideDart {c : D.Crossing} (h : D.IsDisorientedAt o s c) (k b : Bool) :
    cycleAt D o s (inl (D.sideDart o c k b)) =
      Quot.mk _ (inr (cond k (inr ⟨c, h⟩) (inl ⟨c, h⟩))) := by
  cases k
  · exact cycleAt_eq (liesOn_sideDart_source (c := ⟨c, h⟩) b)
  · obtain ⟨x, hx⟩ := (D.disorientedSmoothing o s).interval.surjective (⟨c, h⟩, b)
    have e := liesOn_sideDart_sink x
    rw [hx] at e
    exact (cycleAt_eq e).trans (Quot.sound ⟨x, rfl, by rw [hx]; rfl⟩)

/-- Every circle of an end passes through a point. -/
theorem surjective_cycleAt : Surjective (cycleAt D o s) := by
  rintro ⟨C | c | c⟩
  · exact ⟨D.pieceRep o s (inl C), cycleAt_eq (liesOn_pieceRep (inl C))⟩
  · exact ⟨_, cycleAt_sideDart c.2 false true⟩
  · exact ⟨_, cycleAt_sideDart c.2 true true⟩

/-- Points on one circle of the state are on one circle of the smoothing. -/
theorem cycleAt_eq_of_circleAt_eq {p q : D.Dart ⊕ Fin D.loops}
    (h : circleAt D s p = circleAt D s q) : cycleAt D o s p = cycleAt D o s q := by
  have key : ∀ u v, StateCircles.circleSetoid D.edge (D.smooth s) u v →
      cycleAt D o s (inl u) = cycleAt D o s (inl v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := s) (inl u)
      obtain ⟨he, hm⟩ := liesOn_edge_markStop o s ha
      rcases huv with rfl | rfl
      · rw [cycleAt_eq ha, cycleAt_eq he]
      · by_cases hu : D.IsDisorientedAt o s u.1
        · obtain ⟨k, b, e⟩ := D.exists_sideDart o u
          rw [e, smooth_sideDart_of_isDisorientedAt hu, cycleAt_sideDart hu, cycleAt_sideDart hu]
        · rw [markStop, if_neg hu] at hm
          rw [cycleAt_eq ha, cycleAt_eq hm]
    | refl u => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases p with u | l <;> rcases q with v | l'
  · exact key u v ((D.dartCircle_eq_iff_circleSetoid s u v).1 h)
  · exact absurd h (D.dartCircle_ne_loopCircle s u l')
  · exact absurd h.symm (D.dartCircle_ne_loopCircle s v l)
  · rw [D.loopCircle_injective s h]

/-- **The circles of the smoothing of a state**, with and without marks, are those of the state. -/
theorem natCard_endCycle :
    Nat.card (D.disorientedSmoothing o s).EndCycle = Fintype.card (D.Circle s) := by
  have hc : ∀ p, cycleCircle D o s (cycleAt D o s p) = circleAt D s p := fun p =>
    cycleCircle_pieceCycle (exists_liesOn p).choose_spec
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (cycleCircle D o s) ⟨fun a b h => ?_, fun C => ?_⟩
  · obtain ⟨p, rfl⟩ := surjective_cycleAt a
    obtain ⟨q, rfl⟩ := surjective_cycleAt b
    exact cycleAt_eq_of_circleAt_eq ((hc p).symm.trans (h.trans (hc q)))
  · rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    exacts [⟨_, hc (inl d)⟩, ⟨_, hc (inr l)⟩]

/-- **The saddles of the disoriented cube are tight.** -/
theorem isTight_saddleSurface (D : PD) (o : D.Orientation) (s : D.State) (c : D.Crossing)
    (hc : s c = false) : (D.saddleSurface o s (update s c true)).IsTight where
  lower := surjective_lowerComp_stateSurface _ fun x => ⟨x, x, rfl, rfl⟩
  upper := surjective_upperComp_stateSurface _ fun x => ⟨x, x, rfl, rfl⟩
  dots _ := rfl
  euler := by
    have h₁ : Nat.card {c' : D.Crossing // s c' ≠ update s c true c'} = 1 := by
      have : Unique {c' : D.Crossing // s c' ≠ update s c true c'} :=
        { default := ⟨c, by simp [hc]⟩
          uniq := fun c' => Subtype.ext (by_contra fun h => c'.2 (by simp [h])) }
      exact Nat.card_unique
    have hd : (D.saddleSurface o s (update s c true)).degree =
        (D.saddleSurface o s (update s c true)).eulerChar := by
      rw [degree, sub_eq_self, mul_eq_zero]
      exact .inr (finsum_eq_zero_of_forall_eq_zero fun _ => rfl)
    rw [← hd, degree_saddleSurface, h₁, natCard_endCycle, natCard_endCycle]
    rcases KhovanovB.PlanarCube.card_circle_update D.isPlanar s c hc with ⟨-, h⟩ | ⟨-, h⟩
    · simp [← h]
    · simp [h]

end FurtherTheory
