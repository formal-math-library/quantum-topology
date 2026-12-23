/-
The Euler characteristic of the surface of an interaction, counted in its hole.
-/
import Canon.Lemmas.ClarkMorrisonWalker.JoinsEuler
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActMarks
import Canon.Lemmas.Perm.OtherEnd

/-!
# The Euler characteristic of the surface of an interaction

The surface of an interaction inside a diagram has at least one region for each curve outside the
hole and each closed curve in the hole, and at most twice as many boundary curves, less the curves
outside that stop.  A curve outside stops at most twice.  So its Euler characteristic is at least
zero if there are not more seams in the hole than the curves there allow, whatever is outside.  It
is at most zero if the surface connects its ends.

## Main results

* `FurtherTheory.le_eulerChar_actSurface`: a lower bound for the Euler characteristic.
* `FurtherTheory.zero_le_eulerChar_actSurface`: the Euler characteristic is at least zero if the
  curves turn back alike below and above.
* `FurtherTheory.exists_isSpannedWithMinimalSeams`: seams in the hole with such curves give a
  surface with minimal seams, over every ring and for every unit.
-/

noncomputable section

namespace FurtherTheory

open BarNatan Diagram Diagram.PD _root_.ClarkMorrisonWalker Function OutsideEntries Relation Sum

/-- A curve made of two involutions has at most two ends. -/
theorem natCard_fixed_le {α : Type*} [Finite α] {e σ : α → α} (he : Involutive e)
    (hσ : Involutive σ) : Nat.card {x // σ x = x} ≤
      2 * Nat.card {q : Quot (fun u v => e u = v ∨ σ u = v) // ∃ x, Quot.mk _ x = q ∧ σ x = x} := by
  classical
  have := Fintype.ofFinite α
  choose r hr hr' using fun q : {q : Quot (fun u v => e u = v ∨ σ u = v) //
    ∃ x, Quot.mk _ x = q ∧ σ x = x} => q.2
  have h := Nat.card_le_card_of_surjective (fun y : _ × Bool => if y.2 then
    PathEnd.otherEnd he hσ (fun _ h => h) ⟨r y.1, hr' y.1⟩ else ⟨r y.1, hr' y.1⟩) fun x => by
      rcases PathEnd.eq_or_eq_otherEnd he hσ (fun _ h => h) (fun x => by rw [hσ x, eq_comm])
        (x := ⟨r ⟨_, x.1, rfl, x.2⟩, hr' _⟩) (Quot.eqvGen_exact (hr ⟨_, x.1, rfl, x.2⟩)) with h | h
      · exact ⟨(_, false), h.symm⟩
      · exact ⟨(_, true), h.symm⟩
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at h

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {mate : HoleMark L L' → HoleMark L L'}

/-- **The surface of an interaction has a region for each curve outside the hole and each closed
curve in the hole**, where the curves that turn back below are joined to those above. -/
theorem exists_regionCurve (C : TurningCurves L L' (holeState L T a) (holeState L' T a') mate)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    {b : (Σ j, Fin (T j).numCrossings) → Bool}
    (hb : ∀ y, a ((holeCrossing L T).symm (inr y)) = b y) :
    ∃ G : TwoPoint (D.composite (withActive L T) J ν hJ).toCode.1
        (D.composite (withActive L' T) J' ν' hJ').toCode.1 → OuterCurve D
          (fun u v => OuterStep D C.turn b u v ∨ OuterStep D C.turn' b u v) C.closed,
      Surjective G ∧ ∀ p q, PointStep (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))
        (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) p q → G p = G q := by
  obtain ⟨G, h1, h2⟩ := exists_outerCurve (D := D) (T := T) (K := L)
    (r := fun u v => OuterStep D C.turn b u v ∨ OuterStep D C.turn' b u v) (fun _ _ => .inl)
    (f := fun x => C.region (inl x)) (fun x => (C.region_step _ _ (.arc x)).symm)
    (fun q => (C.region_end q).1) h0 J ν hJ
  obtain ⟨G', h1', h2'⟩ := exists_outerCurve (D := D) (T := T) (K := L')
    (r := fun u v => OuterStep D C.turn b u v ∨ OuterStep D C.turn' b u v) (fun _ _ => .inr)
    (f := fun x => C.region (inr x)) (fun x => (C.region_step _ _ (.arc' x)).symm)
    (fun q => (C.region_end q).2) h0' J' ν' hJ'
  have hd : ∀ c p, G (inl ((holeCrossing L T).symm (inl c), p)) =
      holeCurve (C.region (inl (inr ⟨c, p⟩))) := fun c p => h1 (inl _) (inr ⟨0, inr ⟨c, p⟩⟩)
    ((dartPoint_piece (P := withActive L T) 0 c p).symm ▸ (pieceSetoid D _).refl _)
  have hd' : ∀ c p, G' (inl ((holeCrossing L' T).symm (inl c), p)) =
      holeCurve (C.region (inr (inr ⟨c, p⟩))) := fun c p => h1' (inl _) (inr ⟨0, inr ⟨c, p⟩⟩)
    ((dartPoint_piece (P := withActive L' T) 0 c p).symm ▸ (pieceSetoid D _).refl _)
  refine ⟨Sum.elim G G', ?_, ?_⟩
  · rintro (x | l | i)
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      obtain ⟨u, hu⟩ := exists_isAtPlace D (withActive L T) J ν hJ (outerPlace L x)
      refine ⟨inl u, (h1 u _ hu).trans ?_⟩
      rcases x with z | ⟨j, x⟩ <;> rfl
    · exact ⟨inl (outsidePoint D T J ν hJ (inr l)), h2 _⟩
    · have hi := C.region_base i
      rcases hx : C.base i with x | x <;> rw [hx] at hi
      · obtain ⟨u, hu⟩ := exists_isAtPlace D (withActive L T) J ν hJ (inr ⟨0, x⟩)
        exact ⟨inl u, (h1 u _ hu).trans (congrArg holeCurve hi)⟩
      · obtain ⟨u, hu⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inr ⟨0, x⟩)
        exact ⟨inr u, (h1' u _ hu).trans (congrArg holeCurve hi)⟩
  · rintro p q (rfl | rfl | rfl | hj)
    · rcases p with (y | l) | (y | l)
      · exact (h1 (inl y) _ ((pieceSetoid D _).refl _)).trans (h1 _ _ (isAtPlace_edge y)).symm
      · rfl
      · exact (h1' (inl y) _ ((pieceSetoid D _).refl _)).trans (h1' _ _ (isAtPlace_edge y)).symm
      · rfl
    · rcases p with (y | l) | (y | l)
      · exact (apply_markStop (fun _ _ => .inl) (f := fun x => C.region (inl x))
          (fun c p h => (C.region_step _ _ (.smooth c p h)).symm) hb hd h2 y).symm
      · rfl
      · exact (apply_markStop (fun _ _ => .inr) (f := fun x => C.region (inr x))
          (fun c p h => (C.region_step _ _ (.smooth' c p h)).symm)
          (fun y => (hout y).symm.trans (hb y)) hd' h2' y).symm
      · rfl
    · refine (apply_pointSeam (apply_markPoint_actMate hout
        (V := fun x => holeCurve (C.region x)) (fun c p => (hd c p).symm)
        (fun c p => (hd' c p).symm) (fun y p => ?_) C.stays
        fun n x y hx hy h => congrArg holeCurve (C.region_step _ _ (.seam n x y hx hy h))) p).symm
      exact (h2 (inl ⟨y.1, y.2, p⟩)).trans (h2' (inl ⟨y.1, y.2, p⟩)).symm
    · rcases hj with ⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, rfl, rfl⟩ | ⟨x, y, hxy, -⟩
      · exact (h1 u _ ((isAtMarkedPoint_iff u z).1 hu)).trans
          (h1' v _ ((isAtMarkedPoint_iff v z).1 hv)).symm
      · exact (h2 x).trans (h2' x).symm
      · exact hxy.elim

/-- **The boundary curves of the regions**: there are no more than the curves outside the hole
below, those above that do not stop, and the closed curves in the hole. -/
theorem exists_boundaryCurve (C : TurningCurves L L' (holeState L T a) (holeState L' T a') mate)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    {b : (Σ j, Fin (T j).numCrossings) → Bool}
    (hb : ∀ y, a ((holeCrossing L T).symm (inr y)) = b y) :
    ∃ Z : OuterCurve D (OuterStep D C.turn b) C.closed ⊕
        ({α : Quot (OuterStep D C.turn' b) // ∀ x, Quot.mk _ x = α → outerSeam C.turn' b x ≠ x} ⊕
          (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ j, Fin (T j).arcs.loops)) →
        Quot (PointStep (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))
          fun _ _ => False), Surjective Z := by
  let M := actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')
  let F : TwoPoint (D.composite (withActive L T) J ν hJ).toCode.1
    (D.composite (withActive L' T) J' ν' hJ').toCode.1 → Quot (PointStep M fun _ _ => False) :=
    Quot.mk _
  have step : ∀ p q, PointStep M (fun _ _ => False) p q → F p = F q := fun _ _ h => Quot.sound h
  let f : CodePoint (D.composite (withActive L T) J ν hJ).toCode →
    Quot (PointStep M fun _ _ => False) := fun u => F (inl u)
  let f' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode →
    Quot (PointStep M fun _ _ => False) := fun u => F (inr u)
  have he : ∀ y, f (inl ((D.composite (withActive L T) J ν hJ).toCode.1.edge y)) = f (inl y) :=
    fun y => (step (inl (inl y)) _ (.inl rfl)).symm
  have he' : ∀ y, f' (inl ((D.composite (withActive L' T) J' ν' hJ').toCode.1.edge y)) =
      f' (inl y) := fun y => (step (inr (inl y)) _ (.inl rfl)).symm
  have hs : ∀ y, f (inl ((D.composite (withActive L T) J ν hJ).toCode.1.markStop
      (D.composite (withActive L T) J ν hJ).toCode.2 a y)) = f (inl y) :=
    fun y => (step (inl (inl y)) _ (.inr (.inl rfl))).symm
  have hs' : ∀ y, f' (inl ((D.composite (withActive L' T) J' ν' hJ').toCode.1.markStop
      (D.composite (withActive L' T) J' ν' hJ').toCode.2 a' y)) = f' (inl y) :=
    fun y => (step (inr (inl y)) _ (.inr (.inl rfl))).symm
  let V : DiskPoint L L' → Quot (PointStep M fun _ _ => False) :=
    Sum.elim (fun x => placeValue f (inr ⟨0, x⟩)) fun x => placeValue f' (inr ⟨0, x⟩)
  have hVd : ∀ c p, V (inl (inr ⟨c, p⟩)) = F (inl (inl ((holeCrossing L T).symm (inl c), p))) :=
    placeValue_holeDart he
  have hVd' : ∀ c p, V (inr (inr ⟨c, p⟩)) =
      F (inr (inl ((holeCrossing L' T).symm (inl c), p))) := placeValue_holeDart he'
  have hV : ∀ {x y}, EqvGen (CurveStep L L' (holeState L T a) (holeState L' T a') mate) x y →
      V x = V y := by
    intro x y h
    induction h with
    | rel x y h =>
      cases h with
      | arc x => exact (placeValue_pair he x).symm
      | arc' x => exact (placeValue_pair he' x).symm
      | smooth c p h =>
        refine (hVd c p).trans ((hs _).symm.trans (Eq.trans ?_ (hVd c _).symm))
        exact congrArg (fun y => f (inl y)) ((if_neg fun h' =>
          h ((isDisorientedAt_holeCrossing D T J ν hJ c).1 h')).trans (smooth_holeCrossing c p))
      | smooth' c p h =>
        refine (hVd' c p).trans ((hs' _).symm.trans (Eq.trans ?_ (hVd' c _).symm))
        exact congrArg (fun y => f' (inl y)) ((if_neg fun h' =>
          h ((isDisorientedAt_holeCrossing D T J' ν' hJ' c).1 h')).trans (smooth_holeCrossing c p))
      | seam n x y hx hy h =>
        have hn := isPresentMark_of_liesAtDart hx
        obtain ⟨N, hN⟩ := exists_holeMarkOr_eq (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
          (hJ' := hJ') hn
        have e := holeMarkOr_mate hn (isPresentMark_of_liesAtDart hy) hN N
        refine (apply_markPoint_holeMarkOr hVd hVd' hx N).symm.trans (Eq.trans ?_
          (apply_markPoint_holeMarkOr hVd hVd' hy N))
        rw [hN, e, h]
        exact step _ _ (.inr (.inr (.inl (pointSeam_markPoint N _).symm)))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hτ : ∀ q, V (inl (inl (C.turn q))) = V (inl (inl q)) ∧
      V (inr (inl (C.turn' q))) = V (inr (inl q)) := fun q => by
    by_cases hq : C.turn q = q
    · rw [hq, (C.turn_eq_iff q).1 hq]
      exact ⟨rfl, rfl⟩
    · exact ⟨(hV (C.eqvGen_of_turn_ne q hq).1).symm, (hV (C.eqvGen_of_turn_ne q hq).2).symm⟩
  let W : OuterPoint s₀ T → Quot (PointStep M fun _ _ => False) :=
    fun x => placeValue f (outerPlace L x)
  let W' : OuterPoint s₀ T → Quot (PointStep M fun _ _ => False) :=
    fun x => placeValue f' (outerPlace L' x)
  have hW : ∀ u v, OuterStep D C.turn b u v → W u = W v := by
    rintro u _ (rfl | rfl)
    exacts [(placeValue_outerArc he u).symm,
      (placeValue_outerSeam he hs (fun q => (hτ q).1) hb u).symm]
  have hW' : ∀ u v, OuterStep D C.turn' b u v → W' u = W' v := by
    rintro u _ (rfl | rfl)
    exacts [(placeValue_outerArc he' u).symm,
      (placeValue_outerSeam he' hs' (fun q => (hτ q).2)
        (fun y => (hout y).symm.trans (hb y)) u).symm]
  have hstop : ∀ x, outerSeam C.turn' b x = x → W x = W' x := by
    rintro ((q | ⟨j, p⟩) | ⟨j, (p | ⟨c, p⟩)⟩) hx
    · exact q.elim0
    · cases j using Fin.cases with
      | zero =>
        have hq : C.turn p = p := (C.turn_eq_iff p).2
          (eq_of_heq (Sigma.mk.inj (inr_injective (inl_injective hx))).2)
        exact (placeValue_holeEnd he p).trans ((hV (C.eqvGen_of_turn_eq p hq)).trans
          (placeValue_holeEnd he' p).symm)
      | succ j => exact absurd hx inr_ne_inl
    · exact absurd hx inl_ne_inr
    · have hp := eq_of_heq (Sigma.mk.inj (inr_injective
        (eq_of_heq (Sigma.mk.inj (inr_injective hx)).2))).2
      by_cases hc : b ⟨j, c⟩ = orientedAt (T j) c
      · exact absurd ((if_pos hc).symm.trans hp) (Smoothing.pair_ne _ p)
      · have hd := (isDisorientedAt_outsideCrossing (D := D) (J := J) (ν := ν) (hJ := hJ)
          (a := a) ⟨j, c⟩).2 fun h => hc ((hb _).symm.trans h)
        obtain ⟨hd', e⟩ := actMate_outside_left (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
          (hJ' := hJ') (mate := mate) hout ⟨j, c⟩ hd (!(T j).start (inr ⟨c, p⟩))
        obtain ⟨e₁, e₂⟩ := markPoint_outside (Bool.not_not _).symm rfl hd hd'
        refine (placeValue_outsideDart he j c p).trans (Eq.trans ?_
          (placeValue_outsideDart he' j c p).symm)
        refine (congrArg F e₁).symm.trans ((step _ _ (.inr (.inr (.inl ?_)))).trans (congrArg F e₂))
        exact ((pointSeam_markPoint _ _).trans (congrArg (markPoint · _) e)).symm
  let Z := Sum.elim (Sum.elim (Quot.lift W hW) (Sum.elim
      (fun l => f (outsidePoint D T J ν hJ (inr l))) fun i => V (C.base i)))
    (Sum.elim (fun α : {α : Quot (OuterStep D C.turn' b) //
        ∀ x, Quot.mk _ x = α → outerSeam C.turn' b x ≠ x} => Quot.lift W' hW' α.1)
      fun l => f' (outsidePoint D T J' ν' hJ' (inr l)))
  have up : ∀ x, ∃ z, Z z = W' x := fun x => by
    by_cases hx : ∃ y, Quot.mk (OuterStep D C.turn' b) y = Quot.mk _ x ∧ outerSeam C.turn' b y = y
    · obtain ⟨y, hy, hy'⟩ := hx
      exact ⟨inl (inl (Quot.mk _ y)), (hstop y hy').trans (congrArg (Quot.lift W' hW') hy)⟩
    · push Not at hx
      exact ⟨inr (inl ⟨Quot.mk _ x, hx⟩), rfl⟩
  have disk : ∀ x, ∃ z, Z z = V x := fun x => by
    rcases C.exists_eqvGen x with ⟨q, h | h⟩ | ⟨i, h⟩
    · exact ⟨inl (inl (Quot.mk _ (inl (inr ⟨0, q⟩)))), (placeValue_holeEnd he q).trans (hV h).symm⟩
    · exact (up (inl (inr ⟨0, q⟩))).imp fun z hz =>
        hz.trans ((placeValue_holeEnd he' q).trans (hV h).symm)
    · exact ⟨inl (inr (inr i)), (hV h).symm⟩
  refine ⟨Z, Quot.ind ?_⟩
  rintro (u | v)
  · rcases exists_outerPlace he h0 u with ⟨x, hx⟩ | ⟨l, rfl⟩ | ⟨c, p, rfl⟩
    · exact ⟨inl (inl (Quot.mk _ x)), hx⟩
    · exact ⟨inl (inr (inl l)), rfl⟩
    · exact (disk (inl (inr ⟨c, p⟩))).imp fun z hz => hz.trans (hVd c p)
  · rcases exists_outerPlace he' h0' v with ⟨x, hx⟩ | ⟨l, rfl⟩ | ⟨c, p, rfl⟩
    · exact (up x).imp fun z hz => hz.trans hx
    · exact ⟨inr (inr l), rfl⟩
    · exact (disk (inr (inr ⟨c, p⟩))).imp fun z hz => hz.trans (hVd' c p)

/-- The Euler characteristic of a surface between states counts classes of points: the regions
twice, less the boundary curves and the seams. -/
theorem eulerChar_stateSurface {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate)) (join : TwoPoint D D' → TwoPoint D D' → Prop) :
    (stateSurface h join).eulerChar = 2 * Nat.card (Quot (PointStep mate join)) -
      Nat.card (Quot (PointStep mate fun _ _ => False)) -
        Nat.card {m : EndMark (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') //
          m.isEntry = true} := by
  let e := pieceClassEquiv h join _ fun _ _ => Iff.rfl
  let e' := curveClassEquiv h
  exact DisorientedSurface.eulerChar_ofJoins_of_labels h _
    (fun p => Finite.equivFin _ (e (Quot.mk _ p))) (fun p => Finite.equivFin _ (e' (Quot.mk _ p)))
    ((Equiv.surjective _).comp (e.surjective.comp Quot.mk_surjective))
    ((Equiv.surjective _).comp (e'.surjective.comp Quot.mk_surjective))
    (fun p q hpq => congrArg _ (congrArg e (Quot.sound hpq)))
    (fun p q hpq => Quot.eqvGen_exact (e.injective ((Finite.equivFin _).injective hpq)))
    (fun p q hpq => congrArg _ (congrArg e' (Quot.sound hpq)))
    fun p q hpq => Quot.eqvGen_exact (e'.injective ((Finite.equivFin _).injective hpq))

/-- The crossings smoothed against the directions, in the hole and outside. -/
theorem natCard_isDisorientedAt :
    Nat.card {k // (D.composite (withActive L T) J ν hJ).toCode.1.IsDisorientedAt
        (D.composite (withActive L T) J ν hJ).toCode.2 a k} =
      Nat.card {c // IsDisorientedIn L (holeState L T a) c} +
        Nat.card {y : Σ j, Fin (T j).numCrossings //
          a ((holeCrossing L T).symm (inr y)) ≠ orientedAt (T y.1) y.2} := by
  rw [← Nat.card_sum]
  refine Nat.card_congr (((holeCrossing L T).symm.subtypeEquiv fun x => Iff.rfl).symm.trans
    ((Equiv.subtypeSum (p := fun x => (D.composite (withActive L T) J ν hJ).toCode.1.IsDisorientedAt
      (D.composite (withActive L T) J ν hJ).toCode.2 a ((holeCrossing L T).symm x))).trans
        (Equiv.sumCongr (Equiv.subtypeEquivRight fun c => ?_)
          (Equiv.subtypeEquivRight fun y => ?_))))
  · exact isDisorientedAt_holeCrossing D T J ν hJ c
  · exact isDisorientedAt_outsideCrossing y

/-- **The Euler characteristic is at least what the curves count**: the regions twice, less the
boundary curves and the seams. -/
theorem le_eulerChar_actSurface
    (C : TurningCurves L L' (holeState L T a) (holeState L' T a') mate)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
    {b : (Σ j, Fin (T j).numCrossings) → Bool}
    (hb : ∀ y, a ((holeCrossing L T).symm (inr y)) = b y) :
    (4 * Nat.card (Quot fun u v => OuterStep D C.turn b u v ∨ OuterStep D C.turn' b u v) +
        Nat.card {q // C.turn q = q} + 2 * C.closed : ℤ) ≤
      2 * (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar +
        2 * Nat.card (Quot (OuterStep D C.turn b)) + 2 * Nat.card (Quot (OuterStep D C.turn' b)) +
          2 * (Nat.card {c // IsDisorientedIn L (holeState L T a) c} +
            Nat.card {c // IsDisorientedIn L' (holeState L' T a') c}) := by
  classical
  obtain ⟨G, hG, hG'⟩ := exists_regionCurve (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
    (hJ' := hJ') C h0 h0' hout hb
  obtain ⟨Z, hZ⟩ := exists_boundaryCurve (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
    (hJ' := hJ') C h0 h0' hout hb
  have h₁ := Nat.card_le_card_of_surjective (Quot.lift G hG') fun x => (hG x).imp' (Quot.mk _)
    fun _ h => h
  have h₂ := Nat.card_le_card_of_surjective Z hZ
  have h₃ := natCard_fixed_le (outerArc_involutive (T := T) D)
    (outerSeam_involutive C.turn'_turn' b)
  have h₄ : Nat.card ({q // C.turn q = q} ⊕ {y : Σ j, Fin (T j).numCrossings //
      b y ≠ orientedAt (T y.1) y.2} × Fin 4) ≤
        Nat.card {x : OuterPoint s₀ T // outerSeam C.turn' b x = x} := by
    refine Nat.card_le_card_of_injective (Sum.elim
      (fun q => ⟨inl (inr ⟨0, q.1⟩), congrArg (fun p => (inl (inr ⟨0, p⟩) : OuterPoint s₀ T))
        ((C.turn_eq_iff _).1 q.2)⟩)
      fun y => ⟨inr ⟨y.1.1.1, inr ⟨y.1.1.2, y.2⟩⟩, congrArg (fun p =>
        (inr ⟨y.1.1.1, inr ⟨y.1.1.2, p⟩⟩ : OuterPoint s₀ T)) (if_neg y.1.2)⟩) ?_
    rintro (⟨q, hq⟩ | ⟨⟨⟨j, c⟩, hc⟩, p⟩) (⟨q', hq'⟩ | ⟨⟨⟨j', c'⟩, hc'⟩, p'⟩) h <;>
      have h := congrArg Subtype.val h
    · obtain rfl : q = q' := eq_of_heq (Sigma.mk.inj (inr_injective (inl_injective h))).2
      rfl
    · exact absurd h inl_ne_inr
    · exact absurd h inr_ne_inl
    · cases h
      rfl
  have h₅ := (Nat.card_congr (Equiv.sumCompl fun α : Quot (OuterStep D C.turn' b) =>
    ∃ x, Quot.mk _ x = α ∧ outerSeam C.turn' b x = x)).symm
  have h₇ := natCard_isDisorientedAt (D := D) (T := T) (J := J) (ν := ν) (hJ := hJ) (a := a)
  have h₈ := natCard_isDisorientedAt (D := D) (T := T) (J := J') (ν := ν') (hJ := hJ') (a := a')
  have h₉ := eulerChar_stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
  rw [DisorientedSurface.natCard_entry] at h₉
  simp only [not_exists, not_and] at h₅
  simp only [← hout _, hb] at h₇ h₈
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin] at h₁ h₂ h₄ h₅
  have arith : ∀ {R B q q' r l n s k t f o u u' : ℕ} {x : ℤ}, r + (l + n) ≤ R →
      B ≤ q + (l + n) + (k + l) → t ≤ 2 * s → f + o * 4 ≤ t → q' = s + k →
        x = 2 * R - B - ((u + o) + (u' + o) : ℕ) →
          (4 * r + f + 2 * n : ℤ) ≤ 2 * x + 2 * q + 2 * q' + 2 * (u + u') := by omega
  exact arith h₁ h₂ h₃ h₄ h₅
    (h₉.trans (congrArg (fun n : ℕ => _ - (n : ℤ)) (congrArg₂ (· + ·) h₇ h₈)))

/-- **A surface whose curves turn back alike below and above has Euler characteristic at least
zero.** -/
theorem zero_le_eulerChar_actSurface
    (C : HoleCurves L L' (holeState L T a) (holeState L' T a') mate)
    (h0 : L.arcs.loops = 0) (h0' : L'.arcs.loops = 0) (hout : AgreesOutside L L' T a a')
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')))) :
    0 ≤ (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar := by
  have h := le_eulerChar_actSurface C.toTurningCurves h0 h0' hout hm fun _ => rfl
  have := C.two_mul_card_le
  rw [C.turn'_eq, (funext₂ fun _ _ => propext or_self_iff : (fun u v : OuterPoint s₀ T =>
    OuterStep D C.turn _ u v ∨ OuterStep D C.turn _ u v) = OuterStep D C.turn _)] at h
  omega

/-- **Seams in the hole with such curves give a surface with minimal seams**, if the two pictures
have no circles in the hole. -/
theorem exists_isSpannedWithMinimalSeams {R : Type} [CommRing R] (ω : Rˣ)
    (C : HoleCurves L L' (holeState L T a) (holeState L' T a') mate)
    (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop) (hout : AgreesOutside L L' T a a') :
    ∃ y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
        stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a',
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y := by
  have h0 : ∀ {K : OrientedTangleDiagram s₀} {v : K.State}, IsEmpty (K.smoothing v).Loop →
      K.arcs.loops = 0 := fun h => not_not.1 fun hn => h.elim (inl ⟨0, Nat.pos_of_ne_zero hn⟩)
  have hm := isSeamPairing_actMate (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')
    hout C.stays fun n hn => ⟨C.mate_mate n hn, C.enters_mate n hn⟩
  have hχ := le_antisymm ((connects_actSurface hm hL hL').eulerChar_le.trans
    (neg_nonpos.2 (abs_nonneg _))) (zero_le_eulerChar_actSurface C (h0 hL) (h0 hL') hout hm)
  exact ⟨_, hout, mate, ⟨C.stays, hm, hχ⟩, hm, rfl⟩

end Act

end FurtherTheory
