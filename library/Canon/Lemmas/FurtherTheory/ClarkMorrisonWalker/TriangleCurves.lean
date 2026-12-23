/-
The boundary curves in the hole of a third move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCurves
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleCodes

/-!
# The curves in the hole of a third move

Between any two states of the two sides of a third move that show one picture there are seams on the
strands whose sides make as many curves as least Euler characteristic needs, and so there are from
the straight state to the state with the circle of either side.

## Main results

* `FurtherTheory.exists_holeCurves`, `FurtherTheory.exists_isMinimal_circle`.
-/

noncomputable section

namespace FurtherTheory

open BarNatan _root_.ClarkMorrisonWalker _root_.ClarkMorrisonWalker.Triangle Sum Relation
open BarNatan.OrientedTangleDiagram (triangleStart)

namespace TriangleCode

theorem dartOf_eq : ∀ a b c k p, dartOf (triangleStart a b c (inr ⟨k, 0⟩))
    (triangleStart a b c (inr ⟨k, 1⟩)) (!triangleStart a b c (inr ⟨k, p⟩))
    (triangleStart a b c (inr ⟨k, p + 1⟩)) = p := by
  decide +kernel

theorem start_dartOf : ∀ a b c k t s,
    let p := dartOf (triangleStart a b c (inr ⟨k, 0⟩)) (triangleStart a b c (inr ⟨k, 1⟩)) t s
    triangleStart a b c (inr ⟨k, p⟩) = !t ∧ triangleStart a b c (inr ⟨k, p + 1⟩) = s := by
  decide +kernel

section Curves

variable {a b c : Bool} {L : Bool → OrientedTangleDiagram [a, b, c, !a, !b, !c]}
  (e : ∀ i, Fin 3 ≃ Fin (L i).numCrossings)

/-- A point of two triangles as one of two diagrams with numbered crossings. -/
def sidePoint (x : SidePoint) : DiskPoint (L false) (L true) :=
  match x with
  | (false, x) => inl (pointNo (e false) x)
  | (true, x) => inr (pointNo (e true) x)

/-- A mark of two triangles as one of two diagrams with numbered crossings. -/
def sideMark (m : SideMark) : HoleMark (L false) (L true) :=
  match m with
  | (false, k, t) => inl (e false k, t)
  | (true, k, t) => inr (e true k, t)

/-- A point of two diagrams as one of two triangles. -/
def ofDisk (x : DiskPoint (L false) (L true)) : SidePoint :=
  x.elim (fun x => (false, pointNo (e false).symm x)) fun x => (true, pointNo (e true).symm x)

/-- The seams of a code. -/
def codeSeams (n : ℕ) (m : HoleMark (L false) (L true)) : HoleMark (L false) (L true) :=
  sideMark e (codeMate n (m.elim (fun m => (false, (e false).symm m.1, m.2))
    fun m => (true, (e true).symm m.1, m.2)))

/-- The code belongs to the directions and to two smoothed diagrams, below and above, that are
sides of the move. -/
structure IsCodeOf (n : ℕ) (v : ∀ i, (L i).State) : Prop where
  mem : n ∈ curveCodes
  start k p : codeStart n k p = triangleStart a b c (inr ⟨k, p⟩)
  marked i k : codeMarked n i k = isAgainst a b c (codeState n i) k
  side i : IsMoveSide (codeSide n i) (codeState n i) (L i) (v i) (e i).symm

variable {e} {v : ∀ i, (L i).State} {n : ℕ}

theorem sidePoint_ofDisk (x : DiskPoint (L false) (L true)) : sidePoint e (ofDisk e x) = x := by
  rcases x with (q | x) | (q | x) <;> simp [sidePoint, ofDisk]

theorem ofDisk_sidePoint (x : SidePoint) : ofDisk e (sidePoint e x) = x := by
  obtain ⟨_ | _, q | x⟩ := x <;> simp [sidePoint, ofDisk]

theorem exists_sideMark (m : HoleMark (L false) (L true)) : ∃ m', sideMark e m' = m := by
  rcases m with m | m
  exacts [⟨(false, (e false).symm m.1, m.2), by simp [sideMark]⟩,
    ⟨(true, (e true).symm m.1, m.2), by simp [sideMark]⟩]

theorem codeSeams_sideMark (n : ℕ) (m : SideMark) :
    codeSeams e n (sideMark e m) = sideMark e (codeMate n m) := by
  obtain ⟨_ | _, k, t⟩ := m <;> simp [codeSeams, sideMark]

namespace IsCodeOf

variable (hn : IsCodeOf e n v)

include hn

theorem isPresentMark (m : SideMark) :
    IsPresentMark (L false) (L true) (v false) (v true) (sideMark e m) ↔
      codeMarked n m.1 m.2.1 = true := by
  rw [hn.marked]
  have key := fun i k => (hn.side i).isAgainst_eq (e i k)
  simp only [Equiv.symm_apply_apply] at key
  obtain ⟨_ | _, k, t⟩ := m
  exacts [(key false k).symm, (key true k).symm]

theorem start_eq (i : Bool) (k : Fin 3) (p : Fin 4) :
    (L i).start (inr ⟨e i k, p⟩) = codeStart n k p := by
  rw [(hn.side i).start, Equiv.symm_apply_apply, hn.start]

theorem liesAtDart_markDart {m : SideMark} (hm : codeMarked n m.1 m.2.1 = true) (s : Bool) :
    LiesAtDart _ _ (v false) (v true) (sideMark e m) (sidePoint e (markDart n m s)) ∧
      dartSide _ _ (sidePoint e (markDart n m s)) = s := by
  have key := start_dartOf a b c m.2.1 m.2.2 s
  simp only [← hn.start] at key
  have hm' := (hn.isPresentMark m).2 hm
  obtain ⟨_ | _, k, t⟩ := m
  exacts [⟨⟨hm', _, rfl, (hn.start_eq false k _).trans key.1⟩, (hn.start_eq false k _).trans key.2⟩,
    ⟨⟨hm', _, rfl, (hn.start_eq true k _).trans key.1⟩, (hn.start_eq true k _).trans key.2⟩]

theorem eq_markDart {m : SideMark} {x}
    (hx : LiesAtDart _ _ (v false) (v true) (sideMark e m) x) :
    codeMarked n m.1 m.2.1 = true ∧ x = sidePoint e (markDart n m (dartSide _ _ x)) := by
  have key : ∀ k p t, codeStart n k p = !t →
      p = dartOf (codeStart n k 0) (codeStart n k 1) t (codeStart n k (p + 1)) := by
    intro k p t ht
    obtain rfl : t = !codeStart n k p := by rw [ht, Bool.not_not]
    simp only [hn.start]
    exact (dartOf_eq a b c k p).symm
  rw [← hn.isPresentMark]
  obtain ⟨_ | _, k, t⟩ := m
  · obtain ⟨hd, p, rfl, hp⟩ := hx
    refine ⟨hd, congrArg (fun p => sidePoint e (false, inr ⟨k, p⟩)) ?_⟩
    exact (key k p t ((hn.start_eq false k p).symm.trans hp)).trans
      (congrArg _ (hn.start_eq false k (p + 1)).symm)
  · obtain ⟨hd, p, rfl, hp⟩ := hx
    refine ⟨hd, congrArg (fun p => sidePoint e (true, inr ⟨k, p⟩)) ?_⟩
    exact (key k p t ((hn.start_eq true k p).symm.trans hp)).trans
      (congrArg _ (hn.start_eq true k (p + 1)).symm)

theorem smoothing_eq (i : Bool) (k : Fin 3) (p : Fin 4) :
    (crossingSmoothing ((L i).oddOver (e i k)) (v i (e i k))).pair p =
      turn (codeState n i k) p := by
  rw [(hn.side i).turn, Equiv.symm_apply_apply]

/-- From a dart at a crossing the curve goes on to the next one. -/
theorem curveStep_codeCross (i k p) :
    CurveStep _ _ (v false) (v true) (codeSeams e n) (sidePoint e (i, inr ⟨k, p⟩))
      (sidePoint e (codeCross n i k p)) := by
  unfold codeCross
  cases hm : codeMarked n i k
  · have hd := mt (hn.isPresentMark (i, k, false)).1 (Bool.eq_false_iff.1 hm)
    rw [cond_false, ← hn.smoothing_eq]
    cases i
    exacts [.smooth _ p hd, .smooth' _ p hd]
  · rw [cond_true]
    obtain ⟨hx, hs⟩ := hn.liesAtDart_markDart (m := (i, k, !codeStart n k p)) hm
      (codeStart n k (p + 1))
    obtain ⟨hy, hs'⟩ := hn.liesAtDart_markDart (codeMate_codeMate n hn.mem i k _ hm).1
      (codeStart n k (p + 1))
    have hp : markDart n (i, k, !codeStart n k p) (codeStart n k (p + 1)) = (i, inr ⟨k, p⟩) := by
      refine congrArg (fun p => ((i, inr ⟨k, p⟩) : SidePoint)) ?_
      simp only [hn.start]
      exact dartOf_eq a b c k p
    rw [hp] at hx hs
    rw [← codeSeams_sideMark] at hy
    exact .seam _ _ _ hx hy (hs.trans hs'.symm)

theorem pair_eq (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    (L i).arcs.pair (pointNo (e i) x) = pointNo (e i) ((sideArcs (codeSide n i)).pair x) := by
  have key : ∀ {n m : ℕ} (f : Fin n ≃ Fin m) (x), pointNo f.symm (pointNo f x) = x := by
    rintro _ _ f (q | x) <;> simp
  have := congrArg (pointNo (e i)) ((hn.side i).pair (pointNo (e i) x))
  rw [key] at this
  exact (key (e i).symm _).symm.trans this

omit hn in
theorem codeCurve_pair (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    codeCurve n (i, (sideArcs (codeSide n i)).pair x) = codeCurve n (i, x) := by
  unfold codeCurve
  rw [arcNo_pair]

theorem curveStep_pair (i : Bool) (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    CurveStep _ _ (v false) (v true) (codeSeams e n) (sidePoint e (i, x))
      (sidePoint e (i, (sideArcs (codeSide n i)).pair x)) := by
  cases i
  · have := CurveStep.arc (L := L false) (L' := L true) (v := v false) (w := v true)
      (mate := codeSeams e n) (pointNo (e false) x)
    rwa [hn.pair_eq] at this
  · have := CurveStep.arc' (L := L false) (L' := L true) (v := v false) (w := v true)
      (mate := codeSeams e n) (pointNo (e true) x)
    rwa [hn.pair_eq] at this

/-- Each point is on the curve of its base. -/
theorem eqvGen_codeBase (x : SidePoint) :
    EqvGen (CurveStep _ _ (v false) (v true) (codeSeams e n)) (sidePoint e x)
      (sidePoint e (codeBase n (codeCurve n x))) := by
  induction hd : codeDist n x using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    obtain ⟨i, x⟩ := x
    have step : ∀ z : Σ _ : Fin 3, Fin 4, codeDist n (codeCross n i z.1 z.2) + 1 = d →
        codeCurve n (i, inr z) = codeCurve n (i, x) →
        EqvGen (CurveStep _ _ (v false) (v true) (codeSeams e n))
          (sidePoint e (i, inr z)) (sidePoint e (codeBase n (codeCurve n (i, x)))) := by
      rintro ⟨k, p⟩ hz hx
      have := ih _ (Nat.lt_of_succ_le hz.le) (codeCross n i k p) rfl
      rw [codeCurve_codeCross n hn.mem, hx] at this
      exact .trans _ _ _ (.rel _ _ (hn.curveStep_codeCross i k p)) this
    have pair := EqvGen.rel _ _ (hn.curveStep_pair i x)
    have key := (codeDist_eq n hn.mem i x).2
    simp only at key
    split_ifs at key with h₀
    · rcases key with h₁ | h₁ <;> rw [h₁]
      exacts [.refl _, pair]
    · rcases Eq.mp (Bool.or_eq_true _ _) key with h₁ | h₁
      · rcases x with q | z
        exacts [absurd h₁ Bool.false_ne_true, step z ((Nat.eq_of_beq_eq_true h₁).trans hd) rfl]
      · have hc := codeCurve_pair (n := n) i x
        generalize (sideArcs (codeSide n i)).pair x = y at *
        rcases y with q | z
        exacts [absurd h₁ Bool.false_ne_true,
          .trans _ _ _ pair (step z ((Nat.eq_of_beq_eq_true h₁).trans hd) hc)]

theorem eqvGen {x y : SidePoint} (hxy : codeCurve n x = codeCurve n y) :
    EqvGen (CurveStep _ _ (v false) (v true) (codeSeams e n)) (sidePoint e x) (sidePoint e y) :=
  .trans _ _ _ (hn.eqvGen_codeBase x) (hxy ▸ .symm _ _ (hn.eqvGen_codeBase y))

theorem eqvGen_codeStrand (x : SidePoint) :
    EqvGen (StrandStep _ _ (v false) (v true)) (sidePoint e x) (sidePoint e (codeStrand n x)) := by
  obtain ⟨i, x⟩ := x
  have pair : EqvGen (StrandStep _ _ (v false) (v true)) (sidePoint e (i, x))
      (sidePoint e (i, (sideArcs (codeSide n i)).pair x)) := by
    cases i
    · have := StrandStep.arc (L := L false) (L' := L true) (v := v false) (w := v true)
        (pointNo (e false) x)
      rw [hn.pair_eq] at this
      exact .rel _ _ this
    · have := StrandStep.arc' (L := L false) (L' := L true) (v := v false) (w := v true)
        (pointNo (e true) x)
      rw [hn.pair_eq] at this
      exact .rel _ _ this
  refine .trans _ _ _ pair ?_
  unfold codeStrand
  generalize (sideArcs (codeSide n i)).pair x = y
  rcases y with q | ⟨k, p⟩
  · cases i
    exacts [.rel _ _ (StrandStep.glue (L := L false) (L' := L true) q),
      .symm _ _ (.rel _ _ (StrandStep.glue (L := L false) (L' := L true) q))]
  · show EqvGen _ _ (sidePoint e (i, inr ⟨k, turn (codeState n i k) p⟩))
    rw [← hn.smoothing_eq]
    cases i
    exacts [.rel _ _ (StrandStep.smooth (L := L false) (L' := L true) _ p),
      .rel _ _ (StrandStep.smooth' (L := L false) (L' := L true) _ p)]

/-- A strand leads from a point to a mark. -/
theorem exists_liesAtDart {m : SideMark} (hm : codeMarked n m.1 m.2.1 = true) :
    ∀ (k : ℕ) (x : SidePoint), codeReaches n m k x = true →
      ∃ y, LiesAtDart _ _ (v false) (v true) (sideMark e m) y ∧
        EqvGen (StrandStep _ _ (v false) (v true)) (sidePoint e x) y
  | 0, _, hx => absurd hx Bool.false_ne_true
  | k + 1, x, hx => by
    rcases Eq.mp (Bool.or_eq_true _ _) hx with hx | hx
    · obtain ⟨i, q | ⟨l, p⟩⟩ := x
      · exact absurd hx Bool.false_ne_true
      · obtain ⟨j, l', t⟩ := m
        simp only [Sum.elim_inr, Bool.and_eq_true, beq_iff_eq] at hx
        obtain ⟨⟨rfl, hl⟩, ht⟩ := hx
        obtain rfl := Fin.ext (Nat.eq_of_beq_eq_true hl)
        have hm' := (hn.isPresentMark (i, l, t)).2 hm
        have hp := (hn.start_eq i l p).trans ht
        refine ⟨_, ?_, .refl _⟩
        cases i
        exacts [⟨hm', p, rfl, hp⟩, ⟨hm', p, rfl, hp⟩]
    · obtain ⟨y, hy, hxy⟩ := exists_liesAtDart hm k _ ((pointThen_eq _ _).symm.trans hx)
      exact ⟨y, hy, .trans _ _ _ (hn.eqvGen_codeStrand x) hxy⟩

theorem staysOnStrands : StaysOnStrands _ _ (v false) (v true) (codeSeams e n) := by
  intro m x hx
  obtain ⟨m, rfl⟩ := exists_sideMark (e := e) m
  obtain ⟨hm, hx'⟩ := hn.eq_markDart hx
  rw [codeSeams_sideMark, hx']
  exact hn.exists_liesAtDart (codeMate_codeMate n hn.mem _ _ _ hm).1 18 _
    (codeReaches_codeMate n hn.mem _ _ _ hm _)

theorem codeCurve_turn {i : Bool} {k : Fin 3} {p : Fin 4}
    (hk : ¬IsPresentMark _ _ (v false) (v true) (sideMark e (i, k, false))) :
    codeCurve n (i, inr ⟨k, turn (codeState n i k) p⟩) = codeCurve n (i, inr ⟨k, p⟩) := by
  have := codeCurve_codeCross n hn.mem i k p
  rwa [codeCross, Bool.eq_false_iff.2 (mt (hn.isPresentMark (i, k, false)).2 hk),
    cond_false] at this

/-- The number of the curve is constant along the curves. -/
theorem codeCurve_eq {x y} (hxy : CurveStep _ _ (v false) (v true) (codeSeams e n) x y) :
    codeCurve n (ofDisk e x) = codeCurve n (ofDisk e y) := by
  cases hxy with
  | arc x =>
    have := congrArg (fun y => codeCurve n (false, y)) ((hn.side false).pair x)
    exact (this.trans (codeCurve_pair false _)).symm
  | arc' x =>
    have := congrArg (fun y => codeCurve n (true, y)) ((hn.side true).pair x)
    exact (this.trans (codeCurve_pair true _)).symm
  | smooth k p hk =>
    obtain ⟨k, rfl⟩ := (e false).surjective k
    rw [hn.smoothing_eq]
    simp only [ofDisk, Sum.elim_inl, Sum.map_inr, Equiv.symm_apply_apply]
    exact (hn.codeCurve_turn (i := false) hk).symm
  | smooth' k p hk =>
    obtain ⟨k, rfl⟩ := (e true).surjective k
    rw [hn.smoothing_eq]
    simp only [ofDisk, Sum.elim_inr, Sum.map_inr, Equiv.symm_apply_apply]
    exact (hn.codeCurve_turn (i := true) hk).symm
  | seam m x y hx hy hs =>
    obtain ⟨m, rfl⟩ := exists_sideMark (e := e) m
    rw [codeSeams_sideMark] at hy
    obtain ⟨hm, hx'⟩ := hn.eq_markDart hx
    rw [hx', (hn.eq_markDart hy).2, ofDisk_sidePoint, ofDisk_sidePoint, ← hs]
    have := codeCurve_codeCross n hn.mem m.1 m.2.1
      (dartOf (codeStart n m.2.1 0) (codeStart n m.2.1 1) m.2.2 (dartSide _ _ x))
    have key := start_dartOf a b c m.2.1 m.2.2 (dartSide _ _ x)
    simp only [← hn.start] at key
    rw [codeCross, hm, cond_true, key.1, key.2, Bool.not_not] at this
    exact this.symm

theorem card_eq (i : Bool) : Nat.card {k // IsDisorientedIn (L i) (v i) k} =
    (Finset.univ.filter fun k => codeMarked n i k = true).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr ((e i).subtypeEquiv fun k => ?_)).symm
  cases i
  exacts [(hn.isPresentMark (false, k, false)).symm, (hn.isPresentMark (true, k, false)).symm]

end IsCodeOf

/-- The end or the closed curve with a number. -/
def curveOf (n l : ℕ) : Fin 6 ⊕ Fin (digit n 48) :=
  if h : l < 6 then inl ⟨l, h⟩ else if h : l - 6 < digit n 48 then inr ⟨l - 6, h⟩ else inl 0

theorem curveOf_val (q : Fin 6) : curveOf n q = inl q := dif_pos q.2

/-- The seams of a code with the course of their curves. -/
def IsCodeOf.turningCurves (hn : IsCodeOf e n v) :
    TurningCurves (L false) (L true) (v false) (v true) (codeSeams e n) where
  stays := hn.staysOnStrands
  mate_mate m hm := by
    obtain ⟨m, rfl⟩ := exists_sideMark (e := e) m
    rw [codeSeams_sideMark, codeSeams_sideMark,
      (codeMate_codeMate n hn.mem _ _ _ ((hn.isPresentMark m).1 hm)).2.1]
  enters_mate m hm := by
    obtain ⟨m, rfl⟩ := exists_sideMark (e := e) m
    have enters : ∀ m, markEnters _ _ (sideMark e m) = (m.1 ^^ m.2.2) := by
      rintro ⟨_ | _, k, _ | _⟩ <;> rfl
    rw [codeSeams_sideMark, enters, enters]
    exact (codeMate_codeMate n hn.mem _ _ _ ((hn.isPresentMark m).1 hm)).2.2
  turn := codeTurn n false
  turn' := codeTurn n true
  turn_turn q := (codeTurn_codeTurn n hn.mem false q).1
  turn'_turn' q := (codeTurn_codeTurn n hn.mem true q).1
  turn_eq_iff q := (codeTurn_codeTurn n hn.mem false q).2.1
  eqvGen_of_turn_eq q hq := by
    have := (codeTurn_codeTurn n hn.mem false q).2.2.1
    rw [if_pos hq] at this
    exact hn.eqvGen (x := (false, inl q)) (y := (true, inl q)) this.symm
  eqvGen_of_turn_ne q hq := by
    have h₀ := (codeTurn_codeTurn n hn.mem false q).2
    have h₁ := (codeTurn_codeTurn n hn.mem true q).2.2.1
    have hq' : codeTurn n true q ≠ q := mt h₀.1.2 hq
    rw [if_neg hq] at h₀
    rw [if_neg hq'] at h₁
    exact ⟨hn.eqvGen (x := (false, inl q)) (y := (false, inl _)) h₀.2.1.symm,
      hn.eqvGen (x := (true, inl q)) (y := (true, inl _)) h₁.symm⟩
  closed := digit n 48
  base j := sidePoint e (codeClosed n j)
  exists_eqvGen x := by
    have key := hn.eqvGen_codeBase (ofDisk e x)
    have hlt : codeCurve n (ofDisk e x) < 6 + digit n 48 := (codeDist_eq n hn.mem _ _).1
    rw [sidePoint_ofDisk, codeBase] at key
    cases hl : Nat.ble 6 (codeCurve n (ofDisk e x)) <;> rw [hl] at key
    · left
      rw [cond_false] at key
      cases hb : !(codeCurve n (false, inl (Fin.ofNat 6 (codeCurve n (ofDisk e x))))).beq
          (codeCurve n (ofDisk e x)) <;> rw [hb] at key
      exacts [⟨_, .inl key⟩, ⟨_, .inr key⟩]
    · have := Nat.le_of_ble_eq_true hl
      exact .inr ⟨⟨codeCurve n (ofDisk e x) - 6, by omega⟩, key⟩
  region x := curveOf n (codeCurve n (ofDisk e x))
  region_step x y hxy := congrArg (curveOf n) (hn.codeCurve_eq hxy)
  region_base j := by
    rw [ofDisk_sidePoint, codeCurve_codeClosed n hn.mem j j.2]
    simp [curveOf]
  region_end q := by
    have key := fun i => (codeTurn_codeTurn n hn.mem i q).2.2.2.imp
      (fun h => (congrArg (curveOf n) h).trans (curveOf_val q))
      (fun h => (congrArg (curveOf n) h).trans (curveOf_val _))
    exact ⟨key false, key true⟩

theorem IsCodeOf.card_add (hn : IsCodeOf e n v) :
    2 * (Nat.card {k // IsDisorientedIn (L false) (v false) k} +
      Nat.card {k // IsDisorientedIn (L true) (v true) k}) = (codeCounts n).1 := by
  rw [hn.card_eq, hn.card_eq]
  rfl

theorem card_codeTurn : Nat.card {q // codeTurn n false q = q} + 2 * digit n 48 =
    (codeCounts n).2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The curves of a code that turn back alike below and above. -/
def IsCodeOf.holeCurves (hn : IsCodeOf e n v) (ht : ∀ q, codeTurn n true q = codeTurn n false q)
    (hc : (codeCounts n).1 ≤ (codeCounts n).2) :
    HoleCurves (L false) (L true) (v false) (v true) (codeSeams e n) where
  __ := hn.turningCurves
  turn'_eq := funext ht
  two_mul_card_le := hn.card_add.trans_le (hc.trans_eq card_codeTurn.symm)

end Curves

section Move

variable {h : Equiv.Perm (Fin 3)} {a b c : Bool}

/-- The triangle below, before the move, or that above, the side `i`. -/
abbrev sideOf (h : Equiv.Perm (Fin 3)) (a b c i j : Bool) :
    OrientedTangleDiagram [a, b, c, !a, !b, !c] :=
  (moveSide h a b c (j && i)).1

theorem isCodeOf {i : Bool} {v : ∀ j, (sideOf h a b c i j).State} {n : ℕ} (hn : n ∈ curveCodes)
    (hi : codeSide n true = i)
    (hd : codeDirection n 0 = a ∧ codeDirection n 1 = b ∧ codeDirection n 2 = c)
    (hv : ∀ j, codeState n j = sideState (j && i) (v j)) :
    IsCodeOf (fun j => (crossingNo (h := h) (a := a) (b := b) (c := c) (j && i)).symm) n v := by
  obtain ⟨rfl, rfl, rfl⟩ := hd
  refine ⟨hn, codeStart_eq n hn, codeMarked_eq n hn, fun j => ?_⟩
  have hj : codeSide n j = (j && i) := by
    cases j
    exacts [rfl, hi]
  rw [hj, hv]
  exact isMoveSide_moveSide _ _

end Move

end TriangleCode

open TriangleCode

/-- **The curves in the hole of a third move**: between states of the two sides with one picture
there are seams on the strands with as many curves as least Euler characteristic needs. -/
theorem exists_holeCurves {h : Equiv.Perm (Fin 3)} {a b c : Bool}
    {u : (moveSide h a b c false).1.State} {w : (moveSide h a b c true).1.State}
    (hp : ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1 u w) : ∃ mate,
      Nonempty (HoleCurves (moveSide h a b c false).1 (moveSide h a b c true).1 u w mate) := by
  obtain ⟨e, l⟩ := smoothing_moveSide false u
  obtain ⟨e', l'⟩ := smoothing_moveSide true w
  obtain ⟨n, hn, hd, hs⟩ := exists_mem_slideCodes _ _
    (fun q => (e q).symm.trans ((congrFun hp.1 q).trans (e' q)))
    (l.symm.trans (Fintype.card_eq_zero_iff.2 hp.2.1))
    (l'.symm.trans (Fintype.card_eq_zero_iff.2 hp.2.2)) a b c
  let v : ∀ i, (sideOf h a b c true i).State := fun | false => u | true => w
  have hv : ∀ j, codeState n j = sideState (j && true) (v j) := by
    rintro (_ | _)
    exacts [funext fun k => (hs k).1, funext fun k => (hs k).2]
  obtain ⟨ht, hc⟩ := codeCounts_le n hn
  exact ⟨_, ⟨(isCodeOf (List.mem_append_left _ hn) (codeSide_eq n hn) hd hv).holeCurves ht hc⟩⟩

/-- **The curves from the straight state to the state with the circle**, on either side of the
move, are minimal for some seams on the strands. -/
theorem exists_isMinimal_circle {h : Equiv.Perm (Fin 3)} {a b c : Bool} (i : Bool)
    {u : (moveSide h a b c false).1.State} {w : (moveSide h a b c i).1.State}
    (hu : u = straightState h) (hw : ∀ k, w k = triangleCircle (heights h) (crossingNo i k)) :
    ∃ mate, ∃ C : TurningCurves (moveSide h a b c false).1 (moveSide h a b c i).1 u w mate,
      C.IsMinimal := by
  obtain ⟨n, hn, hi, hd, hs⟩ := exists_mem_circleCodes h i a b c
  let v : ∀ j, (sideOf h a b c i j).State := fun | false => u | true => w
  have hv : ∀ j, codeState n j = sideState (j && i) (v j) := by
    rintro (_ | _)
    · exact (funext (hs false)).trans (congrArg (TangleDiagram.triangle h).overState hu.symm)
    · refine (funext (hs true)).trans ?_
      cases i
      exacts [congrArg (TangleDiagram.triangle h).overState (funext hw).symm,
        congrArg (TangleDiagram.triangle' h).overState (funext hw).symm]
  have hC := isCodeOf (List.mem_append_right _ hn) hi hd hv
  refine ⟨_, hC.turningCurves, ?_⟩
  rcases codeCounts_le_or n hn with ⟨ht, hc⟩ | ⟨h₁, h₂, hc⟩
  · exact .inl ⟨hC.holeCurves ht hc, rfl⟩
  · exact .inr ⟨h₁, h₂, (Nat.add_le_add_right hC.card_add.le 2).trans
      (hc.trans_eq card_codeTurn.symm)⟩

end FurtherTheory
