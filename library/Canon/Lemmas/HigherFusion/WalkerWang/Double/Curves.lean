import Canon.Lemmas.HigherFusion.WalkerWang.Double.Selection
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.StartKernel

/-!
# Selected curves in the doubled graph

If the selected curves pass only vertices in `U`, their points lie on inner edges and at vertices
in `U`, so they are curves on the doubled graph, in the copy of the graph itself.

## Main definitions

* `HigherFusion.WalkerWang.doubledPoint`: the old point of a new one.
* `HigherFusion.WalkerWang.doubledCurves`: the selected curves on the doubled graph.

## Main results

* `HigherFusion.WalkerWang.map_loop_doubledCurves`: their loops are the old loops.
* `HigherFusion.WalkerWang.loopSteps_doubledCurves`: the moving end takes the same steps.
-/

open CombinatorialMapB LatticeConjectures

namespace HigherFusion.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (Pr : P → Prop)
  (b : {dir : E → D // Γ.IsBranching dir}) (U : Finset V)

/-- The selected points on the middle of an edge of the doubled graph. -/
noncomputable def doubledMid (x : E × Bool) (top : Bool) : ℕ :=
  if x.2 = false ∧ Inner b U x.1 then (sideSelection L Pr (b.1 x.1) false top).card else 0

/-- The selected points on a corner of the doubled graph. -/
noncomputable def doubledCorner (x : D × Bool) : ℕ :=
  if x.2 then 0 else (sideSelection L Pr x.1 true true).card

/-- The points of the selected curves on the doubled graph. -/
abbrev DoubledSidePoint : Type u :=
  (doubled b U L.trivalent).SidePoint (doubledMid L Pr b U) (doubledCorner L Pr)

variable {L Pr b U} (hU : ∀ r, Pr r → L.plaquetteVertices r ⊆ U)
include hU

/-- A selected point is at a vertex in `U`. -/
theorem vert_mem_of_selected {x : Γ.SidePoint L.mid L.corner} (h : Selected L Pr x) :
    Γ.vert x.1 ∈ U := by
  obtain ⟨r, hr, hv⟩ := h.exists_vert_mem
  exact hU r hr hv

/-- An edge with a selected point on its middle is inner. -/
theorem inner_of_selected {x : Γ.SidePoint L.mid L.corner} (h : Selected L Pr x)
    (hx : x.2.1 = false) : Inner b U (Γ.edge x.1) :=
  (inner_edge_iff x.1).2 ⟨vert_mem_of_selected hU h,
    joinPoint_dart_of_mid hx ▸ vert_mem_of_selected hU h.join⟩

/-- The new sides of the copy of the graph carry the selected points. -/
theorem sidePoints_front (d : D) (c top : Bool) :
    (doubled b U L.trivalent).sidePoints (doubledMid L Pr b U) (doubledCorner L Pr) (d, false) c top
      = (sideSelection L Pr d c top).card := by
  cases c
  · simp only [sidePoints, cond_false, doubledMid, doubled, doubleEdge]
    by_cases h : Inner b U (Γ.edge d)
    · simp only [h, and_self, if_true]
      rcases eq_dir_or_eq_flip_dir b d with hd | ⟨-, hd⟩
      · rw [hd]
      · conv_rhs => rw [← hd]
        exact card_sideSelection_flip _ top
    · simp only [h, and_false, if_false]
      refine (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i hi => h ?_)).symm
      exact inner_of_selected hU (mem_sideSelection.1 hi) rfl
  · simp [sidePoints, doubledCorner]
    exact (card_sideSelection_corner d top).symm

omit hU in
/-- The mirror carries no points. -/
theorem sidePoints_back (d : D) (c top : Bool) :
    (doubled b U L.trivalent).sidePoints (doubledMid L Pr b U) (doubledCorner L Pr) (d, true) c top
      = 0 := by
  cases c
  · by_cases h : Inner b U (Γ.edge d) <;> simp [sidePoints, doubledMid, doubled, doubleEdge, h]
  · simp [sidePoints, doubledCorner]

/-- The old point of a point on the doubled graph. -/
noncomputable def doubledPoint : DoubledSidePoint L Pr b U → Γ.SidePoint L.mid L.corner
  | ⟨(d, false), c, top, j⟩ =>
    selectedPoint L Pr d c top (Fin.cast (sidePoints_front hU d c top) j)
  | ⟨(d, true), c, top, j⟩ => Fin.elim0 (Fin.cast (sidePoints_back d c top) j)

/-- A new point has the dart, the side and the sheet of the old one. -/
theorem doubledPoint_spec (x : DoubledSidePoint L Pr b U) :
    x.1 = ((doubledPoint hU x).1, false) ∧ x.2.1 = (doubledPoint hU x).2.1 ∧
      x.2.2.1 = (doubledPoint hU x).2.2.1 := by
  obtain ⟨⟨d, _ | _⟩, c, top, j⟩ := x
  · exact ⟨rfl, rfl, rfl⟩
  · exact Fin.elim0 (Fin.cast (sidePoints_back d c top) j)

/-- Old points of new points are selected. -/
theorem selected_doubledPoint : ∀ x : DoubledSidePoint L Pr b U,
    Selected L Pr (doubledPoint hU x)
  | ⟨(_, false), _, _, _⟩ => selected_selectedPoint _ _ _ _
  | ⟨(d, true), c, top, j⟩ => Fin.elim0 (Fin.cast (sidePoints_back d c top) j)

/-- Within one side the old numbers are in the new order. -/
theorem doubledPoint_index_lt_iff {x y : DoubledSidePoint L Pr b U}
    (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1) :
    (x.2.2.2 : ℕ) < y.2.2.2 ↔
      ((doubledPoint hU x).2.2.2 : ℕ) < (doubledPoint hU y).2.2.2 := by
  obtain ⟨⟨d, _ | _⟩, c, top, i⟩ := x
  · obtain ⟨_, _, _, j⟩ := y
    dsimp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact (((sideSelection L Pr d c top).orderEmbOfFin rfl).lt_iff_lt
      (a := Fin.cast (sidePoints_front hU d c top) i)
      (b := Fin.cast (sidePoints_front hU d c top) j)).symm
  · exact Fin.elim0 (Fin.cast (sidePoints_back d c top) i)

/-- Different new points are different old points. -/
theorem doubledPoint_injective : Function.Injective (doubledPoint hU (b := b)) := by
  intro x y h
  obtain ⟨a₁, a₂, a₃⟩ := doubledPoint_spec hU x
  obtain ⟨c₁, c₂, c₃⟩ := doubledPoint_spec hU y
  have h₁ : x.1 = y.1 := by rw [a₁, c₁, h]
  have h₂ : x.2.1 = y.2.1 := by rw [a₂, c₂, h]
  have h₃ : x.2.2.1 = y.2.2.1 := by rw [a₃, c₃, h]
  have h₄ := doubledPoint_index_lt_iff hU h₁ h₂ h₃
  have h₅ := doubledPoint_index_lt_iff hU h₁.symm h₂.symm h₃.symm
  rw [h] at h₄ h₅
  simp only [lt_self_iff_false, iff_false, not_lt] at h₄ h₅
  obtain ⟨_, _, _, i⟩ := x
  obtain ⟨_, _, _, j⟩ := y
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rw [show i = j from Fin.ext (le_antisymm h₅ h₄)]

/-- The two sides of a new point are the two sides of the old one. -/
theorem doubledPoint_joinPoint : ∀ x : DoubledSidePoint L Pr b U,
    doubledPoint hU (joinPoint x) = joinPoint (doubledPoint hU x)
  | ⟨(d, true), c, top, j⟩ => Fin.elim0 (Fin.cast (sidePoints_back d c top) j)
  | ⟨(d, false), true, top, j⟩ => by
    rw [show doubledPoint hU ⟨(d, false), true, top, j⟩ =
      selectedPoint L Pr d true top (Fin.cast (sidePoints_front hU d true top) j) from rfl,
      joinPoint_selectedPoint_corner]
    exact congrArg (selectedPoint L Pr d true (!top)) (Fin.ext rfl)
  | ⟨(d, false), false, top, j⟩ => by
    have hi : Inner b U (Γ.edge d) := inner_of_selected hU
      (selected_selectedPoint d false top (Fin.cast (sidePoints_front hU d false top) j)) rfl
    have key : ∀ (d' : D × Bool) (h : d' = (Γ.flip d, false))
        (k : Fin ((doubled b U L.trivalent).sidePoints (doubledMid L Pr b U) (doubledCorner L Pr)
          d' false top)),
        doubledPoint hU ⟨d', false, top, k⟩ =
          selectedPoint L Pr (Γ.flip d) false top
            (Fin.cast ((h ▸ rfl : _ = (doubled b U L.trivalent).sidePoints (doubledMid L Pr b U)
              (doubledCorner L Pr) (Γ.flip d, false) false top).trans
                (sidePoints_front hU (Γ.flip d) false top)) k) := by
      rintro _ rfl k
      rfl
    rw [show doubledPoint hU ⟨(d, false), false, top, j⟩ =
      selectedPoint L Pr d false top (Fin.cast (sidePoints_front hU d false top) j) from rfl,
      joinPoint_selectedPoint_mid]
    refine (key _ (by simp [doubled, doubleFlip_apply, hi]) _).trans (congrArg _ (Fin.ext ?_))
    have h1 := sidePoints_front (b := b) hU d false top
    simp only [Fin.val_cast, Fin.val_rev]
    simp only [sidePoints, cond_false] at h1 ⊢
    omega

/-- The new points are the selected points. -/
noncomputable def doubledPointEquiv :
    DoubledSidePoint L Pr b U ≃ {x : Γ.SidePoint L.mid L.corner // Selected L Pr x} :=
  Equiv.ofBijective (fun x => ⟨doubledPoint hU x, selected_doubledPoint hU x⟩)
    ⟨fun _ _ h => doubledPoint_injective hU (congrArg Subtype.val h), fun x => by
      obtain ⟨j, hj⟩ := exists_selectedPoint_eq x.2
      exact ⟨⟨(x.1.1, false), x.1.2.1, x.1.2.2.1,
        Fin.cast (sidePoints_front hU _ _ _).symm j⟩, Subtype.ext hj⟩⟩

/-- The new point of a selected one lies over it. -/
theorem doubledPoint_symm (x : {x : Γ.SidePoint L.mid L.corner // Selected L Pr x}) :
    doubledPoint hU ((doubledPointEquiv (b := b) hU).symm x) = x.1 :=
  congrArg Subtype.val ((doubledPointEquiv hU).apply_symm_apply x)

/-- The chord at a new point. -/
noncomputable def doubledChord : Equiv.Perm (DoubledSidePoint L Pr b U) :=
  (doubledPointEquiv hU).trans
    ((L.chord.subtypePerm fun x => selected_chord x).trans (doubledPointEquiv hU).symm)

/-- The chord at a new point is the old chord. -/
theorem doubledPoint_doubledChord (x : DoubledSidePoint L Pr b U) :
    doubledPoint hU (doubledChord hU x) = L.chord (doubledPoint hU x) := by
  rw [doubledChord, Equiv.trans_apply, Equiv.trans_apply, doubledPoint_symm]
  rfl

/-- The passage to the next point lies over the old one. -/
theorem doubledPoint_next (x : DoubledSidePoint L Pr b U) (n : ℕ) :
    doubledPoint hU ((fun y => joinPoint (doubledChord hU y))^[n] x) =
      L.next^[n] (doubledPoint hU x) :=
  Function.Semiconj.iterate_right
    (fun y => by rw [doubledPoint_joinPoint, doubledPoint_doubledChord]; rfl) n x

/-- The vertices of two new points agree when those of the old points do. -/
theorem doubled_vert_eq_iff (x y : DoubledSidePoint L Pr b U) :
    (doubled b U L.trivalent).vert x.1 = (doubled b U L.trivalent).vert y.1 ↔
      Γ.vert (doubledPoint hU x).1 = Γ.vert (doubledPoint hU y).1 := by
  rw [(doubledPoint_spec hU x).1, (doubledPoint_spec hU y).1]
  simp [doubled]

/-- A chord passes as many legs as the old one. -/
theorem legsPassed_doubledPoint {x y : DoubledSidePoint L Pr b U} (h₃ : x.2.2.1 = y.2.2.1) :
    legsPassed x y = legsPassed (doubledPoint hU x) (doubledPoint hU y) := by
  obtain ⟨a₁, a₂, -⟩ := doubledPoint_spec hU x
  obtain ⟨c₁, c₂, -⟩ := doubledPoint_spec hU y
  unfold legsPassed
  refine if_ctx_congr ?_ (fun h => ?_) fun _ => if_congr ?_ rfl rfl
  · rw [a₁, c₁, Prod.mk.injEq]
    exact and_iff_left rfl
  · refine if_congr ?_ rfl rfl
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    refine or_congr (iff_of_eq (congrArg₂ (· < ·) c₂ a₂))
      ⟨fun h' => ⟨?_, ?_⟩, fun h' => ⟨?_, ?_⟩⟩
    · exact c₂.symm.trans (h'.1.trans a₂)
    · exact (doubledPoint_index_lt_iff hU (by rw [a₁, c₁, h]) h'.1 h₃.symm).1 h'.2
    · exact c₂.trans (h'.1.trans a₂.symm)
    · exact (doubledPoint_index_lt_iff hU (by rw [a₁, c₁, h])
        (c₂.trans (h'.1.trans a₂.symm))
        h₃.symm).2 h'.2
  · rw [a₁, c₁]
    simp [doubled, doubleRot]

/-- The order on the boundary of a hexagon is the old one. -/
theorem arcPosition_doubledPoint {x z w : DoubledSidePoint L Pr b U}
    (hz : x.2.2.1 = z.2.2.1) (hw : x.2.2.1 = w.2.2.1)
    (vz : (doubled b U L.trivalent).vert z.1 = (doubled b U L.trivalent).vert x.1)
    (vw : (doubled b U L.trivalent).vert w.1 = (doubled b U L.trivalent).vert x.1) :
    arcPosition x z < arcPosition x w ↔
      arcPosition (doubledPoint hU x) (doubledPoint hU z) <
        arcPosition (doubledPoint hU x) (doubledPoint hU w) := by
  obtain ⟨a₁, a₂, -⟩ := doubledPoint_spec hU z
  obtain ⟨c₁, c₂, -⟩ := doubledPoint_spec hU w
  have key : legsPassed x z = legsPassed x w → z.1 = w.1 := fun h => by
    rw [← (doubled_isTrivalent L.trivalent).rot_pow_legsPassed vz,
      ← (doubled_isTrivalent L.trivalent).rot_pow_legsPassed vw, h]
  simp only [arcPosition, Prod.Lex.toLex_lt_toLex]
  rw [← legsPassed_doubledPoint hU hz, ← legsPassed_doubledPoint hU hw]
  refine or_congr Iff.rfl (and_congr_right fun h =>
    or_congr (iff_of_eq (congrArg₂ (· < ·) a₂ c₂)) ?_)
  constructor
  · rintro ⟨h₂, h₄⟩
    exact ⟨a₂.symm.trans (h₂.trans c₂),
      (doubledPoint_index_lt_iff hU (key h) h₂ (hz.symm.trans hw)).1 h₄⟩
  · rintro ⟨h₂, h₄⟩
    have h₂' : z.2.1 = w.2.1 := a₂.trans (h₂.trans c₂.symm)
    exact ⟨h₂', (doubledPoint_index_lt_iff hU (key h) h₂' (hz.symm.trans hw)).2 h₄⟩

/-- The start of a selected curve on the doubled graph. -/
noncomputable def doubledStart (r : {r // Pr r}) : DoubledSidePoint L Pr b U :=
  (doubledPointEquiv hU).symm ⟨L.start r.1, selected_start r.2⟩

variable (b) in
/-- The selected curves on the doubled graph. -/
@[reducible]
noncomputable def doubledCurves : PlaquetteCurves (doubled b U L.trivalent) {r // Pr r} where
  trivalent := doubled_isTrivalent L.trivalent
  mid := doubledMid L Pr b U
  corner := doubledCorner L Pr
  chord := doubledChord hU
  start := doubledStart hU
  chord_chord x := doubledPoint_injective hU <| by
    rw [doubledPoint_doubledChord, doubledPoint_doubledChord, L.chord_chord]
  chord_ne x h := L.chord_ne (doubledPoint hU x) <| by
    rw [← doubledPoint_doubledChord, h]
  chord_vert x := by
    rw [doubled_vert_eq_iff hU, doubledPoint_doubledChord]
    exact L.chord_vert _
  chord_sheet x := by
    rw [(doubledPoint_spec hU x).2.2, (doubledPoint_spec hU (doubledChord hU x)).2.2,
      doubledPoint_doubledChord]
    exact L.chord_sheet _
  noncrossing x z hv ht hne hlt := by
    have hcx : x.2.2.1 = (doubledChord hU x).2.2.1 := by
      rw [(doubledPoint_spec hU x).2.2, (doubledPoint_spec hU (doubledChord hU x)).2.2,
        doubledPoint_doubledChord, L.chord_sheet]
    have hcz : x.2.2.1 = (doubledChord hU z).2.2.1 := by
      rw [← ht, (doubledPoint_spec hU z).2.2, (doubledPoint_spec hU (doubledChord hU z)).2.2,
        doubledPoint_doubledChord, L.chord_sheet]
    have hvx : (doubled b U L.trivalent).vert (doubledChord hU x).1 =
        (doubled b U L.trivalent).vert x.1 := by
      rw [doubled_vert_eq_iff hU, doubledPoint_doubledChord]
      exact L.chord_vert _
    have hvz : (doubled b U L.trivalent).vert (doubledChord hU z).1 =
        (doubled b U L.trivalent).vert x.1 := by
      rw [← hv, doubled_vert_eq_iff hU, doubledPoint_doubledChord]
      exact L.chord_vert _
    rw [arcPosition_doubledPoint hU ht.symm hcx hv hvx, doubledPoint_doubledChord] at hlt
    rw [arcPosition_doubledPoint hU hcz hcx hvz hvx, doubledPoint_doubledChord,
      doubledPoint_doubledChord]
    refine L.noncrossing _ _ ((doubled_vert_eq_iff hU _ _).1 hv) ?_
      (fun h => hne (doubledPoint_injective hU h)) hlt
    rw [← (doubledPoint_spec hU z).2.2, ← (doubledPoint_spec hU x).2.2, ht]
  start_mid r := by
    rw [(doubledPoint_spec hU (doubledStart hU r)).2.1, doubledStart, doubledPoint_symm]
    exact L.start_mid _
  cover x := by
    have key : ∀ (r : {r // Pr r}) (n : ℕ),
        ((fun y => joinPoint (doubledChord hU y))^[n] (doubledStart hU r) = x ∨
          (fun y => joinPoint (doubledChord hU y))^[n] (doubledStart hU r) = doubledChord hU x) ↔
        (L.next^[n] (L.start r.1) = doubledPoint hU x ∨
          L.next^[n] (L.start r.1) = L.chord (doubledPoint hU x)) := fun r n => by
      have h1 : doubledPoint (b := b) hU (doubledStart hU r) = L.start r.1 := by
        rw [doubledStart, doubledPoint_symm]
      rw [← (doubledPoint_injective hU).eq_iff, doubledPoint_next, h1,
        ← (doubledPoint_injective hU).eq_iff (b := doubledChord hU x), doubledPoint_next, h1,
        doubledPoint_doubledChord]
    obtain ⟨p, -, hu⟩ := L.cover (doubledPoint hU x)
    obtain ⟨r, hr, hs⟩ := selected_doubledPoint hU x
    have hs' : ∃ n, L.next^[n] (L.start r) = doubledPoint hU x ∨
        L.next^[n] (L.start r) = L.chord (doubledPoint hU x) := by
      rcases hs with h | h
      · obtain ⟨n, hn⟩ := L.mem_loop_iff_iterate.1 h
        exact ⟨n, Or.inl hn⟩
      · obtain ⟨n, hn⟩ := L.mem_loop_iff_iterate.1 h
        exact ⟨n, Or.inr hn⟩
    refine ⟨⟨r, hr⟩, hs'.imp fun n h => (key ⟨r, hr⟩ n).2 h, fun q hq => Subtype.ext ?_⟩
    obtain ⟨n, hn⟩ := hq
    exact (hu q.1 ⟨n, (key q n).1 hn⟩).trans (hu r hs').symm

/-- The first point of a new curve is that of the old one. -/
theorem doubledPoint_start (r : {r // Pr r}) :
    doubledPoint hU ((doubledCurves b hU).start r) = L.start r.1 :=
  doubledPoint_symm hU _

omit hU in
/-- Mapping a list of iterates along a map that commutes with the steps. -/
theorem map_iterate_of_semiconj {α β : Type*} {f : α → α} {g : β → β} {φ : α → β}
    (h : ∀ a, φ (f a) = g (φ a)) : ∀ (a : α) (n : ℕ),
    (List.iterate f a n).map φ = List.iterate g (φ a) n
  | _, 0 => rfl
  | a, n + 1 => by
    rw [List.iterate, List.map_cons, map_iterate_of_semiconj h, h, List.iterate]

/-- The loop of a selected curve is the old loop. -/
theorem map_loop_doubledCurves (r : {r // Pr r}) :
    ((doubledCurves b hU).loop r).map (doubledPoint hU) = L.loop r.1 := by
  have hn : ∀ a, doubledPoint hU ((doubledCurves b hU).next a) = L.next (doubledPoint hU a) :=
    fun a => doubledPoint_next hU a 1
  have hp : Function.minimalPeriod (doubledCurves b hU).next ((doubledCurves b hU).start r) =
      Function.minimalPeriod L.next (L.start r.1) := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← doubledPoint_start (b := b) hU r]
    exact (doubledPoint_injective hU).eq_iff.symm.trans (Eq.congr_left (doubledPoint_next hU _ n))
  rw [PlaquetteCurves.loop, PlaquetteCurves.loop, hp]
  exact (map_iterate_of_semiconj hn _ _).trans (by rw [doubledPoint_start])

omit hU in
/-- A step of the end in the copy of the graph. -/
def frontStep : LoopStep D → LoopStep (D × Bool) :=
  Sum.map (Sum.map (·, false) fun a => ((a.1, false), a.2.1, a.2.2)) id

/-- The tail of the edge of a new point is that of the old one. -/
theorem doubledBranching_dir_iff (x : DoubledSidePoint L Pr b U) :
    (doubledBranching b U L.trivalent).1 ((doubled b U L.trivalent).edge x.1) = x.1 ↔
      b.1 (Γ.edge (doubledPoint hU x).1) = (doubledPoint hU x).1 := by
  rw [(doubledPoint_spec hU x).1]
  exact (doubleDir_doubleEdge_eq_iff _ false).trans (by simp [Xor])

omit hU in
/-- Turns of the copy of the graph. -/
theorem doubled_rot_pow_front (hΓ : Γ.IsTrivalent) (d : D) : ∀ j : ℕ,
    ((doubled b U hΓ).rot ^ j) (d, false) = ((Γ.rot ^ j) d, false)
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, doubled_rot_pow_front hΓ d j, pow_succ',
      Equiv.Perm.mul_apply]
    rfl

/-- The steps along a new chord are those along the old one. -/
theorem chordSteps_doubledCurves (x y : DoubledSidePoint L Pr b U)
    (h₃ : x.2.2.1 = y.2.2.1) :
    (doubledCurves b hU).chordSteps (doubledBranching b U L.trivalent) x y =
      (L.chordSteps b (doubledPoint hU x) (doubledPoint hU y)).map frontStep := by
  have hl : @legsPassed _ _ _ _ _ _ (doubledCurves b hU).mid (doubledCurves b hU).corner _ x y =
      legsPassed (doubledPoint hU x) (doubledPoint hU y) := legsPassed_doubledPoint hU h₃
  obtain ⟨a₁, a₂, a₃⟩ := doubledPoint_spec hU x
  obtain ⟨c₁, c₂, -⟩ := doubledPoint_spec hU y
  simp only [PlaquetteCurves.chordSteps, ne_eq, doubledBranching_dir_iff hU, hl, a₂, a₃, c₂]
  rw [a₁, c₁]
  simp only [apply_ite (List.map frontStep), List.map_append, List.map_flatMap, List.map_cons,
    List.map_nil, doubled_rot_pow_front]
  rfl

/-- On one edge the order from the right is the old one. -/
theorem rankFromRight_doubledCurves {x y : DoubledSidePoint L Pr b U}
    (hx : x.2.1 = false) (hy : y.2.1 = false) (ht : x.2.2.1 = y.2.2.1)
    (he : Γ.edge (doubledPoint hU x).1 = Γ.edge (doubledPoint hU y).1) :
    (doubledCurves b hU).rankFromRight (doubledBranching b U L.trivalent) x <
        (doubledCurves b hU).rankFromRight (doubledBranching b U L.trivalent) y ↔
      L.rankFromRight b (doubledPoint hU x) < L.rankFromRight b (doubledPoint hU y) := by
  have canon : ∀ z : DoubledSidePoint L Pr b U, z.2.1 = false →
      ∃ z' : DoubledSidePoint L Pr b U,
        z'.1 = (b.1 (Γ.edge (doubledPoint hU z).1), false) ∧ z'.2.1 = false ∧
          z'.2.2.1 = z.2.2.1 ∧
          (doubledCurves b hU).rankFromRight (doubledBranching b U L.trivalent) z = z'.2.2.2 ∧
          L.rankFromRight b (doubledPoint hU z) = (doubledPoint hU z').2.2.2 := by
    intro z hz
    obtain ⟨e₁, e₂, -⟩ := doubledPoint_spec hU z
    have hz' : (doubledPoint hU z).2.1 = false := e₂.symm.trans hz
    rcases eq_dir_or_eq_flip_dir b (doubledPoint hU z).1 with h | ⟨hn, h⟩
    · refine ⟨z, e₁.trans (by rw [h]), hz, rfl, ?_, ?_⟩
      · exact if_pos ((doubledBranching_dir_iff hU z).2 h)
      · exact if_pos h
    · have hd : (doubledPoint hU (joinPoint z)).1 = b.1 (Γ.edge (doubledPoint hU z).1) := by
        rw [doubledPoint_joinPoint, joinPoint_dart_of_mid hz']
        conv_lhs => rw [← h, Γ.flip_flip]
      have hedge : Γ.edge (doubledPoint hU (joinPoint z)).1 = Γ.edge (doubledPoint hU z).1 := by
        rw [hd, b.2.1]
      have hs : (joinPoint z).2.1 = false := (joinPoint_side z).trans hz
      refine ⟨joinPoint z, ?_, hs, ?_, ?_, ?_⟩
      · rw [(doubledPoint_spec hU (joinPoint z)).1, hd]
      · obtain ⟨_, c, _, _⟩ := z
        dsimp only at hz
        subst hz
        rfl
      · exact ((doubledCurves b hU).rankFromRight_joinPoint _ (x := z) hz).symm.trans
          (if_pos ((doubledBranching_dir_iff hU (joinPoint z)).2 (by rw [hedge, hd])))
      · rw [← PlaquetteCurves.rankFromRight_joinPoint _ _ hz', ← doubledPoint_joinPoint]
        exact if_pos (by rw [hedge, hd])
  obtain ⟨x', h₁, h₂, h₃, r₁, s₁⟩ := canon x hx
  obtain ⟨y', k₁, k₂, k₃, r₂, s₂⟩ := canon y hy
  rw [r₁, r₂, s₁, s₂]
  exact doubledPoint_index_lt_iff hU (h₁.trans (by rw [he, k₁])) (h₂.trans k₂.symm)
    (h₃.trans (ht.trans k₃.symm))

/-- Of two points on one edge the same one is higher. -/
theorem isHigher_doubledCurves {x y : DoubledSidePoint L Pr b U}
    (hx : x.2.1 = false) (hy : y.2.1 = false)
    (he : Γ.edge (doubledPoint hU x).1 = Γ.edge (doubledPoint hU y).1) :
    (doubledCurves b hU).isHigher (doubledBranching b U L.trivalent) x y =
      L.isHigher b (doubledPoint hU x) (doubledPoint hU y) := by
  obtain ⟨-, -, a₃⟩ := doubledPoint_spec hU x
  obtain ⟨-, -, c₃⟩ := doubledPoint_spec hU y
  unfold PlaquetteCurves.isHigher
  rw [← a₃, ← c₃]
  refine ite_congr rfl (fun ht => ?_) fun _ => rfl
  exact ite_congr rfl
    (fun _ => decide_eq_decide.2 (rankFromRight_doubledCurves hU hx hy ht he))
    fun _ => decide_eq_decide.2 (rankFromRight_doubledCurves hU hy hx ht.symm he.symm)

/-- Two new points on middles are on one edge exactly when the old ones are. -/
theorem doubled_edge_eq_iff {x y : DoubledSidePoint L Pr b U} (hx : x.2.1 = false)
    (hy : y.2.1 = false) :
    (doubled b U L.trivalent).edge x.1 = (doubled b U L.trivalent).edge y.1 ↔
      Γ.edge (doubledPoint hU x).1 = Γ.edge (doubledPoint hU y).1 := by
  have h : ∀ z : DoubledSidePoint L Pr b U, z.2.1 = false →
      (doubled b U L.trivalent).edge z.1 = (Γ.edge (doubledPoint hU z).1, false) := fun z hz => by
    have hi : Inner b U (Γ.edge (doubledPoint hU z).1) := inner_of_selected hU
      (selected_doubledPoint hU z) ((doubledPoint_spec hU z).2.1.symm.trans hz)
    rw [(doubledPoint_spec hU z).1]
    simp [doubled, doubleEdge, hi]
  rw [h x hx, h y hy, Prod.mk.injEq, and_iff_left rfl]

/-- **The steps of a selected curve are the old steps.** -/
theorem loopSteps_doubledCurves [DecidableEq E] (r : {r // Pr r}) :
    (doubledCurves b hU).loopSteps (doubledBranching b U L.trivalent) r =
      (L.loopSteps b r.1).map frontStep := by
  rw [PlaquetteCurves.loopSteps, PlaquetteCurves.loopSteps,
    ← map_loop_doubledCurves (b := b) hU r]
  refine Eq.trans ?_ (congrArg (List.map frontStep) (List.flatMap_map (doubledPoint hU) _ _).symm)
  refine Eq.trans ?_ (List.map_flatMap).symm
  refine congrArg (fun f => List.flatMap f _) (funext fun x => ?_)
  rw [List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · have hs := (doubledCurves b hU).start_mid r
    rw [← doubledPoint_start (b := b) hU r, apply_ite (List.map frontStep)]
    refine ite_congr (propext ?_) (fun h => ?_) fun _ => rfl
    · rw [(doubledPoint_injective hU).ne_iff, ← (doubledPoint_spec hU x).2.1]
      exact and_congr_right fun _ => and_congr_right fun h => doubled_edge_eq_iff hU h hs
    · simp only [List.map_cons, List.map_nil, frontStep, Sum.map_inr, id_eq]
      rw [(doubledPoint_spec hU x).2.1.symm, (doubledPoint_injective hU).ne_iff] at h
      rw [isHigher_doubledCurves hU hs h.2.1 h.2.2.symm,
        decide_eq_decide.2 (doubledBranching_dir_iff hU x)]
  · refine (chordSteps_doubledCurves hU x _ ?_).trans ?_
    · exact ((doubledCurves b hU).chord_sheet x).symm
    · rw [show (doubledCurves b hU).chord x = doubledChord hU x from rfl,
        doubledPoint_doubledChord]

end HigherFusion.WalkerWang
