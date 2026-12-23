/-
The arcs of the cut cable: it is planar for every collection of marked points.
-/
import Canon.Khovanov.ColouredHomology.CutCable
import Canon.Lemmas.BarNatan.ArcDiagramExt
import Canon.Lemmas.ColoredJones.Tail.CableTails
import Canon.Lemmas.FurtherNotions.CutCable.Series

/-!
# The arcs of the cut cable

The strands of the cut cable run from one stop to the next: from a crossing or a box to the next box
on their band or, if there is none, to the crossing at its end.  So a band with marked points is the
band of the cable cut by the box of the first one, with the other boxes put in series.

## Main results

* `FurtherNotions.CutCable.pair_leaving_of_inl`, `FurtherNotions.CutCable.pair_leaving_of_inr`: where the
  strands run.
* `FurtherNotions.CutCable.isDrawable`: the cut cable can be drawn in the plane.
* `FurtherNotions.CutCable.eq_cutBands`: with at most one marked point on each band it is the cable with
  its bands cut.
-/

namespace Diagram

namespace PD

open BarNatan

/-- The next point at a crossing is the next dart. -/
theorem rotPerm_dartEnd {Q : PD} (x : Q.Dart) :
    ArcDiagram.rotPerm (Fin Q.numCrossings) (fun _ => 4) 0 (dartEnd x) = dartEnd (Q.rot x) := by
  change (Sum.inr ⟨x.1, finRotate 4 x.2⟩ : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0) = _
  exact congrArg (fun i => (Sum.inr ⟨x.1, i⟩ : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0))
    (finRotate_apply x.2)

/-- The arcs join the darts as the code does. -/
theorem ofPD_pair_dartEnd {Q : PD} (x : Q.Dart) :
    (ArcDiagram.ofPD Q).pair (dartEnd x) = dartEnd (Q.edge x) := rfl

end PD

end Diagram

namespace FurtherNotions.CutCable

open BarNatan ArcDiagram Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {m : P.Component → ℕ} {r : ℕ} {l : Fin r → ℕ}
  (Ω : MarkedPoints o m l)

/-- The other end of a strand is not the start of a strand. -/
theorem pair_start_ne {d d' : {d : P.Dart // o.out d = true ∧ P.InCable m d.1}} {p p' : ℕ}
    {hp : p < P.strandMult m d.1} {hp' : p' < P.strandMult m d'.1} :
    (ofPD (P.cable m)).pair (start d p hp) ≠ start d' p' hp' := by
  intro h
  rw [start, ofPD_pair_dartEnd, cable_edge_cableDart] at h
  have h' := cableDart_inj.1 (dartEnd_injective h)
  rw [cableEdge_cableEntry _ _ _ _ d.2.2 hp, cableExit] at h'
  obtain ⟨hd, -⟩ := cableEntry_inj (by rw [strandMult_nextInCable]; omega) hp' h'
  have h1 := P.out_nextInCableAux o m (4 * P.numCrossings) d.1
  rw [show P.nextInCableAux m (4 * P.numCrossings) d.1 = d'.1 from hd, d.2.1, d'.2.1] at h1
  exact Bool.false_ne_true h1.symm

/-- Equal places give equal points. -/
theorem leaving_congr {x y : Stop o m r} (h : x = y)
    {p : Fin (m (bandComponent (stopBand Ω.1 x)))} {q : Fin (m (bandComponent (stopBand Ω.1 y)))}
    (hpq : (p : ℕ) = q) : leaving Ω ⟨x, p⟩ = leaving Ω ⟨y, q⟩ := by
  subst h
  rw [Fin.ext hpq]

/-- A strand that leaves a stop is taken to where it leaves the next one. -/
theorem onward_leaving (x : Stop o m r) (p : Fin (m (bandComponent (stopBand Ω.1 x)))) :
    onward Ω (leaving Ω ⟨x, p⟩) = leaving Ω ⟨next Ω.1 x,
      Fin.cast (congrArg (m ∘ bandComponent) (stopBand_next Ω.1 x).symm) p⟩ :=
  Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _

/-- The other points stay. -/
theorem onward_of_notMem {x} (h : x ∉ Set.range (leaving Ω)) : onward Ω x = x :=
  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ h

/-- The marked point that comes first on a band that leaves a crossing lies on that band. -/
theorem band_of_next {d : {d : P.Dart // o.out d = true ∧ P.InCable m d.1}} {j : Fin r}
    (h : next Ω.1 (Sum.inl d) = Sum.inr j) : Ω.1 j = Sum.inl d := by
  have := stopBand_next Ω.1 (Sum.inl d)
  rwa [h] at this

/-- The bands cut by the boxes of their first marked points; the other boxes cut none. -/
def firstCut (j : Fin r) :
    Option (Fin (l j) → ArcEnd (Fin (P.cable m).numCrossings) (fun _ => 4) 0) :=
  match h : (next Ω.1).symm (Sum.inr j) with
  | Sum.inl d => some fun p => start d p (by
      rw [Equiv.symm_apply_eq] at h
      refine p.isLt.trans_eq ?_
      rw [← Ω.2.1, band_of_next Ω h.symm]
      rfl)
  | Sum.inr _ => none

/-- The first marked point of a band cuts it at the starts of its strands. -/
theorem firstCut_eq_some {d : {d : P.Dart // o.out d = true ∧ P.InCable m d.1}} {j : Fin r}
    (h : next Ω.1 (Sum.inl d) = Sum.inr j) : ∃ f, firstCut Ω j = some f ∧ ∀ p : Fin (l j),
      ∃ hp, f p = start d p hp := by
  unfold firstCut
  split
  · next d' h' =>
    obtain rfl : d' = d := Sum.inl_injective (h'.symm.trans ((Equiv.symm_apply_eq _).2 h.symm))
    exact ⟨_, rfl, fun p => ⟨_, rfl⟩⟩
  · next i h' => exact absurd (h'.symm.trans ((Equiv.symm_apply_eq _).2 h.symm)) Sum.inr_ne_inl

/-- A marked point that follows another one cuts no band. -/
theorem firstCut_eq_none {i j : Fin r} (h : next Ω.1 (Sum.inr i) = Sum.inr j) :
    firstCut Ω j = none := by
  unfold firstCut
  split
  · next d h' => exact absurd (h'.symm.trans ((Equiv.symm_apply_eq _).2 h.symm)) Sum.inl_ne_inr
  · rfl

/-- The points at which bands are cut are starts of strands. -/
theorem exists_of_cutPoint_firstCut {z : Σ j, Fin (l j)}
    {x : ArcEnd (Fin (P.cable m).numCrossings) (fun _ => 4) 0}
    (h : cutPoint (firstCut Ω) z = some x) :
    ∃ d, next Ω.1 (Sum.inl d) = Sum.inr z.1 ∧ ∃ hp, x = start d z.2 hp := by
  obtain ⟨j, p⟩ := z
  obtain ⟨f, hf, rfl⟩ := cutPoint_eq_some_iff.1 h
  rcases hj : (next Ω.1).symm (Sum.inr j) with d | i
  · have hd : next Ω.1 (Sum.inl d) = Sum.inr j := ((Equiv.symm_apply_eq _).1 hj).symm
    obtain ⟨f', hf', h'⟩ := firstCut_eq_some Ω hd
    obtain rfl := Option.some_inj.1 (hf.symm.trans hf')
    exact ⟨d, hd, h' p⟩
  · rw [firstCut_eq_none Ω ((Equiv.symm_apply_eq _).1 hj).symm] at hf
    cases hf

/-- The cut bands consist of parallel arcs of the cable. -/
theorem isParallel_firstCut : (ofPD (P.cable m)).IsParallel (firstCut Ω) where
  isCut := by
    refine ⟨fun z z' x h h' => ?_, fun z z' x h h' => ?_⟩
    · obtain ⟨d, hd, hp, rfl⟩ := exists_of_cutPoint_firstCut Ω h
      obtain ⟨d', hd', hp', he⟩ := exists_of_cutPoint_firstCut Ω h'
      obtain ⟨rfl, hpp⟩ := start_inj he
      obtain ⟨j, p⟩ := z
      obtain ⟨j', p'⟩ := z'
      obtain rfl : j = j' := Sum.inr_injective (hd.symm.trans hd')
      obtain rfl : p = p' := Fin.ext hpp
      rfl
    · obtain ⟨d, hd, hp, rfl⟩ := exists_of_cutPoint_firstCut Ω h
      obtain ⟨d', hd', hp', he⟩ := exists_of_cutPoint_firstCut Ω h'
      exact pair_start_ne he
  next {j f} p p' hf hp := by
    obtain ⟨d, hd, hq, he⟩ := exists_of_cutPoint_firstCut Ω (cutPoint_of_eq_some hf p)
    obtain ⟨d', hd', hq', he'⟩ := exists_of_cutPoint_firstCut Ω (cutPoint_of_eq_some hf p')
    obtain rfl : d = d' := Sum.inl_injective ((next Ω.1).injective (hd.trans hd'.symm))
    have hlt : (p : ℕ) + 1 < P.strandMult m d.1 := by simp only at hq'; omega
    rw [he, he', start, rotPerm_dartEnd, ofPD_pair_dartEnd, rotPerm_dartEnd, start]
    congr 1
    have hr : (P.cable m).rot (P.cableDart m (P.cableEntry m d.1 p)
        (P.cableEntry_valid m d.1 p d.2.2 hq)) =
        P.cableDart _ ((P.cableEntry m d.1 p).1, d.1.2 + 1)
          (P.cableEntry_valid _ _ _ d.2.2 hq) :=
      Prod.ext rfl (congrArg (· + 1) (P.cableEntry_snd _ _ _))
    rw [hr, cable_edge_cableDart]
    have hrot : ∀ (x : (P.Crossing × ℕ × ℕ) × ZMod 4) (h : P.CableValid m x.1),
        (P.cable m).rot (P.cableDart _ x h) = P.cableDart _ (x.1, x.2 + 1) h :=
      fun _ _ => rfl
    rw [hrot]
    refine cableDart_inj.2 ?_
    simp only [cableEdge_side d.2.2 hlt, hp]
    exact Prod.ext rfl (by simp [cableEntry_snd])
  side_ne {j f} p p' hf hp z := by
    obtain ⟨d, hd, hq, he⟩ := exists_of_cutPoint_firstCut Ω (cutPoint_of_eq_some hf p)
    obtain ⟨d', hd', hq', he'⟩ := exists_of_cutPoint_firstCut Ω (cutPoint_of_eq_some hf p')
    obtain rfl : d = d' := Sum.inl_injective ((next Ω.1).injective (hd.trans hd'.symm))
    have hlt : (p : ℕ) + 1 < P.strandMult m d.1 := by simp only at hq'; omega
    have hr : (P.cable m).rot (P.cableDart m (P.cableEntry m d.1 p)
        (P.cableEntry_valid m d.1 p d.2.2 hq)) =
        P.cableDart _ ((P.cableEntry m d.1 p).1, d.1.2 + 1)
          (P.cableEntry_valid _ _ _ d.2.2 hq) :=
      Prod.ext rfl (congrArg (· + 1) (P.cableEntry_snd _ _ _))
    rw [he, start, rotPerm_dartEnd, ofPD_pair_dartEnd, hr, cable_edge_cableDart]
    constructor <;> intro hz <;> obtain ⟨d', -, hp', he'⟩ := exists_of_cutPoint_firstCut Ω hz
    · exact (cableEntry_ne_side d.2.2 hlt hp').1 (cableDart_inj.1 (dartEnd_injective he')).symm
    · exact (cableEntry_ne_side d.2.2 hlt hp').2
        ((cableDart_inj.1 (dartEnd_injective he')).symm.trans (cableEdge_side d.2.2 hlt))

/-- The arcs beside closed boxes are those of the diagram. -/
theorem boxesApart_pair_old {Q : PD} (x : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0) :
    (boxesApart Q l).pair (cutOld l x) = cutOld l ((ofPD Q).pair x) :=
  cutPair_of_not_cut (isCut_none Q l) (by simp [cutPoint]) (by simp [cutPoint])

/-- A closed box joins each point to the one opposite. -/
theorem boxesApart_pair_box {Q : PD} (j : Fin r) (q : Fin (l j + l j)) :
    (boxesApart Q l).pair (cutBox l _ 0 j q) = cutBox l _ 0 j q.rev :=
  cutPair_cutBox_none (isCut_none Q l) rfl q

/-- Below the top point `p` of a box is the bottom point `p`. -/
theorem rev_boxTop {a : ℕ} (p : Fin a) : (boxTop p).rev = boxBottom p :=
  Fin.ext (by simp [boxTop, boxBottom, Fin.val_rev]; omega)

/-- Points from which no strand leaves stay. -/
theorem onward_eq_self {y} (h1 : ∀ d p hp, y ≠ cutOld l (start (m := m) (o := o) d p hp))
    (h2 : ∀ j p, y ≠ cutBox l _ 0 j (boxTop p)) : onward Ω y = y := by
  refine onward_of_notMem Ω ?_
  rintro ⟨⟨d | j, p⟩, rfl⟩
  · exact h1 d p p.isLt rfl
  · exact h2 j _ rfl

section

variable {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ} (Ω : MarkedPoints o (colourMult e n) l)

/-- **From stop to stop**, first case: a strand that next meets a crossing ends there. -/
theorem pair_leaving_of_inl {x : Stop o (colourMult e n) r} {d} (h : next Ω.1 x = Sum.inl d)
    (p : Fin (colourMult e n (bandComponent (stopBand Ω.1 x))))
    (hp : (p : ℕ) < P.strandMult (colourMult e n) d.1) :
    ((cutCable e n).1 Ω).pair (leaving Ω ⟨x, p⟩) =
      cutOld l ((ofPD (P.cable (colourMult e n))).pair (start d p hp)) := by
  change (onward Ω).symm ((boxesApart _ l).pair (onward Ω _)) = _
  rw [onward_leaving, leaving_congr Ω (q := ⟨p, hp⟩) h rfl]
  change (onward Ω).symm ((boxesApart _ l).pair (cutOld l (start d p hp))) = _
  rw [boxesApart_pair_old, Equiv.symm_apply_eq]
  refine (onward_eq_self Ω (fun _ _ _ h => ?_) fun _ _ => cutOld_ne_cutBox _ _ _).symm
  exact pair_start_ne (cutOld_injective h)

/-- **From stop to stop**, second case: a strand that next meets a box enters it from below. -/
theorem pair_leaving_of_inr {x : Stop o (colourMult e n) r} {j} (h : next Ω.1 x = Sum.inr j)
    (p : Fin (colourMult e n (bandComponent (stopBand Ω.1 x))))
    (hp : (p : ℕ) < l j) :
    ((cutCable e n).1 Ω).pair (leaving Ω ⟨x, p⟩) = cutBox l _ 0 j (boxBottom ⟨p, hp⟩) := by
  change (onward Ω).symm ((boxesApart _ l).pair (onward Ω _)) = _
  rw [onward_leaving, leaving_congr Ω (q := ⟨p, hp.trans_eq (Ω.2.1 j).symm⟩) h rfl]
  change (onward Ω).symm ((boxesApart _ l).pair (cutBox l _ 0 j (boxTop ⟨p, hp⟩))) = _
  rw [boxesApart_pair_box, rev_boxTop, Equiv.symm_apply_eq]
  refine (onward_eq_self Ω (fun _ _ _ => (cutOld_ne_cutBox _ _ _).symm) fun i q h => ?_).symm
  obtain ⟨hj, hq⟩ := Sigma.mk.inj (Sum.inr_injective h)
  obtain rfl : j = i := Sum.inr_injective (toLex.injective hj)
  have := congrArg Fin.val (eq_of_heq hq)
  simp [boxBottom, boxTop, Fin.val_rev] at this
  omega

/-- Every marked point is followed by one on the same band, next to it or beyond the crossings at
the ends of the band. -/
theorem exists_nextMark (j : Fin r) : ∃ i, next Ω.1 (Sum.inr j) = Sum.inr i ∨
    ∃ d, next Ω.1 (Sum.inr j) = Sum.inl d ∧ next Ω.1 (Sum.inl d) = Sum.inr i := by
  rcases h : next Ω.1 (Sum.inr j) with d | i
  · rcases h' : next Ω.1 (Sum.inl d) with d' | i
    · have h1 := stopBand_next Ω.1 (Sum.inl d)
      rw [h'] at h1
      obtain rfl := Sum.inl_injective h1
      exact absurd ((next Ω.1).injective (h'.trans h.symm)) Sum.inl_ne_inr
    · exact ⟨i, Or.inr ⟨d, rfl, h'⟩⟩
  · exact ⟨i, Or.inl rfl⟩

/-- **Boxes in series**: moving the top of every box to the next one on its band gives the cable cut
by the first box of each band, with the other boxes closed up beside it. -/
theorem exists_moveTops : ∃ (s : Equiv.Perm (Fin r)) (hs : ∀ j, l (s j) = l j),
    (∀ j, Ω.1 (s j) = Ω.1 j) ∧ ∀ x, (cutBands _ _ (isParallel_firstCut Ω).isCut).pair
      (moveTops s hs x) = moveTops s hs (((cutCable e n).1 Ω).pair x) := by
  choose f hf using exists_nextMark Ω
  have hinj : Function.Injective f := by
    intro j j' h
    rcases hf j with h1 | ⟨d, h1, h2⟩ <;> rcases hf j' with h1' | ⟨d', h1', h2'⟩
    · exact Sum.inr_injective ((next Ω.1).injective (h1.trans ((congrArg _ h).trans h1'.symm)))
    · exact absurd ((next Ω.1).injective (h1.trans ((congrArg _ h).trans h2'.symm))) Sum.inr_ne_inl
    · exact absurd ((next Ω.1).injective (h2.trans ((congrArg _ h).trans h1'.symm))) Sum.inl_ne_inr
    · have h3 := (next Ω.1).injective (h2.trans ((congrArg _ h).trans h2'.symm))
      exact Sum.inr_injective ((next Ω.1).injective (h1.trans (h3.trans h1'.symm)))
  let s : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hband : ∀ j, Ω.1 (s j) = Ω.1 j := by
    intro j
    have h0 := stopBand_next Ω.1 (Sum.inr j)
    rcases hf j with h | ⟨d, h, h'⟩
    · rwa [h] at h0
    · rw [h] at h0
      exact (band_of_next Ω h').trans h0
  have hs : ∀ j, l (s j) = l j := fun j => by
    rw [← Ω.2.1, ← Ω.2.1, hband]
  refine ⟨s, hs, hband, fun x => ?_⟩
  have hc := (isParallel_firstCut Ω).isCut
  let A := ofPD (P.cable (colourMult e n))
  let D := (cutCable e n).1 Ω
  let D₁ := cutBands A _ hc
  let τ := moveTops (ι := Fin (P.cable (colourMult e n)).numCrossings) (ks := fun _ => 4) (k := 0)
    s hs
  have hτo : ∀ x, τ (cutOld l x) = cutOld l x := moveTop_old hs
  have hτb : ∀ j p, τ (cutBox l _ 0 j (boxBottom p)) = cutBox l _ 0 j (boxBottom p) :=
    fun j p => moveTop_bottom hs p.rev.isLt
  have hτt : ∀ j (p : Fin (l j)), τ (cutBox l _ 0 j (boxTop p)) =
      cutBox l _ 0 (s j) (boxTop (Fin.cast (hs j).symm p)) := fun j p =>
    (moveTop_top hs (Nat.le_add_right _ _)).trans (cutBox_congr rfl (by simp [boxTop, hs]))
  have hback : ∀ x, D₁.pair (τ x) = τ (D.pair x) →
      D₁.pair (τ (D.pair x)) = τ (D.pair (D.pair x)) := fun x h => by
    rw [← h, D₁.pair_pair, D.pair_pair]
  have hstart : ∀ d p hp, (∀ j, next Ω.1 (Sum.inl d) ≠ Sum.inr j) →
      ∀ z, cutPoint (firstCut Ω) z ≠ some (start d p hp) := by
    intro d p hp h z hz
    obtain ⟨d', hd, _, he⟩ := exists_of_cutPoint_firstCut Ω hz
    rw [← (start_inj he).1] at hd
    exact h _ hd
  have hend : ∀ d p hp z, cutPoint (firstCut Ω) z ≠
      some (A.pair (start (o := o) (m := colourMult e n) d p hp)) := by
    intro d p hp z hz
    obtain ⟨d', hd, _, he⟩ := exists_of_cutPoint_firstCut Ω hz
    exact pair_start_ne he
  have hleave : ∀ x p, D₁.pair (τ (leaving Ω ⟨x, p⟩)) = τ (D.pair (leaving Ω ⟨x, p⟩)) := by
    rintro (d | j) p
    · have hp : (p : ℕ) < P.strandMult (colourMult e n) d.1 := p.isLt
      have hl : τ (leaving Ω ⟨Sum.inl d, p⟩) = cutOld l (start d p hp) :=
        hτo (start d p hp)
      rw [hl]
      rcases h : next Ω.1 (Sum.inl d) with d' | j
      · have h1 := stopBand_next Ω.1 (Sum.inl d)
        rw [h] at h1
        obtain rfl := Sum.inl_injective h1
        rw [pair_leaving_of_inl Ω h p hp, hτo]
        exact cutPair_of_not_cut hc (hstart _ _ _ fun j hj => Sum.inl_ne_inr (h.symm.trans hj))
          (hend _ _ _)
      · obtain ⟨f, hf, hfp⟩ := firstCut_eq_some Ω h
        have hp' : (p : ℕ) < l j := by
          rw [← Ω.2.1, band_of_next Ω h]
          exact p.isLt
        obtain ⟨_, hfp⟩ := hfp ⟨p, hp'⟩
        rw [pair_leaving_of_inr Ω h p hp', hτb, ← hfp]
        exact cutPair_of_given hc hf _
    · have hp : (p : ℕ) < l j := p.isLt.trans_eq (Ω.2.1 j)
      have hl : τ (leaving Ω ⟨Sum.inr j, p⟩) = cutBox l _ 0 (s j) (boxTop ⟨p, (hs j).symm ▸ hp⟩) :=
        hτt _ _
      rw [hl]
      rcases hf j with h | ⟨d, h, h'⟩
      · rw [pair_leaving_of_inr Ω h p (hp.trans_eq (hs j).symm), hτb, ← rev_boxTop]
        exact cutPair_cutBox_none hc (firstCut_eq_none Ω h) _
      · have hp' : (p : ℕ) < P.strandMult (colourMult e n) d.1 := by
          have h0 := stopBand_next Ω.1 (Sum.inr j)
          rw [h] at h0
          refine p.isLt.trans_eq ?_
          rw [← h0]
          rfl
        obtain ⟨f, hf, hfp⟩ := firstCut_eq_some Ω h'
        obtain ⟨_, hfp⟩ := hfp ⟨p, hp.trans_eq (hs j).symm⟩
        rw [pair_leaving_of_inl Ω h p hp', hτo, ← hfp]
        exact cutPair_boxTop hc hf _
  by_cases hx : x ∈ Set.range (leaving Ω)
  · obtain ⟨⟨y, p⟩, rfl⟩ := hx
    exact hleave y p
  by_cases hx' : D.pair x ∈ Set.range (leaving Ω)
  · obtain ⟨⟨y, p⟩, hy⟩ := hx'
    have := hback _ (hleave y p)
    rwa [hy, D.pair_pair] at this
  induction x using cut_cases with
  | old u =>
    have hu : ∀ d p hp, u ≠ start (o := o) (m := colourMult e n) d p hp := by
      rintro d p hp rfl
      exact hx ⟨⟨Sum.inl d, ⟨p, hp⟩⟩, rfl⟩
    have hu' : ∀ d p hp, A.pair u ≠ start (o := o) (m := colourMult e n) d p hp := by
      intro d p hp h
      have hd : next Ω.1 ((next Ω.1).symm (Sum.inl d)) = Sum.inl d := Equiv.apply_symm_apply _ _
      have h1 := stopBand_next Ω.1 ((next Ω.1).symm (Sum.inl d))
      rw [hd] at h1
      refine hx' ⟨⟨_, ⟨p, hp.trans_eq (congrArg (colourMult e n ∘ bandComponent) h1)⟩⟩, ?_⟩
      rw [← D.pair_pair (leaving Ω _), pair_leaving_of_inl Ω hd _ hp, ← h, A.pair_pair]
    have hDu : D.pair (cutOld l u) = cutOld l (A.pair u) := by
      refine (Equiv.symm_apply_eq _).2 ?_
      rw [onward_eq_self Ω (fun d p hp h => hu d p hp (cutOld_injective h))
          fun _ _ => cutOld_ne_cutBox _ _ _, boxesApart_pair_old,
        onward_eq_self Ω (fun d p hp h => hu' d p hp (cutOld_injective h))
          fun _ _ => cutOld_ne_cutBox _ _ _]
    rw [hDu, hτo, hτo]
    refine cutPair_of_not_cut hc (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨d, hd, _, he⟩ := exists_of_cutPoint_firstCut Ω hz
      exact hu _ _ _ he
    · obtain ⟨d, hd, _, he⟩ := exists_of_cutPoint_firstCut Ω hz
      exact hu' _ _ _ he
  | box j q =>
    exfalso
    rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hj : next Ω.1 ((next Ω.1).symm (Sum.inr j)) = Sum.inr j := Equiv.apply_symm_apply _ _
      have h1 := stopBand_next Ω.1 ((next Ω.1).symm (Sum.inr j))
      rw [hj] at h1
      refine hx' ⟨⟨_, ⟨p, p.isLt.trans_eq ((Ω.2.1 j).symm.trans
        (congrArg (colourMult e n ∘ bandComponent) h1))⟩⟩, ?_⟩
      rw [← D.pair_pair (leaving Ω _), pair_leaving_of_inr Ω hj _ p.isLt]
    · exact hx ⟨⟨Sum.inr j, Fin.cast (Ω.2.1 j).symm p⟩, rfl⟩

/-- **The cut cable is planar** for every collection of marked points. -/
theorem isDrawable : ((cutCable e n).1 Ω).IsDrawable := by
  obtain ⟨s, hs, hband, h⟩ := exists_moveTops Ω
  refine isDrawable_of_moveTops s hs Ω.1 hband (fun j j' hjj hj hj' => ?_) h
    (isDrawable_cutBands (isParallel_firstCut Ω) (isDrawable_ofPD _))
  have key : ∀ j, (∃ q, (cutBands _ _ (isParallel_firstCut Ω).isCut).pair (cutBox l _ 0 j q) ≠
      cutBox l _ 0 j q.rev) → ∃ d, next Ω.1 (Sum.inl d) = Sum.inr j := by
    rintro j ⟨q, hq⟩
    rcases h : (next Ω.1).symm (Sum.inr j) with d | i
    · exact ⟨d, ((Equiv.symm_apply_eq _).1 h).symm⟩
    · exact absurd (cutPair_cutBox_none (isParallel_firstCut Ω).isCut
        (firstCut_eq_none Ω ((Equiv.symm_apply_eq _).1 h).symm) q) hq
  obtain ⟨d, hd⟩ := key j hj
  obtain ⟨d', hd'⟩ := key j' hj'
  rw [band_of_next Ω hd, band_of_next Ω hd'] at hjj
  rw [Sum.inl_injective hjj] at hd
  exact Sum.inr_injective (hd.symm.trans hd')

/-- **One box on a band**: with at most one marked point on each band the cut cable is the cable
with its bands cut. -/
theorem eq_cutBands (h : Function.Injective Ω.1) :
    (cutCable e n).1 Ω = cutBands _ _ (isParallel_firstCut Ω).isCut := by
  obtain ⟨s, hs, hband, hD⟩ := exists_moveTops Ω
  have hτ : ∀ x, moveTops (ι := Fin (P.cable (colourMult e n)).numCrossings) (ks := fun _ => 4)
      (k := 0) s hs x = x := by
    intro x
    induction x using cut_cases with
    | old x => exact moveTop_old hs x
    | box j q =>
      rcases lt_or_ge (q : ℕ) (l j) with hq | hq
      · exact moveTop_bottom hs hq
      · exact (moveTop_top hs hq).trans (cutBox_congr (h (hband j)) rfl)
  refine ArcDiagram.ext (fun x => ?_) rfl
  have := hD x
  rw [hτ, hτ] at this
  exact this.symm

end

end FurtherNotions.CutCable
