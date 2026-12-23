/-
The straight strands of a standard antiparallel bigon inside any diagram.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiInside
import Canon.Lemmas.FloerLinks.Reidemeister.QuickFlows
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiWebs

/-!
# The straight strands of a standard antiparallel bigon

Where two diagrams that agree outside the disc are the straight strands and the bigon inside, the
first is the second with the bigon pulled straight along the pieces of the ladders: where both
crossings are thick the resolution is two steps round the cycle above the straight one.

* `FloerLinks.StandardAntiBigon.netFlow_thick`: this flow in the standard position.
* `FloerLinks.StandardAntiBigon.sameOuter_of_forall`: agreeing choices outside.
* `FloerLinks.StandardAntiBigon.innerSegments_thick`: the segments inside are standard.
* `FloerLinks.StandardAntiBigon.straightening`: the straight strands in any pair.
* `FloerLinks.StandardAntiBigon.isCycleStep_thick`: the step round the cycle.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat

set_option maxSynthPendingDepth 3

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc bigonNext strandNext)

instance (l thick : Bool) : NeZero (loopPoints l thick).length :=
  ⟨by cases l <;> cases thick <;> decide⟩

/-- The choice of both thick edges in the standard bigon. -/
noncomputable abbrev thickState (l swap : Bool) : (bigon l swap).State :=
  fun c => ⟨1, by simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour]⟩

/-- The ends of the pieces of the standard bigon. -/
def pieceEnds (l swap : Bool) : Fin 10 ⊕ Fin 2 × Fin 8 → (ℤ × ℤ) × (ℤ × ℤ) :=
  Sum.elim (fun e => (bigonPoints l e, bigonPoints l (bigonNext e))) fun x =>
    (bigonNodes l (level swap x.1) (ladderSource x.2),
      bigonNodes l (level swap x.1) (ladderTarget x.2))

/-- Their thicknesses where both crossings are thick. -/
def thickWeight : Fin 10 ⊕ Fin 2 × Fin 8 → ℕ :=
  Sum.elim (fun e => if e ∈ ([0, 2, 5, 7] : List (Fin 10)) then 0 else 1) fun x =>
    ladderLabel 1 1 1 x.2

/-- The pieces have these ends. -/
theorem piece_ends (l swap : Bool) (x : (bigon l swap).Piece) :
    (bigon l swap).pieceTail x = intPoint (pieceEnds l swap x).1 ∧
      (bigon l swap).pieceHead x = intPoint (pieceEnds l swap x).2 := by
  rcases x with e | ⟨c, k⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨node_bigon l swap c _, node_bigon l swap c _⟩

/-- The pieces have these thicknesses. -/
theorem piece_thickness (l swap : Bool) (x : (bigon l swap).Piece) :
    (bigon l swap).pieceThickness (thickState l swap) x = thickWeight x := by
  rcases x with e | ⟨c, k⟩
  · change Fin 10 at e
    have key : ∀ (l swap : Bool) (e : Fin 10),
        (∀ c, overIndex l swap c ≠ e ∧ underIndex l swap c ≠ e) ↔
          e ∉ ([0, 2, 5, 7] : List (Fin 10)) := by
      decide +kernel
    have h : (bigon l swap).IsPlain e ↔ e ∉ ([0, 2, 5, 7] : List (Fin 10)) := key l swap e
    by_cases he : e ∈ ([0, 2, 5, 7] : List (Fin 10))
    · exact (if_neg fun hp => h.1 hp he).trans (if_pos he).symm
    · exact (if_pos (h.2 he)).trans (if_neg he).symm
  · exact pieceThickness_ladder (fun _ => rfl) _ c k

/-- The pieces of the straight strands are their segments. -/
theorem strand_piece (l : Bool) (r : (strands l).State) (x : (strands l).Piece) :
    (strands l).pieceTail x = intPoint (strandPoints l (x.elim id fun y => y.1.elim0)) ∧
      (strands l).pieceHead x =
        intPoint (strandPoints l (strandNext (x.elim id fun y => y.1.elim0))) ∧
      (strands l).pieceThickness r x = 1 := by
  rcases x with e | ⟨c, -⟩
  · refine ⟨rfl, rfl, ?_⟩
    simp [DrawnDiagram.pieceThickness, DrawnDiagram.IsPlain]
  · exact c.elim0

/-- The thick bigon has the flow of the straight segments and twice that of the cycle. -/
theorem turns_table : ∀ l swap : Bool,
    let a : (Fin 18 ⊕ Fin 0 × Fin 8) ⊕ Fin (loopPoints l true).length → ℤ × ℤ :=
      Sum.elim (fun x => strandPoints l (x.elim id fun y => y.1.elim0)) (loopPoints l true).get
    let b : (Fin 18 ⊕ Fin 0 × Fin 8) ⊕ Fin (loopPoints l true).length → ℤ × ℤ :=
      Sum.elim (fun x => strandPoints l (strandNext (x.elim id fun y => y.1.elim0)))
        fun j => (loopPoints l true).get (j + 1)
    let w : (Fin 18 ⊕ Fin 0 × Fin 8) ⊕ Fin (loopPoints l true).length → ℤ :=
      Sum.elim (fun _ => 1) fun _ => 2
    (∀ i, intFlowAt (fun x => (thickWeight x : ℤ)) (fun x => (pieceEnds l swap x).1)
        (fun x => (pieceEnds l swap x).2) (pieceEnds l swap i).1 (pieceEnds l swap i).2 =
      intFlowAt w a b (pieceEnds l swap i).1 (pieceEnds l swap i).2) ∧
    ∀ j, intFlowAt (fun x => (thickWeight x : ℤ)) (fun x => (pieceEnds l swap x).1)
        (fun x => (pieceEnds l swap x).2) (a j) (b j) = intFlowAt w a b (a j) (b j) := by
  intro l swap
  refine intFlowAt_eq_of_sameFlow (isListing_pieces 10 2)
    ((isListing_pieces 18 0).sum (isListing_finRange _)) ?_
  revert l swap
  decide +kernel

/-- **Thick at both crossings, the standard bigon is two turns of the cycle above the strands.** -/
theorem netFlow_thick (l swap : Bool) (r : (strands l).State) (p q : ℝ × ℝ) :
    ((bigon l swap).resolution (thickState l swap)).netFlow p q =
      ((strands l).resolution r).netFlow p q +
        2 * polygonTurns (fun j => intPoint ((loopPoints l true).get j)) p q := by
  classical
  rw [netFlow_resolution_intFlow (bigon l swap) (thickState l swap)
    (fun x => (pieceEnds l swap x).1) (fun x => (pieceEnds l swap x).2)
    (fun x => (piece_ends l swap x).1) (fun x => (piece_ends l swap x).2)
    (fun x => (thickWeight x : ℤ)) (fun x => by rw [piece_thickness]),
    netFlow_resolution_intFlow (strands l) r _ _ (fun x => (strand_piece l r x).1)
      (fun x => (strand_piece l r x).2.1) (fun _ => 1) (fun x => by
        rw [(strand_piece l r x).2.2, Nat.cast_one])]
  have e : ∀ w : ℤ, w * polygonTurns (fun j => intPoint ((loopPoints l true).get j)) p q =
      intFlow (fun _ => w) (loopPoints l true).get (fun j => (loopPoints l true).get (j + 1))
        p q := fun w => by
    simp only [polygonTurns, intFlow, Finset.mul_sum]
  have add : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → ℤ) (a b : ι → ℤ × ℤ) (w' : κ → ℤ)
      (a' b' : κ → ℤ × ℤ), intFlow w a b p q + intFlow w' a' b' p q =
        intFlow (Sum.elim w w') (Sum.elim a a') (Sum.elim b b') p q := fun w a b w' a' b' => by
    simp only [intFlow, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr!
  rw [e, add]
  exact intFlow_congr (turns_table l swap).1 (turns_table l swap).2

/-- The unordered ends of the straight segments inside are those of thick pieces. -/
theorem strand_subset_thick : ∀ (l swap : Bool) (e : Fin 18),
    e ∉ ([7, 8, 16, 17] : List (Fin 18)) → ∃ x, thickWeight x ≠ 0 ∧
      ((pieceEnds l swap x).1 = strandPoints l e ∧
          (pieceEnds l swap x).2 = strandPoints l (strandNext e) ∨
        (pieceEnds l swap x).1 = strandPoints l (strandNext e) ∧
          (pieceEnds l swap x).2 = strandPoints l e) := by
  decide +kernel

variable {E E' : DrawnDiagram} {m : ℕ} {l swap : Bool}

/-- A diagram of straight strands inside has no more crossings. -/
theorem numCrossings_strands (hs : SameInside (strands l) E disc 0 m) : E.numCrossings = m := by
  have h : (0 : ℕ) + m = E.numCrossings + 0 := hs.2.1
  omega

variable (hA : AgreeOutside E E' disc m) (hs : SameInside (strands l) E disc 0 m)
  (hs' : SameInside (bigon l swap) E' disc 0 m)

/-- The crossings of the straight strands are those of the bigon outside the disc. -/
noncomputable def outerCrossing : Fin E.numCrossings ≃
    {d // d ∉ ({c | c = crossingAt hs' 0 ∨ c = crossingAt hs' 1} : Set (Fin E'.numCrossings))} :=
  have h2 := numCrossings_bigon hs'
  have h0 := numCrossings_strands hs
  Equiv.ofBijective (fun d => ⟨⟨d, by omega⟩, by
      have := d.isLt
      simp only [Set.mem_ofPred_eq, crossingAt, Fin.ext_iff]
      omega⟩) ⟨fun d d' h => Fin.ext (congrArg (fun x => (x.1 : ℕ)) h), fun ⟨c, hc⟩ => by
      have hlt : (c : ℕ) < m := by
        by_contra hge
        obtain ⟨d, rfl⟩ := exists_crossingAt hs' (not_lt.1 hge)
        fin_cases d <;> simp at hc
      exact ⟨⟨c, by omega⟩, rfl⟩⟩

/-- It keeps the numbers. -/
theorem val_outerCrossing (d : Fin E.numCrossings) :
    ((outerCrossing hs hs' d).1 : ℕ) = d := rfl

include hA in
/-- Corresponding crossings have the same signs and ladders. -/
theorem node_outerCrossing (d : Fin E.numCrossings) :
    E.node d = E'.node (outerCrossing hs hs' d).1 ∧
      (E.IsPositive d ↔ E'.IsPositive (outerCrossing hs hs' d).1) := by
  have hd : (d : ℕ) < m := numCrossings_strands hs ▸ d.isLt
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hA.2.2.2.2.2.2.2.2 d _ (val_outerCrossing hs hs' d).symm hd
  exact node_congr h₁ h₂ h₃ h₄

/-- Choices that agree at corresponding crossings agree outside. -/
theorem sameOuter_of_forall {r : E.State} {R : E'.State}
    (hr : ∀ d, (R (outerCrossing hs hs' d).1 : ℕ) = r d) : SameOuter E E' m r R := by
  intro c c' h _
  obtain rfl : c' = (outerCrossing hs hs' c).1 :=
    Fin.ext (h.symm.trans (val_outerCrossing hs hs' c).symm)
  exact (hr c).symm

include hA hs hs'

/-- **The segments inside are standard.** -/
theorem innerSegments_thick (r : E.State) (R : E'.State) (r₀ : (strands l).State)
    (hR : (R (crossingAt hs' 0) : ℕ) = 1) (hR' : (R (crossingAt hs' 1) : ℕ) = 1) :
    innerSegments disc (E.resolution r) = innerSegments disc ((strands l).resolution r₀) ∧
      innerSegments disc (E'.resolution R) =
        innerSegments disc ((bigon l swap).resolution (thickState l swap)) := by
  obtain ⟨hU, -, hint, hEu, hEu', hf, hf', -⟩ := hA
  have h2 := numCrossings_bigon hs'
  have h0 := numCrossings_strands hs
  refine ⟨(innerSegments_resolution_congr hU.convex hint (fun _ => rfl) hEu hs
      (fitsDisc_strands l) hf r₀ r fun i => ?_).symm,
    (innerSegments_resolution_congr hU.convex hint (fun _ => rfl) hEu' hs'
      (fitsDisc_bigon l swap) hf' (thickState l swap) R fun i => ?_).symm⟩
  · rw [innerState, innerState, dif_neg (by simp), dif_neg (by omega)]
  · rw [innerState, innerState]
    by_cases hi : i < 2
    · rw [dif_pos (by simpa using hi), dif_pos (by omega)]
      obtain ⟨d, hd⟩ := exists_crossingAt hs' (c := ⟨m + i, by omega⟩) (Nat.le_add_right m i)
      rw [hd]
      fin_cases d
      exacts [hR.symm, hR'.symm]
    · rw [dif_neg (by simpa using hi), dif_neg (by omega)]

/-- **The straight strands.** -/
noncomputable def straightening :
    BigonStraightening E E' (crossingAt hs' 0) (crossingAt hs' 1) l where
  bigon := isAntiBigon hs' hA.1.convex hA.2.2.1 hA.2.2.2.2.2.2.1
  crossing := outerCrossing hs hs'
  positive_iff d := (node_outerCrossing hA hs hs' d).2.symm
  node_eq d k := (congrFun (node_outerCrossing hA hs hs' d).1 k).symm
  colour_eq _ := hA.2.2.2.1
  netFlow_eq _ r R hr hR hR' p q := by
    have hU := hA.1.convex
    have hint := hA.2.2.1
    have hf' := hA.2.2.2.2.2.2.1
    have turns : ∀ p q, polygonTurns
        (E'.bigonLoop l true (crossingAt hs' 0) (crossingAt hs' 1)) p q =
          polygonTurns (fun j => intPoint ((loopPoints l true).get j)) p q := by
      have key : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (P : Fin n → ℝ × ℝ)
          (P' : Fin n' → ℝ × ℝ), (∀ j, P j = P' (Fin.cast h j)) → ∀ p q,
          polygonTurns P p q = polygonTurns P' p q := by
        rintro n n' _ _ rfl P P' h p q
        rw [show P = P' from funext h]
      exact key (length_bigonPieces hs' hU hint hf' true) _ _
        (bigonLoop_eq hs' hU hint hf' true)
    by_cases hpq : p ∈ disc ∧ q ∈ disc
    · obtain ⟨e, e'⟩ := innerSegments_thick hA hs hs' r R (fun c => c.elim0) hR hR'
      rw [netFlow_eq_of_innerSegments e hpq.1 hpq.2,
        netFlow_eq_of_innerSegments e' hpq.1 hpq.2, netFlow_thick l swap (fun c => c.elim0), turns]
      ring
    · rw [netFlow_resolution_outer hA (sameOuter_of_forall hs hs' hr) (not_and_or.1 hpq),
        polygonTurns, Finset.sum_eq_zero fun j _ => ?_]
      · ring
      · have hm := bigonLoop_mem hs' hU hint hf' true
        rw [if_neg, if_neg, sub_zero] <;> rintro ⟨rfl, rfl⟩
        exacts [hpq ⟨hm _, hm _⟩, hpq ⟨hm _, hm _⟩]

/-- The crossings correspond by their numbers. -/
theorem straightening_crossing : (straightening hA hs hs').crossing = outerCrossing hs hs' := rfl

/-- **From the straight strands to both crossings thick is a step of two round the cycle.** -/
theorem isCycleStep_thick (r : E.State) (R : E'.State)
    (hr : ∀ d, (R (outerCrossing hs hs' d).1 : ℕ) = r d)
    (hR : (R (crossingAt hs' 0) : ℕ) = 1) (hR' : (R (crossingAt hs' 1) : ℕ) = 1) :
    IsCycleStep (E.resolution r) (E'.resolution R) 2
      (E'.bigonLoop l true (crossingAt hs' 0) (crossingAt hs' 1)) l := by
  have hEu' : ∀ e, E'.colour e = 1 := hA.2.2.2.2.1
  have hrA : E'.rung R (crossingAt hs' 0) = bif true then 1 else 0 := by
    simp [rung, leftColour, rightColour, hEu', hR]
  have hrB : E'.rung R (crossingAt hs' 1) = bif true then 1 else 0 := by
    simp [rung, leftColour, rightColour, hEu', hR']
  have hb := (straightening hA hs hs').bigon
  refine (hb.isCycleStep_lowered (thick := true) hEu' hrA hrB two_pos).congr_bottom
    (fun p q => ?_) fun x => ?_
  · have e := (hb.isCycleStep_lowered (thick := true) hEu' hrA hrB two_pos).step p q
    rw [(straightening hA hs hs').netFlow_eq hEu' r R hr hR hR', e, polygonTurns,
      Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    exact add_sub_cancel_right _ _
  · by_cases hx : (E.resolution r).tail x ∈ disc ∧ (E.resolution r).head x ∈ disc
    · obtain ⟨e, e'⟩ := innerSegments_thick hA hs hs' r R (fun c => c.elim0) hR hR'
      obtain ⟨j, hjt, hjh, hj⟩ : ((E.resolution r).tail x, (E.resolution r).head x,
          (E.resolution r).thickness x) ∈
            innerSegments disc ((strands l).resolution fun c => c.elim0) := e ▸ ⟨x, hx.1, hx.2, rfl⟩
      change (strands l).pieceTail _ ∈ disc at hjt
      change (strands l).pieceHead _ ∈ disc at hjh
      change _ = ((strands l).pieceTail _, (strands l).pieceHead _, _) at hj
      generalize (strands l).pieceAt (fun c => c.elim0) j = z at hjt hjh hj
      rcases z with k | ⟨c, -⟩
      swap
      · exact c.elim0
      obtain ⟨ht, hh, -⟩ : (E.resolution r).tail x = intPoint (strandPoints l k) ∧
          (E.resolution r).head x = intPoint (strandPoints l (strandNext k)) ∧ True := by
        simp only [Prod.ext_iff] at hj
        exact ⟨Prod.ext hj.1.1 hj.1.2, Prod.ext hj.2.1.1 hj.2.1.2, trivial⟩
      have hk := (inDisc_strands l k).1 ⟨hjt, hjh⟩
      obtain ⟨y, hy, hends⟩ := strand_subset_thick l swap k hk
      obtain ⟨i, hit, hih, -⟩ := ResolutionPieces.exists_segment (bigon l swap)
        (thickState l swap) y (by rw [piece_thickness]; exact hy)
      have hpair : ({((bigon l swap).resolution (thickState l swap)).tail i,
          ((bigon l swap).resolution (thickState l swap)).head i} : Set (ℝ × ℝ)) =
            {(E.resolution r).tail x, (E.resolution r).head x} := by
        rw [hit, hih, (piece_ends l swap y).1, (piece_ends l swap y).2, ht, hh]
        rcases hends with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        exact Set.pair_comm _ _
      have hin : ((bigon l swap).resolution (thickState l swap)).tail i ∈ disc ∧
          ((bigon l swap).resolution (thickState l swap)).head i ∈ disc := by
        rcases Set.pair_eq_pair_iff.1 hpair with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        exacts [hx, ⟨hx.2, hx.1⟩]
      obtain ⟨i', -, -, hi'⟩ : (((bigon l swap).resolution (thickState l swap)).tail i,
          ((bigon l swap).resolution (thickState l swap)).head i,
          ((bigon l swap).resolution (thickState l swap)).thickness i) ∈
            innerSegments disc (E'.resolution R) := e'.symm ▸ ⟨i, hin.1, hin.2, rfl⟩
      simp only [Prod.ext_iff] at hi'
      refine ⟨i', hpair.symm.trans ?_⟩
      rw [Prod.ext hi'.1.1 hi'.1.2, Prod.ext hi'.2.1.1 hi'.2.1.2]
    · obtain ⟨j, jt, jh, -⟩ :=
        exists_outer_segment hA (sameOuter_of_forall hs hs' hr) x (not_and_or.1 hx)
      exact ⟨j, by rw [jt, jh]⟩

end StandardAntiBigon

end FloerLinks
