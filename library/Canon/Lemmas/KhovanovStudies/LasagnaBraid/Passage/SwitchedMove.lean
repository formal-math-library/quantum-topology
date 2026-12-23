/-
Third moves of all types in standard position.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedShape
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedWebs
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingCrossing

/-!
# Third moves between switched sides

In the standard third move the strand from the lower left passes in front of the crossing of the
two others, which is positive.  Switched at both its crossings it passes behind, and switched at the
third crossing it passes a negative one.  So the two sides, switched at the same crossings of the
strands, differ by the third moves of all four types.

* `KhovanovStudies.LasagnaBraid.exists_layers`: the strands may lie in any order.
* `KhovanovStudies.LasagnaBraid.isThirdMove_switched`: **the four types of third moves.**
-/

open GlFoam GlFoam.Witness FoamCat FloerLinks FloerLinks.ThirdMove
open FloerLinks.StagedLoops FurtherProofs.LasagnaBraid

namespace KhovanovStudies.LasagnaBraid

attribute [local instance 5000] QuickDecide.forallFin QuickDecide.existsFin QuickDecide.forallBool

/-- Heights in layers are constant along an arc. -/
theorem eq_of_sameArc {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℤ}
    (hl : ∀ e, InDisc D U e → h (D.head e) = h (D.tail e)) {e e' : Fin D.numEdges}
    (he : SameArc D U e e') : h (D.tail e) = h (D.tail e') := by
  induction he with
  | refl => rfl
  | tail _ hn ih =>
    obtain ⟨hx, hy, hh | hh⟩ := hn
    · rw [ih, hh, hl _ hx]
    · rw [ih, hh, hl _ hy]

/-- **The strands may lie in any order**: there are heights, the same at the rim on both sides, with
given values on the three arcs. -/
theorem exists_layers (G : Fin 3 → ℤ) : ∃ h : Bool → ℝ × ℝ → ℤ,
    (∀ l e, InDisc (side l) disc e → h l ((side l).head e) = h l ((side l).tail e)) ∧
      (∀ l i e, Reaches l 20 (arcEntry l i) e → h l ((side l).tail e) = G i) ∧
        Set.EqOn (h true) (h false) (interior disc)ᶜ := by
  obtain ⟨h, h', ⟨hl, hc⟩, ⟨hl', -⟩, heq⟩ := lieInSameLayers_side
  set a : Fin 3 → ℤ := fun i => h ((side true).tail (arcEntry true i)) with ha
  have reach : ∀ {l : Bool} {k : ℝ × ℝ → ℤ}
      (_ : ∀ e, InDisc (side l) disc e → k ((side l).head e) = k ((side l).tail e)) {i : Fin 3}
      {e : Segment l}, Reaches l 20 (arcEntry l i) e →
        k ((side l).tail (arcEntry l i)) = k ((side l).tail e) := fun hk _ _ he =>
    eq_of_sameArc hk (MovePlacement.sameArc_of_precedes (precedes_of_reaches he))
  have above : ∀ {c : Fin (places true).length} {i j : Fin 3},
      Reaches true 20 (arcEntry true i) (diagonal true c true) →
      Reaches true 20 (arcEntry true j) (diagonal true c false) → a j < a i := by
    intro c i j h₁ h₂
    have := hc c ((fitsDisc_side true).2.2.2 c (Nat.zero_le _)).1
    rw [ha]
    simp only
    rw [reach hl h₁, reach hl h₂]
    exact this
  have h₀₁ : a 1 < a 0 := above (c := (0 : Fin 3)) (by decide +kernel) (by decide +kernel)
  have h₁₂ : a 2 < a 1 := above (c := (2 : Fin 3)) (by decide +kernel) (by decide +kernel)
  have inj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; omega)
  have tails : ∀ i : Fin 3, h' ((side false).tail (arcEntry false i)) = a i := fun i => by
    have key : ∀ (i : Fin 3), ((sideSeg (arcEntry true i)).1 = (sideSeg (arcEntry false i)).1) ∧
        ∃ x : Segment true, next x = arcEntry true i ∧ ¬Inside (sideSeg x) := by
      decide +kernel
    obtain ⟨e, x, hx, hout⟩ := key i
    have hseg := ((fitsDisc_side true).2.1 x).resolve_left (mt (inDisc_iff x).1 hout)
    have ht : (side true).tail (arcEntry true i) = (side true).head x := by
      rw [← hx]
      exact congrArg intPoint (sideSeg_next x)
    have hrim : (side true).tail (arcEntry true i) ∈ (interior disc)ᶜ := fun hin =>
      Set.eq_empty_iff_forall_notMem.1 hseg _ ⟨ht ▸ right_mem_segment ℝ _ _, hin⟩
    rw [ha, show (side false).tail (arcEntry false i) = (side true).tail (arcEntry true i) from
      (congrArg intPoint e).symm]
    exact (heq hrim).symm
  refine ⟨fun l => Function.extend a G 0 ∘ bif l then h else h', fun l e he => ?_,
    fun l i e he => ?_, fun p hp => congrArg _ (heq hp)⟩
  · cases l
    · exact congrArg (Function.extend a G 0) (hl' e he)
    · exact congrArg (Function.extend a G 0) (hl e he)
  · cases l
    · exact (congrArg _ ((reach hl' he).symm.trans (tails i))).trans (inj.extend_apply _ _ _)
    · exact (congrArg _ (reach hl he).symm).trans (inj.extend_apply _ _ _)

/-- The two strands at the crossing of the standing strands meet the moving one after it on one side
of the move. -/
theorem leadsOn_standing {l : Bool} {c : Fin (places l).length}
    (hc : (c : ℕ) = standingCrossing true l) (t : Bool) :
    (∃ b, LeadsOn (side l) disc (diagonal l c t) (diagonal l b true) ∨
      LeadsOn (side l) disc (diagonal l c t) (diagonal l b false)) ↔ l = false := by
  have key : ∀ (l : Bool) (x : Segment l), Inside (sideSeg x) → Inside (sideSeg (next x)) →
      8 * (sideSeg x).1.2 + (sideSeg x).1.1 <
        8 * (sideSeg (next x)).1.2 + (sideSeg (next x)).1.1 ∧ arcOf l x = arcOf l (next x) := by
    decide +kernel
  have later : ∀ {x y : Segment l}, LeadsOn (side l) disc x y →
      8 * (sideSeg x).1.2 + (sideSeg x).1.1 < 8 * (sideSeg y).1.2 + (sideSeg y).1.1 ∧
        arcOf l x = arcOf l y := by
    intro x y h
    induction h with
    | single h =>
      obtain rfl := eq_next (intPoint_injective h.2.2)
      exact key l x ((inDisc_iff _).1 h.1) ((inDisc_iff _).1 h.2.1)
    | tail _ h ih =>
      obtain rfl := eq_next (intPoint_injective h.2.2)
      have h := key l _ ((inDisc_iff _).1 h.1) ((inDisc_iff _).1 h.2.1)
      exact ⟨ih.1.trans h.1, ih.2.trans h.2⟩
  cases l
  · refine iff_of_true ?_ rfl
    have some : ∀ (t : Bool) (c : Fin (places false).length),
        (c : ℕ) = standingCrossing true false → ∃ b s, diagonal false b s ≠ diagonal false c t ∧
          Reaches false 20 (diagonal false c t) (diagonal false b s) := by
      decide +kernel
    obtain ⟨b, s, hne, hr⟩ := some t c hc
    have h := (Relation.reflTransGen_iff_eq_or_transGen.1 (precedes_of_reaches hr)).resolve_left hne
    cases s
    exacts [⟨b, .inr h⟩, ⟨b, .inl h⟩]
  · refine iff_of_false ?_ Bool.noConfusion
    have none : ∀ (s t : Bool) (c b : Fin (places true).length),
        (c : ℕ) = standingCrossing true true →
        ¬(8 * (sideSeg (diagonal true c t)).1.2 + (sideSeg (diagonal true c t)).1.1 <
            8 * (sideSeg (diagonal true b s)).1.2 + (sideSeg (diagonal true b s)).1.1 ∧
          arcOf true (diagonal true c t) = arcOf true (diagonal true b s)) := by
      decide +kernel
    rintro ⟨b, h | h⟩
    exacts [none true t c b hc (later h), none false t c b hc (later h)]

/-- The crossings at which a side is switched: those of the moving strand if `u`, so that it passes
behind the others, and the one of these if `s`. -/
abbrev switchedSigns (u s l : Bool) : Fin 3 → Bool :=
  bif l then ![u, u, s] else ![s, u, u]

/-- The place of a crossing of a switched side. -/
abbrev crossingPlace {l : Bool} (d : Fin (places l).length) : Fin 3 :=
  ⟨d, d.isLt.trans_eq (length_places l)⟩

variable {u s l : Bool}

/-- The strands at a crossing of a switched side. -/
theorem strands_switchedSide (d : Fin (places l).length) :
    (switchedSide (side l) 0 (switchedSigns u s l)).overEdge d =
        diagonal l d (!switchedSigns u s l (crossingPlace d)) ∧
      (switchedSide (side l) 0 (switchedSigns u s l)).underEdge d =
        diagonal l d (switchedSigns u s l (crossingPlace d)) := by
  have hm : d ∈ switchedPlaces (side l) 0 (switchedSigns u s l) ↔
      switchedSigns u s l (crossingPlace d) = true :=
    mem_switchedPlaces (Nat.zero_add _).symm
  cases hw : switchedSigns u s l (crossingPlace d)
  · exact switchAt_of_notMem (mt hm.1 (by simp [hw]))
  · exact switchAt_of_mem (hm.2 hw)

/-- A strand at a crossing of a side lies in the disc. -/
theorem inDisc_diagonal (d : Fin (places l).length) (t : Bool) :
    InDisc (side l) disc (diagonal l d t) := by
  obtain ⟨h, h'⟩ := (fitsDisc_side l).2.2.2 d (Nat.zero_le _)
  cases t
  exacts [h', h]

/-- The moving strand passes the crossing of the others. -/
theorem isInternalCrossing_switched {d : Fin (places l).length}
    (hd : (d : ℕ) = standingCrossing true l) :
    IsInternalCrossing (switchedSide (side l) 0 (switchedSigns u s l)) disc d := by
  have key : ∀ (u s l : Bool) (c b : Fin 3), c = standingCrossing true l → b ≠ c →
      switchedSigns u s l b = u := by
    decide
  refine ⟨?_, fun (b : Fin (places l).length) (b' : Fin (places l).length) _ _ hb hb' => ⟨?_, ?_⟩⟩
  · rw [(strands_switchedSide d).1]
    exact inDisc_diagonal d _
  · rw [(strands_switchAt (switchedPlaces (side l) 0 (switchedSigns u s l)) b).1,
      (strands_switchAt (switchedPlaces (side l) 0 (switchedSigns u s l)) b').1]
    exact ((isInternalCrossing_side hd).2 b b' (inDisc_diagonal b true) (inDisc_diagonal b' true)
      hb hb').1
  · have sign : ∀ b : Fin (places l).length, b ≠ d →
        ((switchedSide (side l) 0 (switchedSigns u s l)).IsPositive b ↔ u = false) :=
      fun b hb => by
        have hm : b ∈ switchedPlaces (side l) 0 (switchedSigns u s l) ↔ u = true :=
          (mem_switchedPlaces (i := crossingPlace b) (Nat.zero_add _).symm).trans
            (by rw [key u s l (crossingPlace d) (crossingPlace b) (Fin.ext hd)
              fun e => hb (Fin.ext (Fin.val_eq_of_eq e :))])
        rw [isPositive_switchAt]
        by_cases hu : u = true
        · rw [if_pos (hm.2 hu)]
          exact iff_of_false (not_not.2 (isPositive_side l b)) (by simp [hu])
        · rw [if_neg (mt hm.1 hu)]
          exact iff_of_true (isPositive_side l b) (by simpa using hu)
    exact (sign b hb).trans (sign b' hb').symm

/-- The upper of the standing strands meets the moving one later on one side of the move. -/
theorem meetsLater_switched {d : Fin (places l).length}
    (hd : (d : ℕ) = standingCrossing true l) :
    MeetsLater (switchedSide (side l) 0 (switchedSigns u s l)) disc d ↔ l = false := by
  rw [← leadsOn_standing hd (!switchedSigns u s l (crossingPlace d))]
  refine exists_congr fun (b : Fin (places l).length) => ?_
  rw [(strands_switchedSide d).1, (strands_switchedSide b).1, (strands_switchedSide b).2]
  cases switchedSigns u s l (crossingPlace b)
  exacts [Iff.rfl, or_comm]

/-- The switched sides agree outside the disc. -/
theorem agreeOutside_switched (u s : Bool) : AgreeOutside
    (switchedSide (side true) 0 ![u, u, s]) (switchedSide (side false) 0 ![s, u, u]) disc 0 :=
  agreeOutside_switchAt agreeOutside_side fun _ _ _ h => absurd h (Nat.not_lt_zero _)

/-- **The four types of third moves.**  The sides of the standard move, switched at the crossings of
the moving strand if `u` and at the crossing of the others if `s`, differ by a third move. -/
theorem isThirdMove_switched (u s : Bool)
    {c : Fin (switchedSide (side true) 0 ![u, u, s]).numCrossings}
    {c' : Fin (switchedSide (side false) 0 ![s, u, u]).numCrossings} (hc : (c : ℕ) = 2)
    (hc' : (c' : ℕ) = 0) :
    IsThirdMove (switchedSide (side true) 0 ![u, u, s]) (switchedSide (side false) 0 ![s, u, u])
      disc 0 c c' := by
  let G : Bool → Bool → Fin 3 → ℤ := fun u s => ![if u then -2 else 2, 0, if s then 1 else -1]
  have order : ∀ (u s l : Bool) (d : Fin (places l).length), ∃ i j : Fin 3, G u s i < G u s j ∧
      Reaches l 20 (arcEntry l i) (diagonal l d (switchedSigns u s l (crossingPlace d))) ∧
      Reaches l 20 (arcEntry l j) (diagonal l d (!switchedSigns u s l (crossingPlace d))) := by
    decide +kernel
  obtain ⟨h, hflat, hval, heq⟩ := exists_layers (G u s)
  have layered : ∀ l, LiesInLayers (switchedSide (side l) 0 (switchedSigns u s l)) disc (h l) :=
    fun l => ⟨hflat l, fun (d : Fin (places l).length) _ => by
      obtain ⟨i, j, hij, hi, hj⟩ := order u s l d
      rw [(strands_switchedSide d).1, (strands_switchedSide d).2]
      exact ((hval l i _ hi).trans_lt hij).trans_eq (hval l j _ hj).symm⟩
  refine ⟨isMoveShape_switchAt (isMoveShape_side true) _,
    isMoveShape_switchAt (isMoveShape_side false) _,
    ⟨h true, h false, layered true, layered false, heq⟩,
    isInternalCrossing_switched (l := true) hc, isInternalCrossing_switched (l := false) hc', ?_⟩
  exact iff_of_false (fun h => absurd ((meetsLater_switched (l := true) hc).1 h) (by simp))
    (not_not.2 ((meetsLater_switched (l := false) hc').2 rfl))

end KhovanovStudies.LasagnaBraid
