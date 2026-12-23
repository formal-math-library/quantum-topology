/-
The maps of the two cubes of a third move as sums of pieces of foam in the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveSteps

/-!
# The maps of the cubes are pieces in the disc

The steps of the two cubes, their sections, the turns with their ways back, the identifications
of shared corners and the maps of the tops through the triple edges are composites and sums of
membranes, pinches and chains of atoms, so each is one list of pieces in all placed diagrams.

* `FloerLinks.ThirdMove.hasTerms_cubeMap`: the steps.
* `FloerLinks.ThirdMove.hasTerms_cubeSplitting`: the parts of the middle corners.
* `FloerLinks.ThirdMove.hasTerms_turnEquiv`: the turns.
* `FloerLinks.ThirdMove.hasTerms_shared`, `hasTerms_turned`: the pairs and single corners.
* `FloerLinks.ThirdMove.hasTerms_topMap`: the maps of the tops.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The zero map has terms. -/
theorem hasTerms_zero {Γ Γ' : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb} (h : IsPlacedWeb Γ)
    (h' : IsPlacedWeb Γ') : HasTerms fun P o =>
      (0 : StateSpace N ℤ (Γ P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ' P o)) :=
  ⟨h, h', _, fun _ _ => IsPieceSum.nil⟩

/-- The corners of the cubes are webs of the model. -/
theorem isPlacedWeb_corner (l : Bool) (x : BraidCorner) : IsPlacedWeb fun P o =>
    P.E.resolution (localState P.uncoloured P.split o (x.choice (braidThree l))) :=
  isPlacedWeb_local (isLocal_corner l x)

/-- The crossing of the word at a crossing of a cube. -/
def threeCrossing (l : Bool) (i : Fin 3) : Fin 4 :=
  if l then i.castSucc else i.succ

/-- The crossings of a cube are those of the word. -/
theorem braidThree_eq (l : Bool) (i : Fin 3) :
    braidThree l i = (threeCrossing l i).castSucc := by
  cases l <;> fin_cases i <;> rfl

/-- The last crossing of a triangle. -/
theorem threeCrossing_two : ∀ l, threeCrossing l 2 = lastCrossing l := by
  decide

/-- The state under the first crossing of a triangle from one above the last. -/
def firstState (l : Bool) (s : ℕ) : ℕ :=
  riseState l s - 2 ^ (threeCrossing l 0).val

/-- **The steps of the cubes are atoms.** -/
theorem leads_drop : ∀ (l : Bool) (i : Fin 3) (x y : BraidCorner), BraidCorner.IsDrop i x y →
    Leads [dropStep (threeCrossing l i)] (cornerState l x) (cornerState l y) := by
  refine fun l i x y h => leads_of_suitsThen [([], _)]
    (List.forall_mem_singleton.2 (isAtomOff_crossing.1 _).1) ?_
  revert l i x y
  decide +kernel

/-- **The steps at the sections and turns are atoms.** -/
theorem leads_section : ∀ (l : Bool), ∀ s ∈ sectionStates l,
    Leads [⟨riseWalk (threeCrossing l 2), 1, false⟩] s (riseState l s) ∧
      Leads [digonStep l, (digonStep l).back] (riseState l s) (riseState l s) ∧
      Leads [dropStep (threeCrossing l 2)] (riseState l s) s ∧
      Leads [dropStep (threeCrossing l 0)] (riseState l s) (firstState l s) ∧
      Leads [⟨riseWalk (threeCrossing l 0), 1, false⟩] (firstState l s) (riseState l s) := by
  have one : ∀ {s : Step}, IsAtomOff [] s → ∀ x ∈ [(([] : List ℕ), s)], IsAtomOff x.1 x.2 :=
    fun h => List.forall_mem_singleton.2 h
  obtain ⟨hc, hd⟩ := isAtomOff_crossing
  refine fun l s hs => ⟨leads_of_suitsThen [([], _)] (one (hc _).2) ?_,
    leads_of_suitsThen [([], _), ([], _)] (List.forall_mem_cons.2 ⟨(hd l).1, one (hd l).2⟩) ?_,
    leads_of_suitsThen [([], _)] (one (hc _).1) ?_, leads_of_suitsThen [([], _)] (one (hc _).1) ?_,
    leads_of_suitsThen [([], _)] (one (hc _).2) ?_⟩ <;> revert l s <;> decide +kernel

/-- **The steps at the middle corners are atoms.** -/
theorem leads_middle : ∀ l : Bool, cornerState l .a ∈ sectionStates l ∧
    riseState l (cornerState l .a) = cornerState l .ac ∧
    Leads [⟨riseWalk (threeCrossing l 1), 1, false⟩] (cornerState l .ac) (cornerState l .abc) := by
  refine fun l => ⟨?_, ?_, leads_of_suitsThen [([], _)]
    (List.forall_mem_singleton.2 (isAtomOff_crossing.1 _).2) ?_⟩ <;> revert l <;> decide +kernel

/-- **The chains through the triple edges are atoms.** -/
theorem atoms_programs :
    (∀ l, Atoms [tripleStep l] (stateWeb (topState l)) ∧
      Atoms [(tripleStep l).back] (tripleWeb l)) ∧
    Atoms [edgeStep 0, edgeStep 1, edgeStep 2] (tripleWeb true) ∧
    Atoms [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back] (tripleWeb false) := by
  obtain ⟨ht, he⟩ := isAtomOff_triple
  have chain : ∀ (L : List (List ℕ × Step)) {w : ℕ} {g : List ℕ}, unpack w = g → isWeb g = true →
      (∀ x ∈ L, IsAtomOff x.1 x.2) → suitsThen L w (fun _ => true) = true →
        Atoms (L.map Prod.snd) g := by
    rintro L w _ rfl hg hL h
    exact (atoms_of_suitsThen L hL hg h).1
  have T := unpack_packedTriple
  have hT := IsBraidWord.isWeb_tripleWeb
  have top : ∀ l, topState l < 16 ∧
      suitsThen [(tripleOff l, tripleStep l)] (packedState (topState l)) (fun _ => true) = true ∧
      suitsThen [(tripleOff l, (tripleStep l).back)] (packedTriple l) (fun _ => true) = true := by
    decide +kernel
  refine ⟨fun l => ?_, chain [(edgeOff 0, _), (edgeOff 1, _), (edgeOff 2, _)] (T true) (hT true)
      (List.forall_mem_cons.2 ⟨(he 0).1, List.forall_mem_cons.2 ⟨(he 1).1,
        List.forall_mem_singleton.2 (he 2).1⟩⟩) ?_,
    chain [(edgeOff 2, _), (edgeOff 1, _), (edgeOff 0, _)] (T false) (hT false)
      (List.forall_mem_cons.2 ⟨(he 2).2, List.forall_mem_cons.2 ⟨(he 1).2,
        List.forall_mem_singleton.2 (he 0).2⟩⟩) ?_⟩
  · obtain ⟨h₀, h₁, h₂⟩ := top l
    exact ⟨chain [(_, _)] (unpack_packedState _ h₀) (isWeb_stateWeb h₀)
        (List.forall_mem_singleton.2 (ht l).1) h₁,
      chain [(_, _)] (T l) (hT l) (List.forall_mem_singleton.2 (ht l).2) h₂⟩
  all_goals decide +kernel

/-- **The steps of a cube have terms.** -/
theorem hasTerms_cubeMap (l : Bool) {i : Fin 3} {x y : BraidCorner}
    (hxy : BraidCorner.IsDrop i x y) :
    HasTerms fun (P : Placed) o => cubeMap (hD := P.uncoloured) (e := P.split) (ι := braidThree l)
      (o := o) N ℤ (P.isPositive_three l) hxy :=
  (hasTerms_fallMap (isLocal_corner l x) (isLocal_corner l y) (braidThree_eq l i)
    (leads_drop l i x y hxy)
    (fun P o => (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o hxy).1)
    fun P o => (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o hxy).2).congr
      fun P _ => foamMap_stepFoam_eq_fallMap (P.isPositive_three l i) _

section Middle

variable {l : Bool} {s : ℕ} (hs : s ∈ sectionStates l) {c cA : Fin 5 → Fin 2}
  (hc : IsLocal c (riseState l s)) (hA : IsLocal cA s)
  (hr : ∀ (P : Placed) o, IsMiddleCorner (fun i => P.split (.inr (braidThree l i)))
    (localState P.uncoloured P.split o c))
  (hne : ∀ (P : Placed) o x, x ≠ P.split (.inr (braidThree l 2)) →
    localState P.uncoloured P.split o c x = localState P.uncoloured P.split o cA x)
  (hval : ∀ (P : Placed) o,
    (localState P.uncoloured P.split o c (P.split (.inr (braidThree l 2))) : ℕ) =
      localState P.uncoloured P.split o cA (P.split (.inr (braidThree l 2))) + 1)
include hs hc hA

/-- **The section of a middle corner has terms.** -/
theorem hasTerms_sectionMap : HasTerms fun P o =>
    (P.word.triangle l).sectionMap N (hr P o) P.uncoloured (hne P o) (hval P o) :=
  (hasTerms_pinchMap hc l (leads_section l s hs).2.1 hr).comp
    (hasTerms_riseMap hA hc (braidThree_eq l 2) (leads_section l s hs).1 hne hval)

/-- **The retraction of a middle corner has terms.** -/
theorem hasTerms_retractMap : HasTerms fun P o =>
    (P.word.triangle l).retractMap N (hr P o) P.uncoloured (hne P o) (hval P o) :=
  (hasTerms_fallMap hc hA (braidThree_eq l 2) (leads_section l s hs).2.2.1 hne hval).comp
    (hasTerms_pinchMap hc l (leads_section l s hs).2.1 hr)

end Middle

/-- The splitting of a cube of a placed diagram. -/
noncomputable abbrev Placed.splitting (P : Placed) (N : ℕ) (l : Bool) :
    CubeSplitting (hD := P.uncoloured) (e := P.split) (ι := braidThree l) N ℤ
      (P.isPositive_three l) :=
  IsBraidTriangle.cubeSplitting N P.uncoloured P.split (braidThree l) (P.isPositive_three l)
    (P.word.triangle l)

/-- **The parts of the middle corners have terms.** -/
theorem hasTerms_cubeSplitting (l : Bool) :
    HasTerms (fun P o => (P.splitting N l).G o) ∧ HasTerms fun P o => (P.splitting N l).H o := by
  obtain ⟨hs, hac, hmid⟩ := leads_middle l
  have hA := isLocal_corner l .a
  have hc := hac.symm ▸ isLocal_corner l .ac
  have fA := fun (P : Placed) o => fall_drop (hD := P.uncoloured) (e := P.split)
    (ι := braidThree l) (P.isPositive_three l) o (show BraidCorner.IsDrop 2 .ac .a by decide)
  have fT := fun (P : Placed) o => fall_drop (hD := P.uncoloured) (e := P.split)
    (ι := braidThree l) (P.isPositive_three l) o (show BraidCorner.IsDrop 1 .abc .ac by decide)
  have hr := fun (P : Placed) o =>
    isMiddleCorner_choice P.uncoloured P.split (braidThree l) o
  have sec := hasTerms_sectionMap (N := N) hs hc hA hr (fun P o => (fA P o).1) fun P o => (fA P o).2
  have ret := hasTerms_retractMap (N := N) hs hc hA hr (fun P o => (fA P o).1) fun P o => (fA P o).2
  have up := hasTerms_riseMap (N := N) (isLocal_corner l .ac) (isLocal_corner l .abc)
    (braidThree_eq l 1) hmid (fun P o => (fT P o).1) fun P o => (fT P o).2
  have down := hasTerms_fallMap (N := N) (isLocal_corner l .abc) (isLocal_corner l .ac)
    (braidThree_eq l 1) (leads_drop l 1 .abc .ac (by decide)) (fun P o => (fT P o).1)
    fun P o => (fT P o).2
  have fall := hasTerms_fallMap (N := N) (isLocal_corner l .ac) (isLocal_corner l .a)
    (braidThree_eq l 2) (leads_drop l 2 .ac .a (by decide)) (fun P o => (fA P o).1)
    fun P o => (fA P o).2
  exact ⟨sec.comp (fall.comp sec),
    (up.comp sec).comp (ret.comp (down.comp ((up.comp sec).comp ret)))⟩

section Turn

variable {l : Bool} {s : ℕ} (hs : s ∈ sectionStates l) {c cA cC : Fin 5 → Fin 2}
  (hc : IsLocal c (riseState l s)) (hA : IsLocal cA s) (hC : IsLocal cC (firstState l s))
  (u : ∀ (P : Placed) o, P.E.IsStepAt (P.split (.inr (braidThree l 2)))
    (localState P.uncoloured P.split o c) (localState P.uncoloured P.split o cA))
  (u' : ∀ (P : Placed) o, P.E.IsStepAt (P.split (.inr (braidThree l 0)))
    (localState P.uncoloured P.split o c) (localState P.uncoloured P.split o cC))
  (ha : ∀ (P : Placed) o,
    (localState P.uncoloured P.split o c (P.split (.inr (braidThree l 0))) : ℕ) = 1)
  (hb : ∀ (P : Placed) o,
    (localState P.uncoloured P.split o c (P.split (.inr (braidThree l 1))) : ℕ) = 0)
include hs hc hA hC

/-- **A turn and its inverse have terms.** -/
theorem hasTerms_turnEquiv :
    HasTerms (fun P o => (((P.word.triangle l).turnBack N P.uncoloured
        (P.isPositive_three l)).equiv (u P o) (u' P o) (ha P o) (hb P o)).toLinearMap) ∧
      HasTerms fun P o => (((P.word.triangle l).turnBack N P.uncoloured
        (P.isPositive_three l)).equiv (u P o) (u' P o) (ha P o) (hb P o)).symm.toLinearMap := by
  obtain ⟨-, -, down, downC, upC⟩ := leads_section l s hs
  have hr := fun (P : Placed) o => IsBraidTriangle.isMiddleCorner_of_step
    (c := fun i => P.split (.inr (braidThree l i))) P.uncoloured (P.isPositive_three l 2) (u P o)
    (ha P o) (hb P o)
  have nA := fun (P : Placed) o x hx => ((u P o).1 x hx).symm
  have vA := fun (P : Placed) o => (if_pos (P.isPositive_three l 2)).mp (u P o).2
  have nC := fun (P : Placed) o x hx => ((u' P o).1 x hx).symm
  have vC := fun (P : Placed) o => (if_pos (P.isPositive_three l 0)).mp (u' P o).2
  have sec := hasTerms_sectionMap (N := N) hs hc hA hr nA vA
  have ret := hasTerms_retractMap (N := N) hs hc hA hr nA vA
  have fall := hasTerms_fallMap (N := N) hc hA (braidThree_eq l 2) down nA vA
  have rise := hasTerms_riseMap (N := N) hC hc (braidThree_eq l 0) upC nC vC
  have turn : HasTerms fun (P : Placed) o =>
      ((P.word.triangle l).naturalSection N P.uncoloured (P.isPositive_three l 2)).turn
        (u P o) (u' P o) (ha P o) (hb P o) :=
    ((hasTerms_fallMap (N := N) hc hC (braidThree_eq l 0) downC nC vC).congr fun P o =>
      foamMap_stepFoam_eq_fallMap (P.isPositive_three l 0) (u' P o)).comp
      (sec.comp (fall.comp sec))
  exact ⟨turn, (ret.comp rise).comp (turn.comp (ret.comp rise))⟩

end Turn

/-- **An identification of equal local choices has terms.** -/
theorem hasTerms_stateCast {c c' : Fin 5 → Fin 2} {s : ℕ} (hc : IsLocal c s) (h : c = c') :
    HasTerms (fun (P : Placed) o => (stateCast N ℤ
        (congrArg (localState P.uncoloured P.split o) h)).toLinearMap) ∧
      HasTerms fun (P : Placed) o => (stateCast N ℤ
        (congrArg (localState P.uncoloured P.split o) h)).symm.toLinearMap := by
  subst h
  exact ⟨hasTerms_id (isPlacedWeb_local hc), hasTerms_id (isPlacedWeb_local hc)⟩

/-- The turns of a placed diagram. -/
noncomputable abbrev Placed.turns (P : Placed) (N : ℕ) : PairTurns P.split N ℤ :=
  pairTurns P.uncoloured P.split N (P.isPositive_three true) (P.isPositive_three false)
    (P.word.triangle true) (P.word.triangle false)

set_option maxRecDepth 4000 in
/-- **The turned pair and the turned corner have terms.** -/
theorem hasTerms_turned :
    (HasTerms (fun P o => ((P.turns N).b (hD := P.uncoloured) o).toLinearMap) ∧
      HasTerms fun P o => ((P.turns N).b (hD := P.uncoloured) o).symm.toLinearMap) ∧
    HasTerms (fun P o => ((P.turns N).ab (hD := P.uncoloured) o).toLinearMap) ∧
      HasTerms fun P o => ((P.turns N).ab (hD := P.uncoloured) o).symm.toLinearMap := by
  have hb := hasTerms_turnEquiv (N := N) (l := false) (s := 2) (by decide)
    (show IsLocal (BraidCorner.ac.choice upperThree) _ from isLocal_corner false .ac)
    (show IsLocal (BraidCorner.b.choice lowerThree) _ from isLocal_corner true .b)
    (show IsLocal (BraidCorner.c.choice upperThree) _ from isLocal_corner false .c)
    (fun P o => (P.turns N).step_qs (hD := P.uncoloured) o)
    (fun P o => (P.turns N).step_qs' (hD := P.uncoloured) o)
    (fun P o => (PairTurns.val_middle o).1.1) fun P o => (PairTurns.val_middle o).1.2
  have h₁ := hasTerms_turnEquiv (N := N) (l := false) (s := 3) (by decide)
    (c := ![1, 1, 0, 1, 0]) (by decide)
    (show IsLocal (BraidCorner.ab.choice lowerThree) _ from isLocal_corner true .ab)
    (cC := ![1, 0, 0, 1, 0]) (by decide)
    (fun P o => (P.turns N).step_pqs (hD := P.uncoloured) o)
    (fun P o => (P.turns N).step (hD := P.uncoloured) o 1 (by decide))
    (fun P o => (PairTurns.val_middle o).2.1.1) fun P o => (PairTurns.val_middle o).2.1.2
  have h₂ := hasTerms_turnEquiv (N := N) (l := true) (s := 9) (by decide)
    (c := ![1, 0, 1, 1, 0]) (by decide) (cA := ![1, 0, 0, 1, 0]) (by decide)
    (show IsLocal (BraidCorner.bc.choice upperThree) _ from isLocal_corner false .bc)
    (fun P o => (P.turns N).step (hD := P.uncoloured) o 2 (by decide))
    (fun P o => (P.turns N).step_prs (hD := P.uncoloured) o)
    (fun P o => (PairTurns.val_middle o).2.2.1) fun P o => (PairTurns.val_middle o).2.2.2
  refine ⟨hb, h₂.1.comp h₁.1, (h₁.2.comp h₂.2).congr fun P o => ?_⟩
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  unfold PairTurns.ab
  rw [LinearEquiv.symm_trans_apply]
  rfl

/-- **The shared corners have terms.** -/
theorem hasTerms_shared :
    (HasTerms (fun (P : Placed) o =>
        (PairTurns.bc P.uncoloured P.split N ℤ o).toLinearMap) ∧
      HasTerms fun (P : Placed) o =>
        (PairTurns.bc P.uncoloured P.split N ℤ o).symm.toLinearMap) ∧
    (HasTerms (fun (P : Placed) o =>
        (PairTurns.c P.uncoloured P.split N ℤ o).toLinearMap) ∧
      HasTerms fun (P : Placed) o =>
        (PairTurns.c P.uncoloured P.split N ℤ o).symm.toLinearMap) ∧
    HasTerms (fun (P : Placed) o =>
        (PairTurns.none P.uncoloured P.split N ℤ o).toLinearMap) ∧
      HasTerms fun (P : Placed) o =>
        (PairTurns.none P.uncoloured P.split N ℤ o).symm.toLinearMap :=
  ⟨hasTerms_stateCast (isLocal_corner true .bc) PairTurns.choice_eq.1,
    hasTerms_stateCast (isLocal_corner true .c) PairTurns.choice_eq.2.1,
    hasTerms_stateCast (isLocal_corner true .none) PairTurns.choice_eq.2.2⟩

/-- **The ways through the triple edges have terms.** -/
theorem hasTerms_triple :
    (∀ l, HasTerms (fun P o => P.word.tripleDown P.uncoloured N o l) ∧
      HasTerms fun P o => P.word.tripleUp P.uncoloured N o l) ∧
    HasTerms (fun P o => (P.word.tripleEdge P.uncoloured N o).toLinearMap) ∧
      HasTerms fun P o => (P.word.tripleEdge P.uncoloured N o).symm.toLinearMap := by
  obtain ⟨h, hA, hB⟩ := atoms_programs
  obtain ⟨hT, fA, eA, fB, eB⟩ := chainFits_programs
  have A : HasTerms fun P o => P.word.edgeMap P.uncoloured N o :=
    hasTerms_modelMap hA fA (fun _ _ => rfl)
      fun P o => P.word.modelWeb_congr P.uncoloured (P.base o) eA _ _
  have B : HasTerms fun P o => P.word.edgeMapBack P.uncoloured N o :=
    hasTerms_modelMap hB fB (fun _ _ => rfl)
      fun P o => P.word.modelWeb_congr P.uncoloured (P.base o) eB _ _
  exact ⟨fun l => ⟨hasTerms_modelMap (h l).1 (hT l).1
      (fun P o => P.word.modelWeb_corner P.uncoloured o l .abc (by cases l <;> rfl) _)
      fun _ _ => rfl, hasTerms_modelMap (h l).2 (hT l).2.1 (fun _ _ => rfl)
      fun P o => P.word.modelWeb_corner P.uncoloured o l .abc
        ((hT l).2.2.1.trans (by cases l <;> rfl)) _⟩,
    A, B.comp (A.comp B)⟩

/-- The way through the triple edge at the top of a cube of a placed diagram. -/
noncomputable abbrev Placed.trip (P : Placed) (N : ℕ) (o : Fin P.m → Fin 2) (l : Bool) :
    BraidCube.TopTrip ((P.splitting N l).cube o) (P.word.TripleSpace P.uncoloured N o l) :=
  P.word.topTrip P.uncoloured N P.isPositive_three o l

set_option maxRecDepth 4000 in
/-- **The maps of the tops have terms.** -/
theorem hasTerms_topMap :
    HasTerms (fun P o => BraidCube.topMap (P.trip N o true) (P.trip N o false)
        (P.word.tripleEdge P.uncoloured N o)) ∧
      HasTerms fun P o => BraidCube.topMap (P.trip N o false) (P.trip N o true)
        (P.word.tripleEdge P.uncoloured N o).symm := by
  obtain ⟨hT, hA, hB⟩ := hasTerms_triple (N := N)
  have top : ∀ l, HasTerms fun P o => ((P.splitting N l).cube o).topPart := fun l =>
    (hasTerms_id (isPlacedWeb_corner l .abc)).sub ((hasTerms_cubeSplitting l).2.comp
      (hasTerms_cubeMap l (show BraidCorner.IsDrop 1 .abc .ac by decide)))
  have trip := fun l => ((hT l).2.comp (hT l).1).comp (top l)
  exact ⟨((hT false).2.comp (hA.comp (hT true).1)).comp (trip true),
    ((hT true).2.comp (hB.comp (hT false).1)).comp (trip false)⟩

end FloerLinks.ThirdMove
