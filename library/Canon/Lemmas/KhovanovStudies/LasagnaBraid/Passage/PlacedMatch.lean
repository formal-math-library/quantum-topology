/-
The matching of the two split cubes of a placed third move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveMatched
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.MatchMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedSplit

/-!
# The split cubes of a placed diagram match

The maps of the matched cubes of a placed diagram also commute with the steps up.  Below the tops
both sides are chains of the model that agree.  At the tops, through the triple edges, they agree
beyond the way up from the second triple edge and down, after which the other equations make them
equal.

* `KhovanovStudies.LasagnaBraid.placedMatch`: the matching.
* `KhovanovStudies.LasagnaBraid.hasTerms_placedMatch`: its maps are pieces in the disc.
* `KhovanovStudies.LasagnaBraid.isShiftedPart_placedMatch`: they keep the degrees.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable (P : Placed) (N : ℕ) (o : Fin P.m → Fin 2)

/-- The turned pair of the matched cubes. -/
theorem matched_ab : (P.matched N o).ab = (P.turns N).ab (hD := P.uncoloured) o :=
  rfl

/-- The shared pair of the matched cubes. -/
theorem matched_bc : (P.matched N o).bc = PairTurns.bc P.uncoloured P.split N ℤ o :=
  rfl

/-- The turned corner of the matched cubes. -/
theorem matched_b : (P.matched N o).b = (P.turns N).b (hD := P.uncoloured) o :=
  rfl

/-- The shared lower corner of the matched cubes. -/
theorem matched_c : (P.matched N o).c = PairTurns.c P.uncoloured P.split N ℤ o :=
  rfl

/-- The shared bottom of the matched cubes. -/
theorem matched_none : (P.matched N o).none = PairTurns.none P.uncoloured P.split N ℤ o :=
  rfl

/-! ### The steps up below the tops -/

/-- Up at `a` to the first pair. -/
theorem matched_ab_up_fst (x : PlacedSpace P N true o .b) :
    (P.matched N o).ab (placedUp P N true o (show IsDrop 0 .ab .b by decide) x) =
      placedUp P N false o (show IsDrop 1 .bc .c by decide) ((P.matched N o).b x) := by
  have k₁ := (isModelChain_turned (P := P) (N := N) (o := o)).2.comp
    (isModelChain_up true (show IsDrop 0 BraidCorner.ab BraidCorner.b by decide))
    (by decide +kernel)
  have k₂ := (isModelChain_up false (show IsDrop 1 BraidCorner.bc BraidCorner.c by decide)).comp
    (isModelChain_turned (P := P) (N := N) (o := o)).1 (by decide +kernel)
  have e := LinearMap.congr_fun (k₁.eq_of_agreePacked k₂ (by decide +kernel)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  simp only [matched_ab, matched_b]
  exact e

/-- Up at `b` to the first pair, after the way back. -/
theorem matched_ab_up_mid (x : PlacedSpace P N true o .c) :
    (P.matched N o).ab (placedUp P N true o (show IsDrop 1 .ab .a by decide)
        ((placedCube P N true o).turnBack x)) =
      placedUp P N false o (show IsDrop 2 .bc .b by decide) ((P.matched N o).c x) := by
  have k₁ := ((isModelChain_turned (P := P) (N := N) (o := o)).2.comp
    (isModelChain_up true (show IsDrop 1 BraidCorner.ab BraidCorner.a by decide))
    (by decide +kernel)).comp ((isModelChain_retraction true).comp
      (isModelChain_up true (show IsDrop 0 BraidCorner.ac BraidCorner.c by decide))
      (by decide +kernel)) (by decide +kernel)
  have k₂ : IsModelChain P o (stateWeb (cornerState true .c)) [⟨riseWalk 3, 1, false⟩]
      (placedUp P N false o (show IsDrop 2 .bc .b by decide) ∘ₗ
        (PairTurns.c P.uncoloured P.split N ℤ o).toLinearMap) :=
    (isModelChain_up false (show IsDrop 2 BraidCorner.bc BraidCorner.b by decide)).comp_stateCast _
  have e := LinearMap.congr_fun (k₁.eq_of_agreePacked k₂ (by decide +kernel)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  simp only [matched_ab, matched_c, SplitCube.turnBack, placedCube_ret, placedCube_up,
    LinearMap.comp_apply]
  exact e

/-- Up at `c` to the last pair. -/
theorem matched_bc_up_last (x : PlacedSpace P N true o .b) :
    (P.matched N o).bc (placedUp P N true o (show IsDrop 2 .bc .b by decide) x) =
      placedUp P N false o (show IsDrop 1 .ab .a by decide)
        ((placedCube P N false o).turnBack ((P.matched N o).b x)) := by
  have k₁ : IsModelChain P o (stateWeb (cornerState true .b)) [⟨riseWalk 2, 1, false⟩]
      ((PairTurns.bc P.uncoloured P.split N ℤ o).toLinearMap ∘ₗ
        placedUp P N true o (show IsDrop 2 .bc .b by decide)) :=
    (isModelChain_up true (show IsDrop 2 BraidCorner.bc BraidCorner.b by decide)).stateCast_comp _
  have k₂ := ((isModelChain_up false (show IsDrop 1 BraidCorner.ab BraidCorner.a by decide)).comp
    ((isModelChain_retraction false).comp
      (isModelChain_up false (show IsDrop 0 BraidCorner.ac BraidCorner.c by decide))
      (by decide +kernel)) (by decide +kernel)).comp
    (isModelChain_turned (P := P) (N := N) (o := o)).1 (by decide +kernel)
  have e := LinearMap.congr_fun (k₁.eq_of_agreePacked k₂ (by decide +kernel)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  simp only [matched_bc, matched_b, SplitCube.turnBack, placedCube_ret, placedCube_up,
    LinearMap.comp_apply]
  exact e

/-- Up at `b` to the last pair. -/
theorem matched_bc_up_mid (x : PlacedSpace P N true o .c) :
    (P.matched N o).bc (placedUp P N true o (show IsDrop 1 .bc .c by decide) x) =
      placedUp P N false o (show IsDrop 0 .ab .b by decide) ((P.matched N o).c x) := by
  have k₁ : IsModelChain P o (stateWeb (cornerState true .c)) [⟨riseWalk 1, 1, false⟩]
      ((PairTurns.bc P.uncoloured P.split N ℤ o).toLinearMap ∘ₗ
        placedUp P N true o (show IsDrop 1 .bc .c by decide)) :=
    (isModelChain_up true (show IsDrop 1 BraidCorner.bc BraidCorner.c by decide)).stateCast_comp _
  have k₂ : IsModelChain P o (stateWeb (cornerState true .c)) [⟨riseWalk 1, 1, false⟩]
      (placedUp P N false o (show IsDrop 0 .ab .b by decide) ∘ₗ
        (PairTurns.c P.uncoloured P.split N ℤ o).toLinearMap) :=
    (isModelChain_up false (show IsDrop 0 BraidCorner.ab BraidCorner.b by decide)).comp_stateCast _
  have e := LinearMap.congr_fun (k₁.unique k₂) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  simp only [matched_bc, matched_c]
  exact e

/-- Up to the middle corner. -/
theorem matched_b_up (x : PlacedSpace P N true o .none) :
    (P.matched N o).b (placedUp P N true o (show IsDrop 1 .b .none by decide) x) =
      placedUp P N false o (show IsDrop 2 .c .none by decide) ((P.matched N o).none x) := by
  have k₁ := (isModelChain_turned (P := P) (N := N) (o := o)).1.comp
    (isModelChain_up true (show IsDrop 1 BraidCorner.b BraidCorner.none by decide))
    (by decide +kernel)
  have k₂ : IsModelChain P o (stateWeb (cornerState true .none)) [⟨riseWalk 3, 1, false⟩]
      (placedUp P N false o (show IsDrop 2 .c .none by decide) ∘ₗ
        (PairTurns.none P.uncoloured P.split N ℤ o).toLinearMap) :=
    (isModelChain_up false
      (show IsDrop 2 BraidCorner.c BraidCorner.none by decide)).comp_stateCast _
  have e := LinearMap.congr_fun (k₁.eq_of_agreePacked k₂ (by decide +kernel)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  simp only [matched_b, matched_none]
  exact e

/-- Up to the last corner. -/
theorem matched_c_up (x : PlacedSpace P N true o .none) :
    (P.matched N o).c (placedUp P N true o (show IsDrop 2 .c .none by decide) x) =
      placedUp P N false o (show IsDrop 1 .b .none by decide) ((P.matched N o).none x) := by
  have k₁ : IsModelChain P o (stateWeb (cornerState true .none)) [⟨riseWalk 2, 1, false⟩]
      ((PairTurns.c P.uncoloured P.split N ℤ o).toLinearMap ∘ₗ
        placedUp P N true o (show IsDrop 2 .c .none by decide)) :=
    (isModelChain_up true (show IsDrop 2 BraidCorner.c BraidCorner.none by decide)).stateCast_comp _
  have k₂ : IsModelChain P o (stateWeb (cornerState true .none)) [⟨riseWalk 2, 1, false⟩]
      (placedUp P N false o (show IsDrop 1 .b .none by decide) ∘ₗ
        (PairTurns.none P.uncoloured P.split N ℤ o).toLinearMap) :=
    (isModelChain_up false
      (show IsDrop 1 BraidCorner.b BraidCorner.none by decide)).comp_stateCast _
  have e := LinearMap.congr_fun (k₁.unique k₂) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
  simp only [matched_c, matched_none]
  exact e

/-! ### The tops through the triple edges -/

/-- Up at the middle crossing from the middle corner and down to the triple edge is the same
after down by the retraction and up at the last crossing. -/
theorem triple_programs : ∀ l : Bool,
    (agreePacked (stateWeb (cornerState l .ac))
        [⟨riseWalk (threeCrossing l 1), 1, false⟩, tripleStep l]
        ([digonStep l, (digonStep l).back, dropStep (lastCrossing l)] ++
          [⟨riseWalk (threeCrossing l 2), 1, false⟩] ++
          [⟨riseWalk (threeCrossing l 1), 1, false⟩, tripleStep l]) = true ∧
      lastWeb ([digonStep l, (digonStep l).back, dropStep (lastCrossing l)] ++
          [⟨riseWalk (threeCrossing l 2), 1, false⟩] ++
          [⟨riseWalk (threeCrossing l 1), 1, false⟩, tripleStep l])
        (stateWeb (cornerState l .ac)) =
        lastWeb [⟨riseWalk (threeCrossing l 1), 1, false⟩, tripleStep l]
          (stateWeb (cornerState l .ac)) ∧
      ∀ t ∈ [⟨riseWalk (threeCrossing l 1), 1, false⟩, tripleStep l] ++
          ([digonStep l, (digonStep l).back, dropStep (lastCrossing l)] ++
          [⟨riseWalk (threeCrossing l 2), 1, false⟩] ++
          [⟨riseWalk (threeCrossing l 1), 1, false⟩, tripleStep l]),
        t.walk.any (fun x => !x.2) = true) ∧
    lastWeb [⟨riseWalk (threeCrossing l 1), 1, false⟩] (stateWeb (cornerState l .ac)) =
      stateWeb (topState l) ∧
    lastWeb [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]
      (stateWeb (cornerState l .ac)) = stateWeb (cornerState l .a) ∧
    lastWeb ([digonStep l, (digonStep l).back, dropStep (lastCrossing l)] ++
        [⟨riseWalk (threeCrossing l 2), 1, false⟩]) (stateWeb (cornerState l .ac)) =
      stateWeb (cornerState l .ac) := by
  decide +kernel

/-- **The way down to a triple edge starts from the kernel at the top.** -/
theorem tripleDown_topPart (l : Bool) (x : PlacedSpace P N l o .abc) :
    P.word.tripleDown P.uncoloured N o l ((placedCube P N l o).topPart x) =
      P.word.tripleDown P.uncoloured N o l x := by
  obtain ⟨hag, w₁, w₂, w₃⟩ := triple_programs l
  have h₁ : IsDrop 1 BraidCorner.abc BraidCorner.ac := by decide
  have h₂ : IsDrop 2 BraidCorner.ac BraidCorner.a := by decide
  have k := (isModelChain_triple (P := P) (N := N) (o := o) l).1.comp (isModelChain_up l h₁) w₁
  have key := k.eq_of_agreePacked (k.comp
    ((isModelChain_up l h₂).comp (isModelChain_retraction l) w₂) w₃) hag
  set K := placedCube P N l o
  have e := LinearMap.congr_fun key (K.sec (K.ret (K.down h₁ x)))
  have z : placedRetraction P N l o (K.sec (K.ret (K.down h₁ x))) = 0 := K.ret_sec _
  simp only [LinearMap.comp_apply, z, map_zero] at e
  show P.word.tripleDown P.uncoloured N o l (x + placedUp P N l o h₁ (K.sec (K.ret (K.down h₁ x))))
    = _
  rw [map_add, e, add_zero]

/-- The map at the top, through the triple edges. -/
theorem matched_top_apply (x : PlacedSpace P N true o .abc) :
    (P.matched N o).top x = P.word.tripleUp P.uncoloured N o false
      (P.word.tripleEdge P.uncoloured N o (P.word.tripleDown P.uncoloured N o true
        (P.word.tripleUp P.uncoloured N o true (P.word.tripleDown P.uncoloured N o true x)))) := by
  rw [← tripleDown_topPart P N o true x, ← placedCube_topPart]
  rfl

/-- The idempotent at the top is twice the way down to the triple edge and up. -/
theorem topPart_eq_trip (l : Bool) (x : PlacedSpace P N l o .abc) :
    (placedCube P N l o).topPart x = P.word.tripleUp P.uncoloured N o l
      (P.word.tripleDown P.uncoloured N o l (P.word.tripleUp P.uncoloured N o l
        (P.word.tripleDown P.uncoloured N o l x))) := by
  have e : P.word.tripleUp P.uncoloured N o l (P.word.tripleDown P.uncoloured N o l
      (P.word.tripleUp P.uncoloured N o l (P.word.tripleDown P.uncoloured N o l
        (((P.splitting N l).cube o).topPart x)))) = ((P.splitting N l).cube o).topPart x :=
    (P.trip N o l).trip_trip x
  rw [placedCube_topPart, tripleDown_topPart] at e
  exact e.symm

/-- Down at `a'` from the top, in the steps of the split cubes. -/
theorem matched_top_down_fst (x : PlacedSpace P N true o .abc) :
    (placedCube P N false o).down (show IsDrop 0 .abc .bc by decide) ((P.matched N o).top x) =
      (P.matched N o).ab ((placedCube P N true o).down (show IsDrop 2 .abc .ab by decide)
        ((placedCube P N true o).topPart x)) := by
  rw [← placedCube_topPart]
  exact (P.matched N o).top_step.1 x

/-- Down at `c'` from the top, in the steps of the split cubes. -/
theorem matched_top_down_last (x : PlacedSpace P N true o .abc) :
    (placedCube P N false o).down (show IsDrop 2 .abc .ab by decide) ((P.matched N o).top x) =
      (P.matched N o).bc ((placedCube P N true o).down (show IsDrop 0 .abc .bc by decide)
        ((placedCube P N true o).topPart x)) := by
  rw [← placedCube_topPart]
  exact (P.matched N o).top_step.2 x

/-- Down at `c'` from the first pair, through the turn. -/
theorem matched_ab_down_last (x : PlacedSpace P N true o .ab) :
    (placedCube P N false o).down (show IsDrop 2 .bc .b by decide) ((P.matched N o).ab x) =
      (P.matched N o).c ((placedCube P N true o).turn
        ((placedCube P N true o).down (show IsDrop 1 .ab .a by decide) x)) := by
  refine ((P.matched N o).ab_step.2 x).trans ?_
  show (P.matched N o).c (_root_.GlFoam.DrawnDiagram.cubeMap N ℤ (P.isPositive_three true)
    (show IsDrop 0 .ac .c by decide) ((P.splitting N true).G o _)) = _
  rw [splitting_G]
  rfl

/-- Down at `b'` from the last pair, through the turn. -/
theorem matched_bc_down_mid (x : PlacedSpace P N true o .bc) :
    (placedCube P N false o).turn ((placedCube P N false o).down
        (show IsDrop 1 .ab .a by decide) ((P.matched N o).bc x)) =
      (P.matched N o).b ((placedCube P N true o).down (show IsDrop 2 .bc .b by decide) x) := by
  refine Eq.trans ?_ ((P.matched N o).bc_step.1 x)
  show _ = _root_.GlFoam.DrawnDiagram.cubeMap N ℤ (P.isPositive_three false)
    (show IsDrop 0 .ac .c by decide) ((P.splitting N false).G o _)
  rw [splitting_G]
  rfl

/-- Down at `a'` from the last pair, in the steps of the split cubes. -/
theorem matched_bc_down_fst (x : PlacedSpace P N true o .bc) :
    (placedCube P N false o).down (show IsDrop 0 .ab .b by decide) ((P.matched N o).bc x) =
      (P.matched N o).c ((placedCube P N true o).down (show IsDrop 1 .bc .c by decide) x) :=
  (P.matched N o).bc_step.2 x

/-- **Up at `a` to the top.** -/
theorem matched_top_up_fst (x : PlacedSpace P N true o .bc) :
    (P.matched N o).top (placedUp P N true o (show IsDrop 0 .abc .bc by decide) x) =
      (placedCube P N false o).topPart
        (placedUp P N false o (show IsDrop 2 .abc .ab by decide) ((P.matched N o).bc x)) := by
  obtain ⟨dt, ut⟩ := isModelChain_triple (P := P) (N := N) (o := o) true
  obtain ⟨df, uf⟩ := isModelChain_triple (P := P) (N := N) (o := o) false
  have kA := isModelChain_edge.comp (dt.comp (ut.comp (dt.comp
    (isModelChain_up true (show IsDrop 0 BraidCorner.abc BraidCorner.bc by decide))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  have kB : IsModelChain P o (stateWeb (cornerState true .bc)) _
      ((P.word.tripleDown P.uncoloured N o false ∘ₗ P.word.tripleUp P.uncoloured N o false ∘ₗ
        P.word.tripleDown P.uncoloured N o false ∘ₗ
          placedUp P N false o (show IsDrop 2 .abc .ab by decide)) ∘ₗ
        (PairTurns.bc P.uncoloured P.split N ℤ o).toLinearMap) :=
    (df.comp (uf.comp (df.comp
      (isModelChain_up false (show IsDrop 2 BraidCorner.abc BraidCorner.ab by decide))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).comp_stateCast _
  have kR := (isModelChain_cubeMap false
    (show IsDrop 0 BraidCorner.abc BraidCorner.bc by decide)).comp uf (by decide +kernel)
  have key := kA.eq_of_agreeBeyond kB kR (by decide +kernel) (LinearMap.ext fun y => by
    set K := placedCube P N true o
    set L := placedCube P N false o
    show L.down (show IsDrop 0 .abc .bc by decide) _ = L.down (show IsDrop 0 .abc .bc by decide) _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← matched_top_apply, ← topPart_eq_trip, matched_top_down_fst, K.down_topPart,
      L.down_topPart_last]
    show (P.matched N o).ab (K.down (show IsDrop 2 .abc .ab by decide)
          (K.up (show IsDrop 0 .abc .bc by decide) y) +
        K.up (show IsDrop 1 .ab .a by decide) (K.ret (K.down (show IsDrop 1 .abc .ac by decide)
          (K.up (show IsDrop 0 .abc .bc by decide) y)))) =
      L.down (show IsDrop 0 .abc .bc by decide)
          (L.up (show IsDrop 2 .abc .ab by decide) ((P.matched N o).bc y)) +
        L.up (show IsDrop 1 .bc .c by decide) (L.turn (L.ret (L.down
          (show IsDrop 1 .abc .ac by decide)
          (L.up (show IsDrop 2 .abc .ab by decide) ((P.matched N o).bc y)))))
    rw [K.down_up (show IsDrop 0 .abc .bc by decide) (show IsDrop 2 .bc .b by decide)
        (show IsDrop 2 .abc .ab by decide) (show IsDrop 0 .ab .b by decide) (by decide),
      K.down_up (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide)
        (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide) (by decide),
      L.down_up (show IsDrop 2 .abc .ab by decide) (show IsDrop 0 .ab .b by decide)
        (show IsDrop 0 .abc .bc by decide) (show IsDrop 2 .bc .b by decide) (by decide),
      L.down_up (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide)
        (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide) (by decide),
      L.ret_up, matched_bc_down_mid, map_add]
    refine (congrArg₂ (· + ·) (matched_ab_up_fst P N o _) (matched_ab_up_mid P N o _)).trans ?_
    rw [matched_bc_down_fst]
    exact add_comm _ _)
  rw [matched_top_apply, topPart_eq_trip]
  exact congrArg (P.word.tripleUp P.uncoloured N o false) (LinearMap.congr_fun key x)

/-- **Up at `c` to the top.** -/
theorem matched_top_up_last (x : PlacedSpace P N true o .ab) :
    (P.matched N o).top (placedUp P N true o (show IsDrop 2 .abc .ab by decide) x) =
      (placedCube P N false o).topPart
        (placedUp P N false o (show IsDrop 0 .abc .bc by decide) ((P.matched N o).ab x)) := by
  obtain ⟨dt, ut⟩ := isModelChain_triple (P := P) (N := N) (o := o) true
  obtain ⟨df, uf⟩ := isModelChain_triple (P := P) (N := N) (o := o) false
  have kA := isModelChain_edge.comp (dt.comp (ut.comp (dt.comp
    (isModelChain_up true (show IsDrop 2 BraidCorner.abc BraidCorner.ab by decide))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  have kB := (df.comp (uf.comp (df.comp
    (isModelChain_up false (show IsDrop 0 BraidCorner.abc BraidCorner.bc by decide))
    (by decide +kernel)) (by decide +kernel)) (by decide +kernel)).comp
    (isModelChain_turned (P := P) (N := N) (o := o)).2 (by decide +kernel)
  have kR := (isModelChain_cubeMap false
    (show IsDrop 2 BraidCorner.abc BraidCorner.ab by decide)).comp uf (by decide +kernel)
  have key := kA.eq_of_agreeBeyond kB kR (by decide +kernel) (LinearMap.ext fun y => by
    set K := placedCube P N true o
    set L := placedCube P N false o
    show L.down (show IsDrop 2 .abc .ab by decide) _ = L.down (show IsDrop 2 .abc .ab by decide) _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← matched_top_apply, ← topPart_eq_trip, matched_top_down_last, K.down_topPart_last,
      L.down_topPart]
    show (P.matched N o).bc (K.down (show IsDrop 0 .abc .bc by decide)
          (K.up (show IsDrop 2 .abc .ab by decide) y) +
        K.up (show IsDrop 1 .bc .c by decide) (K.turn (K.ret (K.down
          (show IsDrop 1 .abc .ac by decide) (K.up (show IsDrop 2 .abc .ab by decide) y))))) =
      L.down (show IsDrop 2 .abc .ab by decide)
          (L.up (show IsDrop 0 .abc .bc by decide) ((P.matched N o).ab y)) +
        L.up (show IsDrop 1 .ab .a by decide) (L.ret (L.down (show IsDrop 1 .abc .ac by decide)
          (L.up (show IsDrop 0 .abc .bc by decide) ((P.matched N o).ab y))))
    rw [K.down_up (show IsDrop 2 .abc .ab by decide) (show IsDrop 0 .ab .b by decide)
        (show IsDrop 0 .abc .bc by decide) (show IsDrop 2 .bc .b by decide) (by decide),
      K.down_up (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide)
        (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide) (by decide),
      L.down_up (show IsDrop 0 .abc .bc by decide) (show IsDrop 2 .bc .b by decide)
        (show IsDrop 2 .abc .ab by decide) (show IsDrop 0 .ab .b by decide) (by decide),
      L.down_up (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide)
        (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide) (by decide),
      K.ret_up, matched_ab_down_last, map_add]
    refine (congrArg₂ (· + ·) (matched_bc_up_last P N o _) (matched_bc_up_mid P N o _)).trans ?_
    rw [add_comm]
    exact congrArg (fun z => L.up (show IsDrop 0 .ab .b by decide) _ + L.up _ (L.turnBack z))
      ((P.matched N o).ab_step.1 y).symm)
  rw [matched_top_apply, topPart_eq_trip]
  exact congrArg (P.word.tripleUp P.uncoloured N o false) (LinearMap.congr_fun key x)

/-! ### The matching -/

/-- **The split cubes of a placed diagram match.** -/
def placedMatch : SplitMatch (placedCube P N true o) (placedCube P N false o) where
  top := (P.matched N o).top
  topBack := (P.matched N o).topInv
  ab := (P.matched N o).ab
  bc := (P.matched N o).bc
  b := (P.matched N o).b
  c := (P.matched N o).c
  none := (P.matched N o).none
  top_topPart x := by
    rw [← (P.matched N o).top_spec.1 x, ← (P.matched N o).top_spec.1, ← placedCube_topPart,
      BraidCube.topPart_topPart]
  topPart_top x := by
    rw [← (P.matched N o).top_spec.1 x, ← placedCube_topPart, BraidCube.topPart_topPart]
  topBack_topPart y := by
    rw [← (P.matched N o).top_spec.2.1 y, ← (P.matched N o).top_spec.2.1, ← placedCube_topPart,
      BraidCube.topPart_topPart]
  topPart_topBack y := by
    rw [← (P.matched N o).top_spec.2.1 y, ← placedCube_topPart, BraidCube.topPart_topPart]
  topBack_top x := ((P.matched N o).top_spec.2.2.1 x).trans (placedCube_topPart P N true o x)
  top_topBack y := ((P.matched N o).top_spec.2.2.2 y).trans (placedCube_topPart P N false o y)
  top_down_fst := matched_top_down_fst P N o
  top_down_last := matched_top_down_last P N o
  ab_down_mid := (P.matched N o).ab_step.1
  ab_down_last := matched_ab_down_last P N o
  bc_down_mid := matched_bc_down_mid P N o
  bc_down_fst := matched_bc_down_fst P N o
  b_down := (P.matched N o).bot_step.1
  c_down := (P.matched N o).bot_step.2
  top_up_fst := matched_top_up_fst P N o
  top_up_last := matched_top_up_last P N o
  ab_up_fst := matched_ab_up_fst P N o
  ab_up_mid := matched_ab_up_mid P N o
  bc_up_last := matched_bc_up_last P N o
  bc_up_mid := matched_bc_up_mid P N o
  b_up := matched_b_up P N o
  c_up := matched_c_up P N o

variable {N}

/-- **The maps of the matching have terms.** -/
theorem hasTerms_placedMatch :
    (HasTerms (fun (P : Placed) o => (placedMatch P N o).top) ∧
      HasTerms fun (P : Placed) o => (placedMatch P N o).topBack) ∧
    ((HasTerms (fun (P : Placed) o => (placedMatch P N o).ab.toLinearMap) ∧
        HasTerms fun (P : Placed) o => (placedMatch P N o).ab.symm.toLinearMap) ∧
      HasTerms (fun (P : Placed) o => (placedMatch P N o).bc.toLinearMap) ∧
        HasTerms fun (P : Placed) o => (placedMatch P N o).bc.symm.toLinearMap) ∧
    (HasTerms (fun (P : Placed) o => (placedMatch P N o).b.toLinearMap) ∧
      HasTerms fun (P : Placed) o => (placedMatch P N o).b.symm.toLinearMap) ∧
    (HasTerms (fun (P : Placed) o => (placedMatch P N o).c.toLinearMap) ∧
      HasTerms fun (P : Placed) o => (placedMatch P N o).c.symm.toLinearMap) ∧
    HasTerms (fun (P : Placed) o => (placedMatch P N o).none.toLinearMap) ∧
      HasTerms fun (P : Placed) o => (placedMatch P N o).none.symm.toLinearMap :=
  ⟨hasTerms_topMap, ⟨hasTerms_turned.2, hasTerms_shared.1⟩, hasTerms_turned.1,
    hasTerms_shared.2.1, hasTerms_shared.2.2⟩

variable {P}

/-- **The maps of the matching keep the degrees.** -/
theorem isShiftedPart_placedMatch :
    (IsShiftedPart true false 0 (fun o => (placedMatch P N o).top) ∧
      IsShiftedPart false true 0 fun o => (placedMatch P N o).topBack) ∧
    ((IsShiftedPart true false 0 (fun o => (placedMatch P N o).ab.toLinearMap) ∧
        IsShiftedPart false true 0 fun o => (placedMatch P N o).ab.symm.toLinearMap) ∧
      IsShiftedPart true false 0 (fun o => (placedMatch P N o).bc.toLinearMap) ∧
        IsShiftedPart false true 0 fun o => (placedMatch P N o).bc.symm.toLinearMap) ∧
    (IsShiftedPart true false 0 (fun o => (placedMatch P N o).b.toLinearMap) ∧
      IsShiftedPart false true 0 fun o => (placedMatch P N o).b.symm.toLinearMap) ∧
    (IsShiftedPart true false 0 (fun o => (placedMatch P N o).c.toLinearMap) ∧
      IsShiftedPart false true 0 fun o => (placedMatch P N o).c.symm.toLinearMap) ∧
    IsShiftedPart true false 0 (fun o => (placedMatch P N o).none.toLinearMap) ∧
      IsShiftedPart false true 0 fun o => (placedMatch P N o).none.symm.toLinearMap := by
  obtain ⟨⟨t, t'⟩, ⟨a, a'⟩, ⟨b, c, n⟩, pab, pbc, pb, pc, pn⟩ :=
    And.intro (P.isNatural_matched N).top (And.intro (P.isNatural_matched N).pairs
      (And.intro (P.isNatural_matched N).singles (P.isNatural_matched N).symm_part))
  exact ⟨⟨isShiftedPart_of_isNaturalPart true t, isShiftedPart_of_isNaturalPart false t'⟩,
    ⟨⟨isShiftedPart_of_isNaturalPart true a,
        isShiftedPart_of_isNaturalPart false (a.symm pab)⟩,
      isShiftedPart_of_isNaturalPart true a',
        isShiftedPart_of_isNaturalPart false (a'.symm pbc)⟩,
    ⟨isShiftedPart_of_isNaturalPart true b, isShiftedPart_of_isNaturalPart false (b.symm pb)⟩,
    ⟨isShiftedPart_of_isNaturalPart true c, isShiftedPart_of_isNaturalPart false (c.symm pc)⟩,
    isShiftedPart_of_isNaturalPart true n, isShiftedPart_of_isNaturalPart false (n.symm pn)⟩

end KhovanovStudies.LasagnaBraid

end
