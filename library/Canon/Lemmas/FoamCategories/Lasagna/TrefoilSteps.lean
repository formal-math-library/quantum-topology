/-
The differential of the trefoil out of the resolution with three thick edges.
-/
import Canon.Lemmas.FoamCategories.KhRTwo.SideColouring
import Canon.Lemmas.FoamCategories.KhRTwo.StepMaps
import Canon.Lemmas.FoamCategories.Lasagna.TrefoilCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleMaps

/-!
# The steps of the trefoil

In the resolution of the trefoil with three thick edges every part between two crossings is a circle
for two pigments.  Smoothing a crossing merges the two circles that end there, and in the
coordinates of the state spaces at zero the differential is the multiplication of their labels, up
to a sign.

* `Supplements.Trefoil.exists_merge`: the part of the differential at a crossing.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat.KhRTwo FoamCat.Sl2 KhovanovB.CubeCommutes

noncomputable section

namespace Supplements.Trefoil

set_option maxSynthPendingDepth 3

/-- The resolution of the trefoil with three thick edges. -/
def allThick : trefoil.State := fun _ => (1 : Fin 2)

/-- The resolution in which only the crossing `d` is smoothed. -/
def smoothedAt (d : Fin 3) : trefoil.State :=
  fun c : Fin 3 => if c = d then (0 : Fin 2) else (1 : Fin 2)

theorem val_allThick (c : Fin 3) : (allThick c : ℕ) = 1 := rfl

theorem val_smoothedAt (c d : Fin 3) : (smoothedAt d c : ℕ) = if c = d then 0 else 1 :=
  apply_ite (fun x : Fin 2 => (x : ℕ)) (c = d) 0 1

/-- The position at which a segment starts, as a side. -/
def side (e : Fin trefoil.numEdges) : Bool := (finProdFinEquiv.symm e : Fin 11 × Fin 2).2 = 1

theorem side_row (j : Fin 11) (p : Fin 2) : side (row j p) = decide (p = 1) :=
  congrArg (fun x : Fin 11 × Fin 2 => decide (x.2 = 1)) (finProdFinEquiv.symm_apply_apply (j, p))

/-- The pigments of the sides. -/
def pigments (r : trefoil.State) (e : Fin (trefoil.resolution r).numEdges) : Finset (Fin 2) :=
  sideColour r side (trefoil.pieceAt r e)

/-- They colour the resolutions. -/
theorem isColouring_pigments (r : trefoil.State) :
    (trefoil.resolution r).IsColouring (pigments r) := by
  have h₁ (c : Fin 3) : trefoil.strand (c, true) = row (crossingRow c) 1 :=
    congrFun (cornerSegment_trefoil c) 0
  have h₂ (c : Fin 3) : trefoil.strand (c, false) = row (crossingRow c) 0 :=
    congrFun (cornerSegment_trefoil c) 1
  have h₃ (c : Fin 3) : trefoil.succEdge (trefoil.strand (c, true)) = row (crossingRow c + 1) 0 :=
    congrFun (cornerSegment_trefoil c) 2
  have h₄ (c : Fin 3) : trefoil.succEdge (trefoil.strand (c, false)) = row (crossingRow c + 1) 1 :=
    congrFun (cornerSegment_trefoil c) 3
  refine isColouring_sideColour isUncoloured_trefoil (fun e he => ?_) (fun c => ?_) (fun c => ?_)
    fun c => ?_
  · obtain ⟨j, p, rfl⟩ := exists_row e
    rw [succEdge_row, if_neg (isPlain_row_iff.1 he), side_row, side_row]
  · rw [h₁ c, h₂ c, side_row, side_row]; rfl
  · rw [h₃ c, h₁ c, side_row, side_row]; rfl
  · rw [h₄ c, h₁ c, side_row, side_row]

/-- The circle of a segment in the resolution with three thick edges. -/
def thickCircle (e : {e : Fin (trefoil.resolution allThick).numEdges //
    (trefoil.resolution allThick).thickness e = 1}) : Fin 3 :=
  pieceLabel regionOf (trefoil.pieceAt allThick e.1)

/-- Whether a part of the closed braid is away from the crossing `d`; the two others end there. -/
def isAway (d a : Fin 3) : Bool := a = d + 1

theorem isAway_surjective : ∀ d : Fin 3, Function.Surjective (isAway d) := by decide

/-- Smoothing a crossing merges the two circles there. -/
theorem refines_isAway (d : Fin 3) : Refines id (isAway d) (d - 1) d := by
  refine ⟨?_, ?_, fun u v => ?_⟩
  · revert d
    decide
  · revert d
    decide
  · revert d u v
    decide

/-- The circle of a segment in the resolution with the crossing `d` smoothed. -/
def smoothedCircle (d : Fin 3) (e : {e : Fin (trefoil.resolution (smoothedAt d)).numEdges //
    (trefoil.resolution (smoothedAt d)).thickness e = 1}) : Bool :=
  pieceLabel (fun e => isAway d (regionOf e)) (trefoil.pieceAt (smoothedAt d) e.1)

theorem isCircleMap_thickCircle : IsCircleMap thickCircle := by
  refine isCircleMap_trefoil (π := id) (fun a => .inl rfl) Function.surjective_id fun a b =>
    ⟨fun h => (show a = b from h) ▸ .refl _, fun h => ?_⟩
  induction h with
  | rel a b h => exact absurd h.1 (by rw [val_allThick]; exact one_ne_zero)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

theorem isCircleMap_smoothedCircle (d : Fin 3) : IsCircleMap (smoothedCircle d) := by
  refine isCircleMap_trefoil (r := smoothedAt d) (fun a => ?_) (isAway_surjective d) fun a b =>
    ⟨fun h => ?_, fun h => ?_⟩
  · rw [val_smoothedAt, val_smoothedAt]
    revert a d
    decide
  · have key : ∀ a b d : Fin 3, isAway d a = isAway d b →
        a = b ∨ b = d ∧ b = a + 1 ∨ a = d ∧ a = b + 1 := by decide
    rcases key a b d h with rfl | ⟨hd, hb⟩ | ⟨hd, ha⟩
    · exact .refl _
    · exact .rel _ _ ⟨by rw [val_smoothedAt, if_pos hd], hb⟩
    · exact .symm _ _ (.rel _ _ ⟨by rw [val_smoothedAt, if_pos hd], ha⟩)
  · induction h with
    | rel a b h =>
      obtain ⟨h, rfl⟩ := h
      rw [val_smoothedAt] at h
      revert a d
      decide
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The crossings are positive. -/
theorem isPositive_trefoil (c : Fin 3) : trefoil.IsPositive c :=
  (BraidDrawing.isPositive_iff trefoilWord c).2 (by revert c; decide)

/-- Smoothing one crossing is a step. -/
theorem isStepAt_smoothedAt (d : Fin 3) : trefoil.IsStepAt d allThick (smoothedAt d) := by
  refine ⟨fun (c : Fin 3) hc => Fin.ext ((val_smoothedAt c d).trans (if_neg hc)), ?_⟩
  · rw [if_pos (isPositive_trefoil d), val_smoothedAt, if_pos rfl, val_allThick]

/-- Its part of the differential. -/
theorem transition_smoothedAt (d : Fin 3) (k : Type) [CommRing k] :
    trefoil.transition 2 k allThick (smoothedAt d) = trefoil.stepSign d allThick •
      StateSpace.foamMap 2 k (trefoil.stepFoam (isStepAt_smoothedAt d)) := by
  classical
  refine (Finset.sum_eq_single (d : Fin trefoil.numCrossings) (fun c _ hc => dif_neg fun h => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans (dif_pos (isStepAt_smoothedAt d))
  have := congrArg Fin.val (h.1 d hc.symm)
  rw [val_smoothedAt, if_pos rfl, val_allThick] at this
  exact absurd this zero_ne_one

/-- A plain segment of a part of the closed braid, in a resolution. -/
theorem exists_plain (r : trefoil.State) (a : Fin 3) :
    ∃ e : {e : Fin (trefoil.resolution r).numEdges // (trefoil.resolution r).thickness e = 1},
      trefoil.pieceAt r e.1 = .inl (row (crossingRow a + 1) 0) := by
  have hp : trefoil.IsPlain (row (crossingRow a + 1) 0) := isPlain_row_iff.2 (by revert a; decide)
  have h : trefoil.pieceThickness r (.inl (row (crossingRow a + 1) 0)) = 1 := by
    simp [pieceThickness, hp, isUncoloured_trefoil _]
  obtain ⟨e, he⟩ := trefoil.exists_pieceAt (r := r) (by rw [h]; exact one_ne_zero)
  exact ⟨⟨e, (congrArg _ he).trans h⟩, he⟩

/-- A thin segment of a ladder, in a resolution. -/
theorem exists_ladder (r : trefoil.State) (c : Fin 3) {i : Fin 8}
    (hi : ladderLabel 1 1 (r c) i = 1) :
    ∃ e : {e : Fin (trefoil.resolution r).numEdges // (trefoil.resolution r).thickness e = 1},
      trefoil.pieceAt r e.1 = .inr ((c : Fin trefoil.numCrossings), i) := by
  have h : trefoil.pieceThickness r (.inr ((c : Fin trefoil.numCrossings), i)) = 1 :=
    (FloerLinks.TraceMatching.pieceThickness_inr isUncoloured_trefoil i).trans hi
  obtain ⟨e, he⟩ := trefoil.exists_pieceAt (r := r) (by rw [h]; exact one_ne_zero)
  exact ⟨⟨e, (congrArg _ he).trans h⟩, he⟩

variable {κ : StateSpace 2 ℤ (trefoil.resolution allThick) →+ ((Fin 3 → Bool) → ℤ)}

/-- **The part of the differential at a crossing** merges the two circles there, up to a sign. -/
theorem exists_merge (hκ : IsReduction thickCircle (pigments allThick) κ) (d : Fin 3) :
    ∃ κ' : StateSpace 2 ℤ (trefoil.resolution (smoothedAt d)) →+ ((Bool → Bool) → ℤ),
      IsReduction (smoothedCircle d) (pigments (smoothedAt d)) κ' ∧ ∃ σ : ℤˣ, ∀ x,
        κ' (trefoil.transition 2 ℤ allThick (smoothedAt d) x) =
          (σ : ℤ) • edgeLin id (isAway d) (d - 1) d (κ x) := by
  obtain ⟨κ', h'⟩ := exists_isReduction (isCircleMap_smoothedCircle d)
    (isColouring_pigments (smoothedAt d))
  have hX (a : Fin 3) : ∃ e e', trefoil.pieceAt (smoothedAt d) e.1 = trefoil.pieceAt allThick e'.1 ∧
      smoothedCircle d e = isAway d a ∧ thickCircle e' = id a ∧
        pigmentSign (pigments (smoothedAt d)) e.1 = pigmentSign (pigments allThick) e'.1 := by
    obtain ⟨e, he⟩ := exists_plain (smoothedAt d) a
    obtain ⟨e', he'⟩ := exists_plain allThick a
    have ha := (regionOf_row (crossingRow a + 1) 0).trans (region_crossingRow a).2
    refine ⟨e, e', he.trans he'.symm, ?_, ?_, ?_⟩
    · rw [smoothedCircle, he]
      exact congrArg (isAway d) ha
    · rw [thickCircle, he']
      exact ha
    · rw [pigmentSign, pigmentSign, pigments, pigments, he, he']
      rfl
  have hd : region (crossingRow d) = d - 1 ∧ region (crossingRow d + 1) = d := by
    clear h' κ' hX
    revert d
    decide
  have corner (i : Fin 4) : regionOf (cornerSegment trefoil d i) = ![d - 1, d - 1, d, d] i := by
    rw [cornerSegment_trefoil]
    fin_cases i
    exacts [(regionOf_row _ _).trans hd.1, (regionOf_row _ _).trans hd.1,
      (regionOf_row _ _).trans hd.2, (regionOf_row _ _).trans hd.2]
  have hc : ∃ e e', trefoil.pieceAt (smoothedAt d) e.1 = .inr ((d : Fin trefoil.numCrossings), 0) ∧
      trefoil.pieceAt (smoothedAt d) e'.1 = .inr ((d : Fin trefoil.numCrossings), 1) ∧
        (smoothedCircle d e = isAway d (d - 1) ∧ smoothedCircle d e' = isAway d d ∨
          smoothedCircle d e = isAway d d ∧ smoothedCircle d e' = isAway d (d - 1)) := by
    obtain ⟨e, he⟩ := exists_ladder (smoothedAt d) d (i := 0) rfl
    obtain ⟨e', he'⟩ := exists_ladder (smoothedAt d) d (i := 1) rfl
    refine ⟨e, e', he, he', .inl ⟨?_, ?_⟩⟩
    · rw [smoothedCircle, he]
      exact congrArg (isAway d) (corner 0)
    · rw [smoothedCircle, he']
      exact (congrArg (isAway d) (corner 1)).trans (refines_isAway d).2.1
  have hc' : ∃ e e', trefoil.pieceAt allThick e.1 = .inr ((d : Fin trefoil.numCrossings), 0) ∧
      trefoil.pieceAt allThick e'.1 = .inr ((d : Fin trefoil.numCrossings), 6) ∧
        (thickCircle e = id (d - 1) ∧ thickCircle e' = id d ∨
          thickCircle e = id d ∧ thickCircle e' = id (d - 1)) := by
    obtain ⟨e, he⟩ := exists_ladder allThick d (i := 0) rfl
    obtain ⟨e', he'⟩ := exists_ladder allThick d (i := 6) rfl
    refine ⟨e, e', he, he', .inl ⟨?_, ?_⟩⟩
    · rw [thickCircle, he]
      exact corner 0
    · rw [thickCircle, he']
      exact corner 2
  obtain ⟨-, σ, -, hσ⟩ := h'.exists_signs hκ isUncoloured_trefoil (d := d)
    (fun c hc => ((isStepAt_smoothedAt d).1 c hc).symm)
    ((if_pos (isPositive_trefoil d)).mp (isStepAt_smoothedAt d).2) (.inr (refines_isAway d))
    (isAway_surjective d) Function.surjective_id hX hc hc'
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, trefoil.stepSign d allThick = s := ⟨_, rfl⟩
  refine ⟨κ', h', s * σ, fun x => ?_⟩
  rw [transition_smoothedAt, hs, LinearMap.smul_apply, map_zsmul,
    foamMap_stepFoam_eq_fallMap (isPositive_trefoil d), hσ, smul_smul, Units.val_mul]

end Supplements.Trefoil
