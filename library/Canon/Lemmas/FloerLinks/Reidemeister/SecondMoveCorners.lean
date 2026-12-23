/-
The corrections in the maps of a standard parallel second move as stacks of pieces.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveChain
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveFoams

/-!
# The corrections at a standard parallel bigon

The maps into and out of both crossings thick are stacks of membranes, pinches and the straight
pieces, so they are pieces in the disc, read off the standard position, whatever lies outside.

* `FoamCat.StandardBigon.intoThick`, `FoamCat.StandardBigon.fromThick`: the pieces.
* `FoamCat.StandardBigon.isPieceSum_intoThick`, `FoamCat.StandardBigon.isPieceSum_fromThick`: the
  maps are these pieces.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardBigon

/-- The positive crossing of the standard bigon: the lower one if the first strand is on top. -/
def posIndex (pos : Bool) : Fin 2 := bif pos then 0 else 1

/-- The negative crossing of the standard bigon. -/
def negIndex (pos : Bool) : Fin 2 := bif pos then 1 else 0

/-- The two crossings differ. -/
theorem posIndex_ne (pos : Bool) : posIndex pos ≠ negIndex pos := by
  cases pos <;> decide

/-- The choice with the crossing `i` smoothed and the other thick. -/
abbrev oneSmooth (i : Fin 2) : Fin 2 → Fin 2 := Function.update (fun _ => 1) i 0

/-- From one crossing smoothed to both thick. -/
theorem step_thick (i : Fin 2) : (∀ d, d ≠ i → (1 : Fin 2) = oneSmooth i d) ∧
    ((1 : Fin 2) : ℕ) = (oneSmooth i i : ℕ) + 1 := by
  refine ⟨fun d hd => ?_, ?_⟩
  · simp [Function.update_of_ne hd]
  · simp

/-- From both crossings smoothed to one thick. -/
theorem step_smooth {i j : Fin 2} (h : i ≠ j) :
    (∀ d, d ≠ j → oneSmooth i d = 0) ∧ oneSmooth i j = 1 ∧
      (oneSmooth i j : ℕ) = ((0 : Fin 2) : ℕ) + 1 := by
  revert h i j
  decide

variable (N : ℕ) (pos : Bool)

/-- The membrane up from the crossing `i` smoothed to both thick. -/
noncomputable def thickRise (i : Fin 2) : LocalTerm N :=
  riseTerm N pos (a := oneSmooth i) (a' := fun _ => 1) (c := i) (step_thick i).1 (step_thick i).2

/-- The membrane down from both thick to the crossing `i` smoothed. -/
noncomputable def thickFall (i : Fin 2) : LocalTerm N :=
  fallTerm N pos (a := oneSmooth i) (a' := fun _ => 1) (c := i) (step_thick i).1 (step_thick i).2

/-- The membrane up from both smoothed to the crossing `j` thick. -/
noncomputable def smoothRise {i j : Fin 2} (h : i ≠ j) : LocalTerm N :=
  riseTerm N pos (a := fun _ => 0) (a' := oneSmooth i) (c := j) (step_smooth h).1
    (step_smooth h).2.2

/-- The membrane down from the crossing `j` thick to both smoothed. -/
noncomputable def smoothFall {i j : Fin 2} (h : i ≠ j) : LocalTerm N :=
  fallTerm N pos (a := fun _ => 0) (a' := oneSmooth i) (c := j) (step_smooth h).1
    (step_smooth h).2.2

/-- Up at the crossing `i`, through the pinch and down again. -/
noncomputable def roundTerms (i : Fin 2) : List (LocalTerm N) :=
  stackTerms [thickRise N pos i] (stackTerms (pinchTerms N pos) [thickFall N pos i])

/-- From the strands into both crossings thick. -/
noncomputable def intoThick : List (LocalTerm N) :=
  (stackTerms
    (stackTerms [straightTerm N pos] [smoothRise N pos (posIndex_ne pos)])
    (stackTerms (roundTerms N pos (posIndex pos))
      (stackTerms [thickRise N pos (posIndex pos)] (pinchTerms N pos)))).map
    (scaleTerm ((-(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
      outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) : ℤ) : SymPoly N ℤ))

/-- Out of both crossings thick to the strands. -/
noncomputable def fromThick : List (LocalTerm N) :=
  (stackTerms
    (stackTerms (stackTerms (pinchTerms N pos) [thickFall N pos (negIndex pos)])
      (roundTerms N pos (negIndex pos)))
    (stackTerms [smoothFall N pos (posIndex_ne pos).symm] (unstraightTerms N pos))).map
    (scaleTerm ((-(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
      outerSign (posIndex pos) (oneSmooth (negIndex pos))) : ℤ) : SymPoly N ℤ))

variable {N pos} {E' : DrawnDiagram} {m : ℕ} (hs' : SameInside (bigon pos) E' disc 0 m)
  (hf' : FitsDisc E' disc m) (hu' : ∀ x, E'.colour x = 1)
  (e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings) (hec : ∀ c, e (.inr c) = crossingIndex hs' c)
  (heo : ∀ b, (e (.inl b) : ℕ) = b)

include hec

/-- The choices at the crossings of the bigon. -/
theorem val_splitState_crossingIndex (o : Fin m → Fin 2) (l : Fin 2 → Fin 2) (c : Fin 2) :
    (splitState hu' e (o, l) (crossingIndex hs' c) : ℕ) = l c := by
  rw [← hec, val_splitState]
  rfl

include heo in
omit hec in
/-- States with the same choices outside agree there. -/
theorem sameOuter_splitState (o : Fin m → Fin 2) (l l' : Fin 2 → Fin 2) :
    SameOuter E' E' m (splitState hu' e (o, l)) (splitState hu' e (o, l')) := by
  intro d d' hdd hd
  obtain rfl := Fin.ext hdd
  rw [show d = e (.inl ⟨d, hd⟩) from Fin.ext (heo ⟨d, hd⟩).symm, val_splitState, val_splitState]
  rfl

include hs' hf' heo in
omit hec in
/-- Their webs agree on and outside the disc. -/
theorem webSupport_splitState (o : Fin m → Fin 2) (l l' : Fin 2 → Fin 2) :
    webSupport (E'.resolution (splitState hu' e (o, l))) \ interior disc =
      webSupport (E'.resolution (splitState hu' e (o, l'))) \ interior disc :=
  webSupport_bigon_eq hs' hf' hu' (sameOuter_splitState hu' e heo o l l')

include hf'

omit hec in
include hu' in
/-- The membrane up at a crossing of the bigon, however it is named. -/
theorem isPieceSum_riseMap_at {r r' : E'.State} {a a' : Fin 2 → Fin 2} {c : Fin 2}
    {d : Fin E'.numCrossings} (hd : d = crossingIndex hs' c)
    (ha : ∀ x, (r (crossingIndex hs' x) : ℕ) = a x)
    (ha' : ∀ x, (r' (crossingIndex hs' x) : ℕ) = a' x) (hne : ∀ x, x ≠ c → a' x = a x)
    (hc : (a' c : ℕ) = a c + 1) (hne' : ∀ x, x ≠ d → r' x = r x)
    (hc' : (r' d : ℕ) = r d + 1) :
    IsPieceSum disc [riseTerm N pos hne hc] (riseMap N hne' hc') := by
  subst hd
  exact isPieceSum_riseMap hs' hf' hu' ha ha' hne hc hne' hc'

omit hec in
include hu' in
/-- The membrane down at a crossing of the bigon, however it is named. -/
theorem isPieceSum_fallMap_at {r r' : E'.State} {a a' : Fin 2 → Fin 2} {c : Fin 2}
    {d : Fin E'.numCrossings} (hd : d = crossingIndex hs' c)
    (ha : ∀ x, (r (crossingIndex hs' x) : ℕ) = a x)
    (ha' : ∀ x, (r' (crossingIndex hs' x) : ℕ) = a' x) (hne : ∀ x, x ≠ c → a' x = a x)
    (hc : (a' c : ℕ) = a c + 1) (hne' : ∀ x, x ≠ d → r' x = r x)
    (hc' : (r' d : ℕ) = r d + 1) :
    IsPieceSum disc [fallTerm N pos hne hc] (fallMap N hne' hc') := by
  subst hd
  exact isPieceSum_fallMap hs' hf' hu' ha ha' hne hc hne' hc'

/-- The membrane up to both thick. -/
theorem isPieceSum_thickRise (o : Fin m → Fin 2) (i : Fin 2) :
    IsPieceSum disc [thickRise N pos i]
      (riseMap N (splitState_update hu' e i o).1 (splitState_update hu' e i o).2) :=
  isPieceSum_riseMap_at hs' hf' hu' (hec i) (val_splitState_crossingIndex hs' hu' e hec o _)
    (val_splitState_crossingIndex hs' hu' e hec o _) (step_thick i).1 (step_thick i).2
    (splitState_update hu' e i o).1 (splitState_update hu' e i o).2

/-- The membrane down from both thick. -/
theorem isPieceSum_thickFall (o : Fin m → Fin 2) (i : Fin 2) :
    IsPieceSum disc [thickFall N pos i]
      (fallMap N (splitState_update hu' e i o).1 (splitState_update hu' e i o).2) :=
  isPieceSum_fallMap_at hs' hf' hu' (hec i) (val_splitState_crossingIndex hs' hu' e hec o _)
    (val_splitState_crossingIndex hs' hu' e hec o _) (step_thick i).1 (step_thick i).2
    (splitState_update hu' e i o).1 (splitState_update hu' e i o).2

/-- The pinch. -/
theorem isPieceSum_thickPinch (o : Fin m → Fin 2) :
    IsPieceSum disc (pinchTerms N pos)
      ((isParallelBigon' hs' hf').bigonPinchMap N hu'
        (IsParallelBigon.splitState_thick hu' e (hec 0) (hec 1) o).1
        (IsParallelBigon.splitState_thick hu' e (hec 0) (hec 1) o).2) :=
  isPieceSum_bigonPinchMap hs' hf' hu' _ _

include heo

/-- The round trip at a crossing. -/
theorem isPieceSum_roundTerms (o : Fin m → Fin 2) (i : Fin 2) :
    IsPieceSum disc (roundTerms N pos i)
      ((isParallelBigon' hs' hf').cornerRound N hu' e (hec 0) (hec 1) i o) :=
  (isPieceSum_thickRise hs' hf' hu' e hec o i).comp
    ((isPieceSum_thickPinch hs' hf' hu' e hec o).comp (isPieceSum_thickFall hs' hf' hu' e hec o i)
      rfl)
    (webSupport_splitState hs' hf' hu' e heo o _ _)

variable {E : DrawnDiagram} (hu : ∀ x, E.colour x = 1) (eD : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings)
  (o : Fin m → Fin 2)
  {φ : StateSpace N ℤ (E.resolution (splitState hu eD (o, Fin.elim0))) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (E'.resolution (splitState hu' e (o, fun _ => 0)))}
  (supp : webSupport (E'.resolution (splitState hu' e (o, fun _ => 0))) \ interior disc =
    webSupport (E.resolution (splitState hu eD (o, Fin.elim0))) \ interior disc)

include supp

/-- **The map from the strands into both thick** is its pieces. -/
theorem isPieceSum_intoThick (straight : IsPieceSum disc [straightTerm N pos] φ) :
    IsPieceSum disc (intoThick N pos)
      (((-(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
          outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) : ℤ) : SymPoly N ℤ) •
        ((isParallelBigon' hs' hf').cornerUp N hu' e (hec 0) (hec 1) (posIndex pos) o).comp
          ((riseMap N
            (splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
              (step_smooth (posIndex_ne pos)).2.1).1
            (splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
              (step_smooth (posIndex_ne pos)).2.1).2).comp φ)) := by
  refine IsPieceSum.smul ?_ _
  have hR : IsPieceSum disc [smoothRise N pos (posIndex_ne pos)] (riseMap N
      (splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
        (step_smooth (posIndex_ne pos)).2.1).1
      (splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
        (step_smooth (posIndex_ne pos)).2.1).2) :=
    isPieceSum_riseMap_at hs' hf' hu' (hec (negIndex pos))
      (val_splitState_crossingIndex hs' hu' e hec o _)
      (val_splitState_crossingIndex hs' hu' e hec o _) (step_smooth (posIndex_ne pos)).1
      (step_smooth (posIndex_ne pos)).2.2 _ _
  exact (straight.comp hR supp).comp
    ((isPieceSum_roundTerms hs' hf' hu' e hec heo o (posIndex pos)).comp
      ((isPieceSum_thickRise hs' hf' hu' e hec o (posIndex pos)).comp
        (isPieceSum_thickPinch hs' hf' hu' e hec o) (webSupport_splitState hs' hf' hu' e heo o _ _))
      rfl)
    ((webSupport_splitState hs' hf' hu' e heo o _ (fun _ => 0)).trans supp)

omit supp in
/-- **The map from both thick to the strands** is its pieces. -/
theorem isPieceSum_fromThick
    {ψ : StateSpace N ℤ (E'.resolution (splitState hu' e (o, fun _ => 0))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (E.resolution (splitState hu eD (o, Fin.elim0)))}
    (unstraight : IsPieceSum disc (unstraightTerms N pos) ψ) :
    IsPieceSum disc (fromThick N pos)
      (((-(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
          outerSign (posIndex pos) (oneSmooth (negIndex pos))) : ℤ) : SymPoly N ℤ) •
        (ψ.comp (fallMap N
            (splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
              (step_smooth (posIndex_ne pos).symm).2.1).1
            (splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
              (step_smooth (posIndex_ne pos).symm).2.1).2)).comp
          ((isParallelBigon' hs' hf').cornerDown N hu' e (hec 0) (hec 1) (negIndex pos) o)) := by
  refine IsPieceSum.smul ?_ _
  have hL : IsPieceSum disc [smoothFall N pos (posIndex_ne pos).symm] (fallMap N
      (splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
        (step_smooth (posIndex_ne pos).symm).2.1).1
      (splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
        (step_smooth (posIndex_ne pos).symm).2.1).2) :=
    isPieceSum_fallMap_at hs' hf' hu' (hec (posIndex pos))
      (val_splitState_crossingIndex hs' hu' e hec o _)
      (val_splitState_crossingIndex hs' hu' e hec o _) (step_smooth (posIndex_ne pos).symm).1
      (step_smooth (posIndex_ne pos).symm).2.2 _ _
  exact (((isPieceSum_thickPinch hs' hf' hu' e hec o).comp
      (isPieceSum_thickFall hs' hf' hu' e hec o (negIndex pos)) rfl).comp
    (isPieceSum_roundTerms hs' hf' hu' e hec heo o (negIndex pos))
      (webSupport_splitState hs' hf' hu' e heo o _ _)).comp
    (hL.comp unstraight (webSupport_splitState hs' hf' hu' e heo o _ _))
    (webSupport_splitState hs' hf' hu' e heo o _ _)

end StandardBigon

end FoamCat
