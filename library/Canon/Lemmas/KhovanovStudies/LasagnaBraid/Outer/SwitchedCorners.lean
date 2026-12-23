/-
The corner maps of a standard parallel bigon and of the bigon switched at both crossings.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveCorners
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.TwinPart

/-!
# The corners of a switched bigon

A diagram switched at crossings has the nodes, the resolutions and the arcs of the diagram, so
at a standard parallel bigon its membranes, its pinch and its corner maps are those of the
diagram, read through the equality of the resolutions.

* `KhovanovStudies.LasagnaBraid.riseMap_spaceCast`, `KhovanovStudies.LasagnaBraid.fallMap_spaceCast`: the
  membranes.
* `KhovanovStudies.LasagnaBraid.collapsedWeb_switchAt`: the web in which the switched bigon
  collapses.
* `KhovanovStudies.LasagnaBraid.bigonPinchMap_spaceCast`: the pinch.
* `KhovanovStudies.LasagnaBraid.cornerUp_spaceCast`,
  `KhovanovStudies.LasagnaBraid.cornerDown_spaceCast`: the corner maps.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FoamCat.StandardBigon
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
-- the state spaces at the resolutions are slow to unify

variable {N : ℕ} {D : DrawnDiagram} (P : Finset (Fin D.numCrossings))

/-- Membranes up at crossings with one ladder between equal webs are one map. -/
theorem riseMap_spaceCast {E : DrawnDiagram} {c : Fin D.numCrossings} {d : Fin E.numCrossings}
    (hn : E.node d = D.node c) {r r' : D.State} {s s' : E.State}
    (e : E.resolution s = D.resolution r) (e' : E.resolution s' = D.resolution r')
    (hne : ∀ a, a ≠ c → r' a = r a) (hc : (r' c : ℕ) = r c + 1)
    (hne' : ∀ a, a ≠ d → s' a = s a) (hc' : (s' d : ℕ) = s d + 1)
    (x : StateSpace N ℤ (D.resolution r)) :
    riseMap N hne' hc' (spaceCast e x) = spaceCast e' (riseMap N hne hc x) := by
  rw [riseMap, riseMap]
  exact spaceCast_membrane e e' (by rw [hn]) _ _ x

/-- Membranes down at crossings with one ladder between equal webs are one map. -/
theorem fallMap_spaceCast {E : DrawnDiagram} {c : Fin D.numCrossings} {d : Fin E.numCrossings}
    (hn : E.node d = D.node c) {r r' : D.State} {s s' : E.State}
    (e : E.resolution s = D.resolution r) (e' : E.resolution s' = D.resolution r')
    (hne : ∀ a, a ≠ c → r' a = r a) (hc : (r' c : ℕ) = r c + 1)
    (hne' : ∀ a, a ≠ d → s' a = s a) (hc' : (s' d : ℕ) = s d + 1)
    (x : StateSpace N ℤ (D.resolution r')) :
    fallMap N hne' hc' (spaceCast e' x) = spaceCast e (fallMap N hne hc x) := by
  rw [fallMap, fallMap]
  exact spaceCast_membrane e' e (by rw [hn]) _ _ x

/-- A switched diagram has the strands of the diagram. -/
theorem strand_switchAt (z : Fin D.numCrossings × Bool) :
    (switchAt D P).strand z = D.strand z := by
  obtain ⟨c, l⟩ := z
  cases l
  exacts [(strands_switchAt P c).2, (strands_switchAt P c).1]

/-- A switched diagram has the arcs of the diagram. -/
theorem arcLength_switchAt (z : Fin D.numCrossings × Bool) :
    (switchAt D P).arcLength z = D.arcLength z := by
  classical
  exact Nat.find_congr' fun {n} =>
    not_congr ((isPlain_switchAt P _).trans (Iff.of_eq (congrArg D.IsPlain
      (congrArg (fun e => D.succEdge^[n + 1] e) (strand_switchAt P z)))))

/-- A switched diagram has the sides of the bigon of the diagram. -/
theorem bigonPiece_switchAt (A B : Fin D.numCrossings) (j : ℕ) :
    (switchAt D P).bigonPiece A B j = D.bigonPiece A B j := by
  have a : ∀ b, (switchAt D P).arcLength (A, b) = D.arcLength (A, b) := fun b =>
    arcLength_switchAt P (A, b)
  have t : ∀ b, (switchAt D P).strand (A, b) = D.strand (A, b) := fun b =>
    strand_switchAt P (A, b)
  unfold DrawnDiagram.bigonPiece
  simp only [a, t]
  rfl

/-- The flow round the bigon is that of the diagram. -/
theorem collapsedThickness_switchAt (A B : Fin D.numCrossings) (r : D.State) (x : D.Piece) :
    (switchAt D P).collapsedThickness A B (switchState D P r) x =
      D.collapsedThickness A B r x := by
  classical
  have a : ∀ b, (switchAt D P).arcLength (A, b) = D.arcLength (A, b) := fun b =>
    arcLength_switchAt P (A, b)
  have hsize : (switchAt D P).bigonSize A = D.bigonSize A := by
    simp only [DrawnDiagram.bigonSize, a]
  have hturn : (switchAt D P).bigonTurn A B x = D.bigonTurn A B x := by
    unfold DrawnDiagram.bigonTurn
    refine Fintype.sum_equiv (finCongr hsize) _ _ fun j => ?_
    simp only [DrawnDiagram.bigonTurnSign, a, bigonPiece_switchAt, finCongr_apply, Fin.val_cast]
    exact if_congr Iff.rfl rfl rfl
  unfold DrawnDiagram.collapsedThickness
  rw [pieceThickness_switchAt P r x, hturn]

/-- Webs of equal thicknesses on the pieces of a switched diagram and of the diagram are equal. -/
theorem pieceWeb_switchAt {r : D.State} {s : (switchAt D P).State} {g g' : D.Piece → ℕ}
    (h : D.IsThinning r g) (h' : (switchAt D P).IsThinning s g') (hg : ∀ x, g' x = g x) :
    (switchAt D P).pieceWeb h' = D.pieceWeb h := by
  obtain rfl : g' = g := funext hg
  refine planeWeb_ext rfl (fun i => ?_) (fun i => ?_) fun i => rfl
  · exact pieceTail_switchAt P _
  · exact pieceHead_switchAt P _

/-- The pinch round one cycle of equal webs is one map. -/
theorem foamMap_pinch_spaceCast {Γ Γ' T T' : PlaneWeb} {n : ℕ} [NeZero n] {Q : Fin n → ℝ × ℝ}
    {C : ℝ × ℝ} (e : Γ' = Γ) (eT : T' = T) (h : IsPolygonStep Γ T 1 Q C)
    (h' : IsPolygonStep Γ' T' 1 Q C) (x : StateSpace N ℤ Γ) :
    StateSpace.foamMap N ℤ ((FoamBetween.polygonStep h' 1).stack
        (FoamBetween.polygonStep h'.symm 1)) (spaceCast e x) =
      spaceCast e (StateSpace.foamMap N ℤ ((FoamBetween.polygonStep h 1).stack
        (FoamBetween.polygonStep h.symm 1)) x) := by
  subst e eT
  rfl

section Bigon

variable {m : ℕ} {pos pos' : Bool} (hs : SameInside (bigon pos) D disc 0 m) (hf : FitsDisc D disc m)
  (hu : D.IsUncoloured)

/-- The collapsed webs of a switched bigon and of the bigon are equal. -/
theorem collapsedWeb_switchAt (hs' : SameInside (bigon pos') (switchAt D P) disc 0 m)
    (hf' : FitsDisc (switchAt D P) disc m) (hu' : (switchAt D P).IsUncoloured) {r : D.State}
    {s : (switchAt D P).State} (hsr : s = switchState D P r)
    (hA : (r (crossingIndex hs 0) : ℕ) = 1) (hB : (r (crossingIndex hs 1) : ℕ) = 1)
    (hA' : (s (crossingIndex hs' 0) : ℕ) = 1) (hB' : (s (crossingIndex hs' 1) : ℕ) = 1) :
    collapsedWeb hs' hf' hu' hA' hB' = collapsedWeb hs hf hu hA hB := by
  subst hsr
  exact pieceWeb_switchAt P ((isParallelBigon' hs hf).isThinning_collapsed hu hA hB)
    ((isParallelBigon' hs' hf').isThinning_collapsed hu' hA' hB')
    fun z => collapsedThickness_switchAt P (crossingIndex hs 0) (crossingIndex hs 1) r z

variable {E : DrawnDiagram} (hs' : SameInside (bigon pos') E disc 0 m) (hf' : FitsDisc E disc m)
  (hu' : E.IsUncoloured)

/-- **Pinches** between equal webs are one map. -/
theorem bigonPinchMap_spaceCast {r : D.State} {s : E.State}
    (e : E.resolution s = D.resolution r)
    (hA : (r (crossingIndex hs 0) : ℕ) = 1) (hB : (r (crossingIndex hs 1) : ℕ) = 1)
    (hA' : (s (crossingIndex hs' 0) : ℕ) = 1) (hB' : (s (crossingIndex hs' 1) : ℕ) = 1)
    (eT : collapsedWeb hs' hf' hu' hA' hB' = collapsedWeb hs hf hu hA hB)
    (x : StateSpace N ℤ (D.resolution r)) :
    (isParallelBigon' hs' hf').bigonPinchMap N hu' hA' hB' (spaceCast e x) =
      spaceCast e ((isParallelBigon' hs hf).bigonPinchMap N hu hA hB x) := by
  rw [← foamMap_pinchFoam hs' hf' hu' hA' hB', ← foamMap_pinchFoam hs hf hu hA hB, pinchFoam,
    pinchFoam]
  exact foamMap_pinch_spaceCast e eT _ _ x

variable (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings)
  (hec : ∀ c, e (.inr c) = crossingIndex hs c)
  (e' : Fin m ⊕ Fin 2 ≃ Fin E.numCrossings)
  (hec' : ∀ c, e' (.inr c) = crossingIndex hs' c)
  (hn : ∀ c : Fin 2, E.node (e' (.inr c)) = D.node (e (.inr c)))
  (hres : ∀ o l, E.resolution (splitState hu' e' (o, l)) = D.resolution (splitState hu e (o, l)))
  (i : Fin 2) (o : Fin m → Fin 2)
  (eT : collapsedWeb hs' hf' hu' (IsParallelBigon.splitState_thick hu' e' (hec' 0) (hec' 1) o).1
      (IsParallelBigon.splitState_thick hu' e' (hec' 0) (hec' 1) o).2 =
    collapsedWeb hs hf hu (IsParallelBigon.splitState_thick hu e (hec 0) (hec 1) o).1
      (IsParallelBigon.splitState_thick hu e (hec 0) (hec 1) o).2)

include hn eT in
/-- The involution at a corner. -/
theorem cornerRound_spaceCast
    (x : StateSpace N ℤ (D.resolution (splitState hu e (o, Function.update (fun _ => 1) i 0)))) :
    (isParallelBigon' hs' hf').cornerRound N hu' e' (hec' 0) (hec' 1) i o
        (spaceCast (hres o _) x) =
      spaceCast (hres o _)
        ((isParallelBigon' hs hf).cornerRound N hu e (hec 0) (hec 1) i o x) := by
  simp only [IsParallelBigon.cornerRound, IsParallelBigon.roundMap, LinearMap.comp_apply]
  rw [riseMap_spaceCast (hn i) _ (hres o _) (splitState_update hu e i o).1
      (splitState_update hu e i o).2,
    bigonPinchMap_spaceCast hs hf hu hs' hf' hu' _ _ _ _ _ eT,
    fallMap_spaceCast (hn i) (hres o _) _ (splitState_update hu e i o).1
      (splitState_update hu e i o).2]

include hn eT in
/-- **The map up from a corner.** -/
theorem cornerUp_spaceCast
    (x : StateSpace N ℤ (D.resolution (splitState hu e (o, Function.update (fun _ => 1) i 0)))) :
    (isParallelBigon' hs' hf').cornerUp N hu' e' (hec' 0) (hec' 1) i o
        (spaceCast (hres o _) x) =
      spaceCast (hres o _) ((isParallelBigon' hs hf).cornerUp N hu e (hec 0) (hec 1) i o x) := by
  simp only [IsParallelBigon.cornerUp, LinearMap.comp_apply]
  rw [cornerRound_spaceCast hs hf hu hs' hf' hu' e hec e' hec' hn hres i o eT,
    riseMap_spaceCast (hn i) _ (hres o _) (splitState_update hu e i o).1
      (splitState_update hu e i o).2,
    bigonPinchMap_spaceCast hs hf hu hs' hf' hu' _ _ _ _ _ eT]

include hn eT in
/-- **The map down to a corner.** -/
theorem cornerDown_spaceCast
    (x : StateSpace N ℤ (D.resolution (splitState hu e (o, fun _ => 1)))) :
    (isParallelBigon' hs' hf').cornerDown N hu' e' (hec' 0) (hec' 1) i o
        (spaceCast (hres o _) x) =
      spaceCast (hres o _) ((isParallelBigon' hs hf).cornerDown N hu e (hec 0) (hec 1) i o x) := by
  simp only [IsParallelBigon.cornerDown, LinearMap.comp_apply]
  rw [bigonPinchMap_spaceCast hs hf hu hs' hf' hu' _ _ _ _ _ eT,
    fallMap_spaceCast (hn i) (hres o _) _ (splitState_update hu e i o).1
      (splitState_update hu e i o).2,
    cornerRound_spaceCast hs hf hu hs' hf' hu' e hec e' hec' hn hres i o eT]

end Bigon

/-- The states of a switched diagram by their choices. -/
theorem splitState_switchAt_of_val {p q : ℕ} (hu : ∀ z, D.colour z = 1)
    (hu' : ∀ z, (switchAt D P).colour z = 1) (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings)
    (e' : Fin p ⊕ Fin q ≃ Fin (switchAt D P).numCrossings) (hee : ∀ z, (e' z : ℕ) = e z)
    (o : Fin p → Fin 2) (l : Fin q → Fin 2) :
    splitState hu' e' (o, l) = switchState D P (splitState hu e (o, l)) := by
  funext d
  obtain ⟨a, rfl⟩ := e'.surjective d
  refine Fin.ext ?_
  refine (val_splitState _ e' (o, l) a).trans ((val_splitState hu e (o, l) a).symm.trans ?_)
  exact congrArg (fun d => (splitState hu e (o, l) d : ℕ))
    (Fin.ext (hee a).symm : e a = (e' a : Fin D.numCrossings))

end KhovanovStudies.LasagnaBraid

end
