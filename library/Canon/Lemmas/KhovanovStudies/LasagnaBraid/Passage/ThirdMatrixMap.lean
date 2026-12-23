/-
The chain maps with the matrices of the third moves are Reidemeister maps.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedMove
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdMatrix
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdPieces

/-!
# The source's matrices of the third moves

Morrison, Walker and Wedrich draw the chain maps of the four third moves as matrices of foams.  The
chain maps with these matrices, at their parameter `y = 0`, are maps of the move, whatever lies
outside the disc.  The same holds for the moves undone.

* `KhovanovStudies.LasagnaBraid.HasThirdMatrix`: the matrices.
* `KhovanovStudies.LasagnaBraid.HasThirdMatrix.isReidemeisterMap`: **a chain map with such a matrix is
  a map of the move.**
* `KhovanovStudies.LasagnaBraid.exists_hasThirdMatrix`, `exists_hasThirdMatrix_back`: there is one in
  each direction, whatever lies outside.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat
open FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

section

variable {P : Placed} {l l' : Bool} {E E' : DrawnDiagram} (hs : SameInside (side l) E disc 0 P.m)
  (hA : AgreeOutside E P.E disc P.m) (w : Fin 3 → Bool) (hs' : SameInside (side l') E' disc 0 P.m)
  (hA' : AgreeOutside E' P.E disc P.m) (w' : Fin 3 → Bool)
  (e : ∀ o x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y)

/-- The chain map between switched sides joins only resolutions that agree outside the disc, and
there it has the entries `e`, read through identity foams. -/
def HasSwitchedEntries (F : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0) :
    Prop :=
  (∀ r r', ¬SameOuter _ _ P.m r r' → F.component r r' = 0) ∧
    ∀ o v v', F.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') =
      (switchedRead hs' hA' w' N o v').symm.toLinearMap ∘ₗ e o (maskCorner v) (maskCorner v') ∘ₗ
        (switchedRead hs hA w N o v).toLinearMap

variable {hs hA w hs' hA' w' e}

/-- The entries determine the chain map. -/
theorem HasSwitchedEntries.eq
    {F F' : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0}
    (h : HasSwitchedEntries hs hA w hs' hA' w' e F)
    (h' : HasSwitchedEntries hs hA w hs' hA' w' e F') : F = F' := by
  suffices key : F.toFun = F'.toFun by
    cases F
    cases F'
    cases key
    rfl
  refine funext (Sweep.component_ext fun r r' => ?_)
  obtain ⟨⟨o, v⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w)).surjective r
  obtain ⟨⟨o', v'⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')).surjective r'
  by_cases ho : SameOuter (switchedSide E P.m w) (switchedSide E' P.m w') P.m
      (switchedState hs hA w o v) (switchedState hs' hA' w' o' v')
  · obtain rfl : o = o' := by
      rw [switchedState_eq hs hA w o v, switchedState_eq hs' hA' w' o' v'] at ho
      exact (sameOuter_side_iff hs hA hs' hA' o o' v v').1 ((sameOuter_switchAt _ _ _ _ _).1 ho)
    exact (h.2 o v v').trans (h'.2 o v v').symm
  · exact (h.1 _ _ ho).trans (h'.1 _ _ ho).symm

end

/-- **The chain map has the matrix drawn for a third move**, at `y = 0`.  In the disc `E` and `E'`
are the two sides of the standard third move, three strands that run upwards.  The strand from the
lower left to the upper right passes the crossing of the two others, the highest one in `E` and the
lowest one in `E'`.  The map goes between these diagrams with crossings switched: the strand is
behind the two others if `u`, and the crossing it passes is negative if `s`.  It has the entries of
the source.  The source draws the moves from `E'` to `E`; those from `E` to `E'` are its pictures
after half a turn, with all strands reversed. -/
inductive HasThirdMatrix : ∀ {D D' : DrawnDiagram}, GradedChainMap N D D' 0 → Prop
  | intro {P : Placed} {E E' : DrawnDiagram} (u s : Bool) (hs : SameInside (side true) E disc 0 P.m)
    (hA : AgreeOutside E P.E disc P.m) (hs' : SameInside (side false) E' disc 0 P.m)
    (hA' : AgreeOutside E' P.E disc P.m)
    (F : GradedChainMap N (switchedSide E P.m ![u, u, s]) (switchedSide E' P.m ![s, u, u]) 0)
    (h : HasSwitchedEntries hs hA ![u, u, s] hs' hA' ![s, u, u]
      (fun o => (placedMatch P N o).thirdEntry u s) F) : HasThirdMatrix F
  | back {P : Placed} {E E' : DrawnDiagram} (u s : Bool) (hs : SameInside (side true) E disc 0 P.m)
    (hA : AgreeOutside E P.E disc P.m) (hs' : SameInside (side false) E' disc 0 P.m)
    (hA' : AgreeOutside E' P.E disc P.m)
    (F : GradedChainMap N (switchedSide E' P.m ![s, u, u]) (switchedSide E P.m ![u, u, s]) 0)
    (h : HasSwitchedEntries hs' hA' ![s, u, u] hs hA ![u, u, s]
      (fun o => (placedMatch P N o).symm.thirdEntryBack u s) F) : HasThirdMatrix F

/-- There are such chain maps, and they are maps of the move. -/
theorem exists_hasSwitchedEntries (N : ℕ) (u s : Bool) {P : Placed} {E E' : DrawnDiagram}
    (hs : SameInside (side true) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
    (hs' : SameInside (side false) E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m) :
    (∃ F : GradedChainMap N (switchedSide E P.m ![u, u, s]) (switchedSide E' P.m ![s, u, u]) 0,
      HasSwitchedEntries hs hA ![u, u, s] hs' hA' ![s, u, u]
        (fun o => (placedMatch P N o).thirdEntry u s) F ∧ IsReidemeisterMap disc F) ∧
    ∃ G : GradedChainMap N (switchedSide E' P.m ![s, u, u]) (switchedSide E P.m ![u, u, s]) 0,
      HasSwitchedEntries hs' hA' ![s, u, u] hs hA ![u, u, s]
        (fun o => (placedMatch P N o).symm.thirdEntryBack u s) G ∧ IsReidemeisterMap disc G := by
  obtain ⟨F, G, -, hF, hG, h₀, k₀, h₁, k₁⟩ := exists_isReidemeisterMap_of_isThirdMove N
    (isThirdMove_switched u s (c := ⟨2, show 2 < (places true).length by decide⟩)
      (c' := ⟨0, show 0 < (places false).length by decide⟩) rfl rfl) rfl rfl _ hs hA hs' hA'
        (hA.trans hA'.symm)
  refine ⟨⟨F, ⟨h₀, fun o v v' => (h₁ o v v').trans ?_⟩, hF⟩,
    G, ⟨k₀, fun o v v' => (k₁ o v v').trans ?_⟩, hG⟩
  · rw [(placedMatch P N o).lastToFirstMap_eq, cornerComponent_crossMap]
  · rw [(placedMatch P N o).symm.firstToLastMap_eq, cornerComponent_crossMap]

variable {D D' : DrawnDiagram} {f : GradedChainMap N D D' 0}

/-- **A chain map with the source's matrix of a third move is a map of the move**, whatever lies
outside the disc, for each of the four choices of signs. -/
theorem HasThirdMatrix.isReidemeisterMap (h : HasThirdMatrix f) : IsReidemeisterMap disc f := by
  obtain ⟨u, s, hs, hA, hs', hA', F, h⟩ | ⟨u, s, hs, hA, hs', hA', F, h⟩ := h
  · obtain ⟨⟨F', h', hF'⟩, -⟩ := exists_hasSwitchedEntries N u s hs hA hs' hA'
    rwa [h.eq h']
  · obtain ⟨-, F', h', hF'⟩ := exists_hasSwitchedEntries N u s hs hA hs' hA'
    rwa [h.eq h']

variable (N : ℕ) (u s : Bool) {E E' : DrawnDiagram} {m : ℕ} (hs : SameInside (side true) E disc 0 m)
  (hs' : SameInside (side false) E' disc 0 m) (hA : AgreeOutside E E' disc m)

include hs hs' hA

/-- **There is such a chain map** between any diagrams that are the two sides of the standard third
move in the disc, switched, and agree outside. -/
theorem exists_hasThirdMatrix :
    ∃ F : GradedChainMap N (switchedSide E m ![u, u, s]) (switchedSide E' m ![s, u, u]) 0,
      HasThirdMatrix F := by
  obtain ⟨P, rfl, hP⟩ := exists_placed hs hA.2.2.2.2.2.1 hA.2.2.2.1
  obtain ⟨⟨F, h, -⟩, -⟩ := exists_hasSwitchedEntries N u s hs hP hs' (hA.symm.trans hP)
  exact ⟨F, .intro u s hs hP hs' (hA.symm.trans hP) F h⟩

/-- **There is one back.** -/
theorem exists_hasThirdMatrix_back :
    ∃ F : GradedChainMap N (switchedSide E' m ![s, u, u]) (switchedSide E m ![u, u, s]) 0,
      HasThirdMatrix F := by
  obtain ⟨P, rfl, hP⟩ := exists_placed hs hA.2.2.2.2.2.1 hA.2.2.2.1
  obtain ⟨-, F, h, -⟩ := exists_hasSwitchedEntries N u s hs hP hs' (hA.symm.trans hP)
  exact ⟨F, .back u s hs hP hs' (hA.symm.trans hP) F h⟩

end KhovanovStudies.LasagnaBraid

end
