/-
The elementary maps at a standard antiparallel bigon as pieces of foam.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiStar
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces

/-!
# The surroundings of an antiparallel second move

All diagrams with a standard antiparallel bigon in the disc and all choices outside have the same
segments there, and the two cycles of the bigon are polygons about the middle.  So putting the
circle in with dots is one piece.

* `FloerLinks.StandardAntiBigon.Surrounding`: a pair of diagrams and a choice outside.
* `FloerLinks.StandardAntiBigon.innerSegments_congr`: the segments inside.
* `FloerLinks.StandardAntiBigon.isPieceSum_circleCup`: the circle put in.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FloerLinks

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc convex_disc strandNext InRound intPoint_mem_disc
  intPoint_mem_interior)

/-- A pair of diagrams that are the straight strands and the bigon in the disc and agree outside,
with a choice at the crossings outside. -/
structure Surrounding (l : Bool) where
  /-- The diagram with the strands. -/
  bottom : DrawnDiagram
  /-- The diagram with the bigon. -/
  top : DrawnDiagram
  /-- The crossings outside. -/
  outside : ℕ
  /-- The two agree outside. -/
  agree : AgreeOutside bottom top disc outside
  /-- The strands are inside the first. -/
  inside : SameInside (strands l) bottom disc 0 outside
  /-- The bigon is inside the second. -/
  inside' : SameInside (bigon l false) top disc 0 outside
  /-- The choice outside. -/
  choices : Fin bottom.numCrossings → Fin 2

namespace Surrounding

variable {l : Bool} (i : Surrounding l)

/-- The second diagram is uncoloured. -/
theorem uncoloured : i.top.IsUncoloured := i.agree.2.2.2.2.1

/-- The second diagram fits the disc. -/
theorem fits : FitsDisc i.top disc i.outside := i.agree.2.2.2.2.2.2.1

/-- The bigon pulled straight to the first diagram. -/
noncomputable abbrev straightened :
    BigonStraightening i.bottom i.top (crossingAt i.inside' 0) (crossingAt i.inside' 1) l :=
  straightening i.agree i.inside i.inside'

/-- The resolution of the second diagram with the choices `a` at the bigon. -/
noncomputable abbrev web (a : Fin 2 → Fin 2) : PlaneWeb :=
  i.top.resolution (AntiSquare.choice i.straightened i.uncoloured i.choices a)

/-- The web without the circle. -/
noncomputable abbrev circle : PlaneWeb :=
  AntiSquare.circleWeb i.straightened i.uncoloured i.choices

/-- The resolution of the first diagram. -/
noncomputable abbrev straight : PlaneWeb :=
  i.bottom.resolution (AntiSquare.straightChoice i.straightened i.uncoloured i.choices)

/-- The resolutions are clear outside. -/
theorem clear_web (a : Fin 2 → Fin 2) : IsClearOutside disc (i.web a) :=
  isClearOutside_fits i.fits _

/-- So is the web without the circle. -/
theorem clear_circle : IsClearOutside disc i.circle :=
  isClearOutside_fits_pieceWeb i.fits _

/-- So is the resolution of the first diagram. -/
theorem clear_straight : IsClearOutside disc i.straight :=
  isClearOutside_fits i.agree.2.2.2.2.2.1 _

end Surrounding

variable {l : Bool}

/-- The standard pair with nothing outside. -/
noncomputable abbrev standard (l : Bool) : Surrounding l :=
  ⟨strands l, bigon l false, 0, agreeOutside l false, sameInside_refl _ _ _, sameInside_refl _ _ _,
    Fin.elim0⟩

/-- The segments inside do not depend on the surrounding. -/
theorem innerSegments_congr (i j : Surrounding l) :
    (∀ a, innerSegments disc (i.web a) = innerSegments disc (j.web a)) ∧
      innerSegments disc i.circle = innerSegments disc j.circle ∧
      innerSegments disc i.straight = innerSegments disc j.straight := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · exact (innerSegments_bigon i.inside' i.fits i.uncoloured _ a
      (val_choice_crossingAt i.agree i.inside i.inside' _ a)).trans
        (innerSegments_bigon j.inside' j.fits j.uncoloured _ a
          (val_choice_crossingAt j.agree j.inside j.inside' _ a)).symm
  · exact (innerSegments_circleWeb i.agree i.inside i.inside' _).trans
      (innerSegments_circleWeb j.agree j.inside j.inside' _).symm
  · exact (innerSegments_strands i.inside i.agree.2.2.2.2.2.1 i.agree.2.2.2.1 _
        fun c => c.elim0).trans
      (innerSegments_strands j.inside j.agree.2.2.2.2.2.1 j.agree.2.2.2.1 _
        fun c => c.elim0).symm

/-- The ends of the segments in the disc for given choices and of the straight strands. -/
def webEnds (l : Bool) (a : Fin 2 → Fin 2) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (insidePieces l a).image (pieceEnds l false) ∪
    (Finset.univ.filter fun e : Fin 18 =>
      InRound (strandPoints l e) ∧ InRound (strandPoints l (strandNext e))).image fun e =>
        (strandPoints l e, strandPoints l (strandNext e))

/-- The segments inside have these ends. -/
theorem hasEnds (i : Surrounding l) (a : Fin 2 → Fin 2) :
    HasEnds (i.web a) (webEnds l a) ∧ HasEnds i.straight (webEnds l a) ∧
      HasEnds i.circle (webEnds l ![0, 0]) := by
  have hweb : ∀ (i : Surrounding l) a, HasEnds (i.web a) (webEnds l a) := by
    intro i a s hs
    rw [innerSegments_bigon i.inside' i.fits i.uncoloured _ a
      (val_choice_crossingAt i.agree i.inside i.inside' _ a)] at hs
    obtain ⟨x, hx, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    rw [piece_weight] at hx
    rw [(piece_ends l false x).1, intPoint_mem_disc] at ht
    rw [(piece_ends l false x).2, intPoint_mem_disc] at hh
    exact ⟨pieceEnds l false x, Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, ht, hh⟩)),
      (piece_ends l false x).1, (piece_ends l false x).2⟩
  refine ⟨hweb i a, fun s hs => ?_, fun s hs => ?_⟩
  · rw [innerSegments_strands i.inside i.agree.2.2.2.2.2.1 i.agree.2.2.2.1 _
      fun c => c.elim0] at hs
    obtain ⟨x, -, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    rcases x with e | ⟨c, -⟩
    · exact ⟨(strandPoints l e, strandPoints l (strandNext e)),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_filter.2
          ⟨Finset.mem_univ _, (intPoint_mem_disc _).1 ht, (intPoint_mem_disc _).1 hh⟩, rfl⟩),
        rfl, rfl⟩
    · exact c.elim0
  · obtain ⟨-, w, hw, -⟩ := (mem_innerSegments_circle i.straightened.bigon i.uncoloured
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 0)
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 1)).1 hs
    obtain ⟨z, hz, ht, hh⟩ := hweb i ![0, 0] _ hw
    exact ⟨z, hz, ht, hh⟩

variable {N : ℕ}

/-- The cycles are seen whole from the middle. -/
theorem isStarred_loops : ∀ l : Bool,
    IsStarred l (loopPoints l false).get (webEnds l ![0, 0]) ∧
      IsStarred (!l) ((loopPoints l false).get ∘ Fin.rev) (webEnds l ![0, 0]) ∧
      IsStarred l (loopPoints l true).get (webEnds l ![1, 1]) ∧
      IsStarred (!l) ((loopPoints l true).get ∘ Fin.rev) (webEnds l ![1, 1]) := by
  decide +kernel

/-- The cycles of the bigon are the polygons, run either way. -/
theorem exists_loop_eq (i : Surrounding l) (thick : Bool) :
    ∃ e : (i.top.bigonPieces l thick (crossingAt i.inside' 0) (crossingAt i.inside' 1)).length =
        (loopPoints l thick).length,
      (∀ j, i.top.bigonLoop l thick (crossingAt i.inside' 0) (crossingAt i.inside' 1) j =
        intPoint ((loopPoints l thick).get (Fin.cast e j))) ∧
      ∀ j, (i.top.bigonLoop l thick (crossingAt i.inside' 0) (crossingAt i.inside' 1) ∘ Fin.rev) j =
        intPoint (((loopPoints l thick).get ∘ Fin.rev) (Fin.cast e j)) := by
  have hint := i.agree.2.2.1
  refine ⟨length_bigonPieces i.inside' convex_disc hint i.fits thick,
    bigonLoop_eq i.inside' convex_disc hint i.fits thick, fun j => ?_⟩
  rw [Function.comp_apply, bigonLoop_eq i.inside' convex_disc hint i.fits thick]
  congr 2
  ext
  simp [Fin.val_rev, length_bigonPieces i.inside' convex_disc hint i.fits thick]

/-- A number of dots at the middle. -/
noncomputable def centreDots (j : ℕ) : List (((ℝ × ℝ) × ℝ) × ℕ) :=
  List.replicate j ((intPoint centre, 1 / 2), 1)

/-- They are at the middle and give the power of the variable. -/
theorem centreDots_spec (j : ℕ) :
    (∀ k : Fin (centreDots j).length, (centreDots j)[k].1 = (intPoint centre, 1 / 2)) ∧
      (dotPower j).1 = ∏ k : Fin (centreDots j).length,
        MvPolynomial.esymm (Fin 1) ℤ (centreDots j)[k].2 := by
  have hget : ∀ k : Fin (centreDots j).length,
      (centreDots j)[k] = ((intPoint centre, 1 / 2), 1) := fun k => List.getElem_replicate _
  refine ⟨fun k => congrArg Prod.fst (hget k), ?_⟩
  have hlen : (centreDots j).length = j := List.length_replicate
  simp [hget, hlen, dotPower, MvPolynomial.esymm_one]

/-- **Putting the circle in with dots**: one piece, that of any foam shaped like it between webs
with the standard segments inside. -/
theorem isPieceSum_circleCup (i : Surrounding l) (j : ℕ)
    {W₀ : FoamBetween (standard l).circle ((standard l).web ![0, 0])}
    (hW₀ : IsPolygonShaped W₀ (fun k => intPoint ((loopPoints l false).get k))
      (intPoint centre) 1) :
    IsPieceSum disc [starTerm N W₀ (centreDots j)]
      (AntiSquare.circleCup N i.straightened i.uncoloured j i.choices) := by
  obtain ⟨e, he, -⟩ := exists_loop_eq i false
  exact isPieceSum_starTerm (isStarred_loops l).1 e he
    (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices)
    (i.straightened.bigon.hasExits_circle i.uncoloured
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 0)
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 1)
      (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices)).1
    i.clear_circle (i.clear_web _) (hasEnds i ![0, 0]).2.2 (hasEnds i ![0, 0]).1 (dotPower j) _
    (centreDots_spec j).1 (centreDots_spec j).2 hW₀ (standard l).clear_circle
    ((standard l).clear_web _) (innerSegments_congr _ i).2.1 ((innerSegments_congr _ i).1 _)
    ((outerSegments_circleWeb i.agree i.inside i.inside' i.choices).trans
      (outerSegments_choice i.agree i.inside i.inside' i.choices _).symm) _ _

/-- Such a foam exists. -/
theorem exists_circleCupFoam (i : Surrounding l) (j : ℕ) :
    ∃ W₀ : FoamBetween i.circle (i.web ![0, 0]),
      IsPolygonShaped W₀ (fun k => intPoint ((loopPoints l false).get k)) (intPoint centre) 1 ∧
        HasDots W₀ (centreDots j) := by
  obtain ⟨e, he, -⟩ := exists_loop_eq i false
  obtain ⟨W, hW, hd, -⟩ := exists_starredFoam (isStarred_loops l).1 e he
    (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices)
    (i.straightened.bigon.hasExits_circle i.uncoloured
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 0)
      (AntiSquare.val_choice i.straightened i.uncoloured i.choices ![0, 0] 1)
      (AntiSquare.isCycleStep_circleWeb i.straightened i.uncoloured i.choices)).1
    i.clear_circle (i.clear_web _) (hasEnds i ![0, 0]).2.2 (hasEnds i ![0, 0]).1 (dotPower j) _
    (centreDots_spec j).1 (centreDots_spec j).2
  exact ⟨W, hW, hd⟩

/-- The step to both crossings thick, wherever the bigon is. -/
theorem stepThick (i : Surrounding l) : ∀ (r : i.bottom.State) (R : i.top.State),
    (∀ d, (R (i.straightened.crossing d).1 : ℕ) = r d) → (R (crossingAt i.inside' 0) : ℕ) = 1 →
      (R (crossingAt i.inside' 1) : ℕ) = 1 →
        IsCycleStep (i.bottom.resolution r) (i.top.resolution R) 2
          (i.top.bigonLoop l true (crossingAt i.inside' 0) (crossingAt i.inside' 1)) l :=
  fun r R => isCycleStep_thick i.agree i.inside i.inside' r R

end StandardAntiBigon

end FloerLinks
