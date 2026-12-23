/-
The curl turning right with one pigment.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentCurl
import Canon.Lemmas.FloerLinks.Reidemeister.RightCurlMap

/-!
# A curl turning right with one pigment

With one pigment the pieces of the curl turning right are inverse equivalences wherever it
replaces a strand, as at the standard curl, so it has maps of first moves for any positive number
of pigments.

* `FloerLinks.RightCurl.exists_isHomotopyInverse_one`: the maps with one pigment.
* `FloerLinks.RightCurl.hasLocalMaps_of_pos`: the maps of first moves.
-/

open GlFoam GlFoam.DrawnDiagram LinkPoly.FoamEvaluation MvPolynomial FoamCat

namespace FloerLinks.RightCurl

open FoamCat.StandardCurl (disc curlDots exists_isHomotopyInverse_of_loop)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside strand E disc 0 m) (hs' : SameInside (curl pos) E' disc 0 m)
include hA hs hs'

open Classical in
/-- **The pieces of a curl turning right with one pigment**, wherever it replaces a strand. -/
theorem exists_isHomotopyInverse_one :
    ∃ (F : GradedChainMap 1 E E' 0) (G : GradedChainMap 1 E' E 0),
      IsLocalMapWith disc m (forth 1 pos) F ∧ IsLocalMapWith disc m (back 1 pos) G ∧
        F.IsHomotopyInverse G := by
  obtain ⟨S, hS⟩ := exists_curlStraightening hA hs hs'
  have hc := arcEnd_loop hA hs'
  refine exists_isHomotopyInverse_of_loop hA hA.2.2.2.2.1 S hS (numCrossings_eq hs)
    (numCrossings_succ hs') rfl hc (cupTerm pos) (capTerm pos)
    (fun a => ⟨rfl, by simp [cupTerm, curlDots, LocalTerm.dots]⟩)
    (fun a => ⟨rfl, by simp [capTerm, curlDots, LocalTerm.dots]⟩)
    (fun r R h => ?_) (fun r R h => ?_) _ _ (fun _ _ => rfl) fun _ _ => rfl
  · obtain ⟨W, hW, hblock⟩ := exists_cupFoam (N := 1) hA hs hs' S hS h hc 0 0
    refine ⟨W, hW, hblock.unique ?_⟩
    convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc false).slab
      (dotPower 0)) (E.isDualWeb_resolution 1 r) (E'.isDualWeb_resolution 1 R) using 1
    · rfl
    · funext g z
      simp
  · obtain ⟨W, hW, hblock⟩ := exists_capFoam (N := 1) hA hs hs' S hS h hc 0 0
    refine ⟨W, hW, hblock.unique ?_⟩
    convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc false).symm.slab
      (dotPower 0)) (E'.isDualWeb_resolution 1 R) (E.isDualWeb_resolution 1 r) using 1
    · rfl
    · funext g z
      simp

omit hA hs hs'

/-- **Maps of a first move at a curl turning right**, for any positive number of pigments. -/
theorem hasLocalMaps_of_pos {N : ℕ} (hN : 0 < N) (pos : Bool) :
    MovePlacement.HasLocalMaps N strand (curl pos) disc ∧
      MovePlacement.HasLocalMaps N (curl pos) strand disc :=
  MovePlacement.hasLocalMaps_of_isMoveMatrix (tf := forth N pos) (tg := back N pos)
    (agreeOutside pos) (fun _ _ _ hA hs hs' => by
      rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | h
      exacts [exists_isHomotopyInverse_one hA hs hs', exists_isHomotopyInverse hA hs hs' h])
    (.inl ⟨⟨isMoveShape_strand, isMoveShape_curl pos⟩,
      StandardCurl.hasFirstEntries_of_loopPieces pos (isPositive_curl pos) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (support_cupTerm pos) (support_capTerm pos) rfl rfl
        fun _ h => ⟨if_neg h, if_neg h⟩⟩)

end FloerLinks.RightCurl
