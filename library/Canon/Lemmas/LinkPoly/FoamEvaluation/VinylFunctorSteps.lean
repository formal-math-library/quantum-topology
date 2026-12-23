/-
The steps of a drawn braid closure realise the maps of the changed letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonClosure
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFlipPlaced
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorResolutions

/-!
# Steps on the frames of resolutions

On the frames of the resolutions the membrane of every step acts on the rows exactly as the map of
the changed letter.

* `GlFoam.BraidDrawing.row_invariantsMap_step`: a step.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

attribute [local instance 2000] OreLocalization.instAlgebra

namespace BraidDrawing

open Vinyl

variable {m N : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The colourings of a resolution can be filled. -/
theorem isFillable_levelColouringEquiv (r : (diagram w).State) (a : LevelColouring w N r) :
    FoamBetween.IsFillable (levelColouringEquiv w N r a).1 := by
  classical
  exact (resolutionFrame w N r rfl).hasDualFamilies.isFillable
    (Finset.mem_filter.1 (levelColouringEquiv w N r a).2).2

/-- The matrix of a membrane between two resolutions as a foam and as a slab foam. -/
theorem combinationMatrix_membrane {r r' : (diagram w).State} {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((diagram w).resolution r) ((diagram w).resolution r') P) :
    combinationMatrix N (Finsupp.single (FoamBetween.membrane hs) (1 : SymPoly N ℚ)) =
      rationalMatrix (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) := by
  rw [combinationMatrix_single]
  refine funext fun γ => funext fun γ' => ?_
  show _ = ratFunMap N ℚ (SlabFoam.colourMatrix N _ γ.1 γ'.1)
  refine Eq.trans ?_ (congrArg (ratFunMap N ℚ) (congrFun (congrFun
    (SlabFoam.colourMatrix_toSlab (FoamBetween.membrane hs)
      (fun γ hγ => (resolutionFrame w N r rfl).hasDualFamilies.isFillable hγ)
      (fun γ hγ => (resolutionFrame w N r' rfl).hasDualFamilies.isFillable hγ)) γ.1) γ'.1)).symm
  simp only [map_one, one_mul]

/-- **A step.**  Its colour matrix acts on the rows as the map of the changed letter. -/
theorem row_invariantsMap_step {c : Fin w.length} {r r' : (diagram w).State}
    (h : (diagram w).IsStepAt c r r')
    (x : invariants (bottSamelson m (vertexWord w (wide w r)))) :
    (resolutionFrame w N r' (wideWord_eq_wideLetters w r')).rows.row
        (invariantsMap ((wordCast (congrArg (vertexWord w)
          (update_wide_eq w h))).toLinearMap.comp (vertexFlip w (wide w r) c)) x) =
      Matrix.vecMul ((resolutionFrame w N r (wideWord_eq_wideLetters w r)).rows.row x)
        (combinationMatrix N (Finsupp.single ((diagram w).stepFoam h) (1 : SymPoly N ℚ))) := by
  obtain ⟨P, hs, he, hP⟩ := DrawnDiagram.exists_stepFoam_eq _ h
  have hM : combinationMatrix N (Finsupp.single ((diagram w).stepFoam h) (1 : SymPoly N ℚ)) =
      rationalMatrix (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab) := by
    rw [he, combinationMatrix_membrane w hs]
  obtain ⟨hrc, hr'⟩ := (isStepAt_iff w r r' c).1 h
  have hoff : ∀ d, d ≠ c → wide w r' d = wide w r d := fun d hd => by
    rw [hr', Function.update_of_ne hd]
  have hrc' : wide w r' c = !(w.get c).2 := by rw [hr', Function.update_self]
  obtain ⟨t, v, hlen, hplaced⟩ := placed_vertexFlip w (wide w r) c
    (congrArg (vertexWord w) (update_wide_eq w h))
  have hΓ := isFillable_levelColouringEquiv (N := N) w r
  have hΓ' := isFillable_levelColouringEquiv (N := N) w r'
  refine Eq.trans ?_ (congrArg (Matrix.vecMul
    ((resolutionFrame w N r (wideWord_eq_wideLetters w r)).rows.row x)) hM).symm
  by_cases hb : wide w r c = true
  · obtain ⟨hword, hg⟩ := (if_pos hb).mp hplaced
    obtain ⟨u, hu, -, hL, -⟩ := hg.exists_prefix (N := N)
    obtain rfl : u = t := List.append_cancel_right (hu.symm.trans hword)
    refine row_invariantsMap_of_colourMatrix (wideWord_eq_wideLetters w r)
      (wideWord_eq_wideLetters w r') (hL _ (hasLocalMatrix_counit _ v)).hasValueMatrix
      (fun a b => ?_) x
    refine entries_counit hP hoff hΓ hΓ' a b (by rw [hrc', ← hrc, hb]; rfl) hb ?_
      ((wideWord_eq_wideLetters w r).trans hword)
    rw [hlen]
    exact congrArg Finset.card (Finset.filter_congr fun d _ =>
      and_congr_right fun hd => by rw [hoff d hd.ne])
  · obtain ⟨hword, hg⟩ := (if_neg hb).mp hplaced
    obtain ⟨u, hu, hu', hL, -⟩ := hg.exists_prefix (N := N)
    obtain rfl : u = t := List.append_cancel_right (hu.symm.trans hword)
    refine row_invariantsMap_of_colourMatrix (wideWord_eq_wideLetters w r)
      (wideWord_eq_wideLetters w r') (hL _ (hasLocalMatrix_unit _ v)).hasValueMatrix
      (fun a b => ?_) x
    exact entries_unit hP hoff hΓ hΓ' a b (Bool.eq_false_iff.2 hb)
      (by rw [hrc', ← hrc, Bool.eq_false_iff.2 hb]; rfl) hlen
      ((wideWord_eq_wideLetters w r').trans hu')

end BraidDrawing

end GlFoam
