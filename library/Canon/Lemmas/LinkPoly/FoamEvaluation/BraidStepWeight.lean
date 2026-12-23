/-
The colour matrices of the unit and the counit between resolutions of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidColouringWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRational

/-!
# The unit and the counit

A membrane in which a thick edge appears at a letter is, against the gauges of the two coloured
resolutions, the unit of the word: for colours with the same levels it is the difference of the
variables at the left and at the right of the letter, otherwise zero.  One in which a thick edge
disappears is the counit: one for the same levels, otherwise zero.

* `GlFoam.BraidDrawing.transferWeight_unit`, `GlFoam.BraidDrawing.transferWeight_counit`.
* `GlFoam.BraidDrawing.colourMatrix_unit`, `GlFoam.BraidDrawing.colourMatrix_counit`.
-/

namespace GlFoam

open Triangulation MvPolynomial

set_option maxSynthPendingDepth 3

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {s t : (diagram w).State}
  {c : Fin w.length} {P : Fin 4 → ℝ × ℝ}
  {hs : IsSquareStep ((diagram w).resolution s) ((diagram w).resolution t) P}
  (hP : (diagram w).IsSquareOf c P) (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
  (hne : wide w t c ≠ wide w s c) {a : LevelColouring w N s} {b : LevelColouring w N t}
  (hsf : FoamBetween.IsFillable (levelColouringEquiv w N s a).1)
  (htf : FoamBetween.IsFillable (levelColouringEquiv w N t b).1)
  {y : Colouring N (FoamBetween.membrane hs).toSlab.toFoam}
  (hb : (FoamBetween.membrane hs).bottomPigments y = (levelColouringEquiv w N s a).1)
  (ht : (FoamBetween.membrane hs).topPigments y = (levelColouringEquiv w N t b).1)

include hP hoff hne hsf htf hb ht in
/-- **The unit of one coloured membrane.** -/
theorem transferWeight_unit (hu : wide w s c = false) :
    SlabFoam.transferWeight (FoamBetween.membrane hs).toSlab y * colouringGauge a =
      colouringGauge b * algebraMap (MvPolynomial (Fin N) ℤ) _
        (X (a.1 c.castSucc (lo w c)) - X (a.1 c.castSucc (hi w c))) := by
  classical
  have hab := levels_eq_of_membrane hoff hb ht
  have hv : wide w t c = true := by simpa [hu] using hne
  obtain ⟨-, hd⟩ := straight_of_levels_eq hne hab
  rw [transferWeight_mul_colouringGauge (W := (FoamBetween.membrane hs).toSlab) hb ht hsf htf
    (δ := fun i j => if IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) then 1 else 0)
    (d := fun i j => -if IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) ∨
      IsPositiveAt j i (w.get c).1.1 (a.1 c.castSucc) then 1 else 0) ?_ ?_ ?_]
  · exact congrArg _ (prod_pairFactor_sub (letter_lt w c) hd (fun _ _ _ => rfl) fun _ _ _ => rfl)
  · intro i
    simp only [levelData, strandCircles_step hoff hu hv hab.symm]
    erw [eulerChar_monochrome_step hP hoff hne hb ht i]
    simp
  · intro i j hij
    simp only [levelData, strandCircles_step hoff hu hv hab.symm,
      pairLetters_step hoff hu hv hab.symm]
    erw [eulerChar_bichrome_step hP hoff hne hb ht hij.ne]
    split_ifs <;> push_cast <;> omega
  · exact fun i j hij => even_circles_membrane_unit hP hoff hne hb ht hij.ne hsf htf hu

include hP hoff hne hsf htf hb ht in
/-- **The counit of one coloured membrane.** -/
theorem transferWeight_counit (hu : wide w t c = false) :
    SlabFoam.transferWeight (FoamBetween.membrane hs).toSlab y * colouringGauge a =
      colouringGauge b := by
  classical
  have hab := levels_eq_of_membrane hoff hb ht
  have hoff' : ∀ d, d ≠ c → wide w s d = wide w t d := fun d hd => (hoff d hd).symm
  have hv : wide w s c = true := by simpa [hu] using hne
  rw [transferWeight_mul_colouringGauge (W := (FoamBetween.membrane hs).toSlab) hb ht hsf htf
    (δ := fun _ _ => 0) (d := fun _ _ => 0) ?_ ?_ ?_]
  · rw [prod_pairFactor_eq_one (fun _ _ _ => Even.zero) fun _ _ _ => rfl, mul_one]
  · intro i
    simp only [levelData, strandCircles_step hoff' hu hv hab]
    erw [eulerChar_monochrome_step hP hoff hne hb ht i]
    simp
  · intro i j hij
    simp only [levelData, strandCircles_step hoff' hu hv hab,
      pairLetters_step hoff' hu hv hab]
    erw [eulerChar_bichrome_step hP hoff hne hb ht hij.ne, hab]
    split_ifs <;> push_cast <;> omega
  · intro i j hij
    rw [add_zero]
    exact even_circles_membrane_counit hP hoff hne hb ht hij.ne hsf htf hu

omit hb ht in
open Classical in
include hoff hne in
/-- The colourings of a membrane with given ends: one for equal levels, none otherwise. -/
theorem sum_membraneColouring (v : FractionRing (MvPolynomial (Fin N) ℤ)) :
    ∑ y ∈ Finset.univ.filter (fun y : Colouring N (FoamBetween.membrane hs).toSlab.toFoam =>
      (FoamBetween.membrane hs).toSlab.bottomPigments y = (levelColouringEquiv w N s a).1 ∧
        (FoamBetween.membrane hs).toSlab.topPigments y = (levelColouringEquiv w N t b).1),
      algebraMap (MvPolynomial (Fin N) ℤ) _ ((FoamBetween.membrane hs).toSlab.numerator y) * v =
      if b.1 = a.1 then v else 0 := by
  have hnum : ∀ y,
      (FoamBetween.membrane hs).toSlab.numerator y = (1 : MvPolynomial (Fin N) ℤ) :=
    fun y => numerator_membrane hs y
  simp only [hnum, map_one, one_mul, Finset.sum_filter]
  split_ifs with hab
  · obtain ⟨y, hy, huniq⟩ := existsUnique_membraneColouring (hs := hs) hoff hne a b hab
    refine (Finset.sum_eq_single y (fun z _ hzy => if_neg fun h => hzy (huniq z h))
      fun h => absurd (Finset.mem_univ y) h).trans (if_pos hy)
  · exact Finset.sum_eq_zero fun z _ => if_neg fun h => hab (levels_eq_of_membrane hoff h.1 h.2)

variable (a b)

omit hb ht in
include hP hoff hne hsf htf in
/-- **The matrix of the unit.** -/
theorem colourMatrix_unit (hu : wide w s c = false) :
    colouringGauge a * SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab
        (levelColouringEquiv w N s a).1 (levelColouringEquiv w N t b).1 =
      colouringGauge b * if b.1 = a.1 then algebraMap (MvPolynomial (Fin N) ℤ) _
        (X (a.1 c.castSucc (lo w c)) - X (a.1 c.castSucc (hi w c))) else 0 := by
  refine (SlabFoam.colourMatrix_mul_gauge (FoamBetween.membrane hs).toSlab
    (fun _ => colouringGauge a) (fun _ => colouringGauge b) (fun _ => algebraMap _ _
      (X (a.1 c.castSucc (lo w c)) - X (a.1 c.castSucc (hi w c))))
    fun y hy hy' => transferWeight_unit hP hoff hne hsf htf hy hy' hu).trans ?_
  rw [sum_membraneColouring hoff hne]

omit hb ht in
include hP hoff hne hsf htf in
/-- **The matrix of the counit.** -/
theorem colourMatrix_counit (hu : wide w t c = false) :
    colouringGauge a * SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab
        (levelColouringEquiv w N s a).1 (levelColouringEquiv w N t b).1 =
      colouringGauge b * if b.1 = a.1 then 1 else 0 := by
  refine (SlabFoam.colourMatrix_mul_gauge (FoamBetween.membrane hs).toSlab
    (fun _ => colouringGauge a) (fun _ => colouringGauge b) (fun _ => 1)
    fun y hy hy' => (transferWeight_counit hP hoff hne hsf htf hy hy' hu).trans
      (mul_one _).symm).trans ?_
  rw [sum_membraneColouring hoff hne]

end BraidDrawing

end GlFoam
