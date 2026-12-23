/-
The cup and the cap of the drawn closure of the braid without letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidCircleSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidColouringWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylResidue

/-!
# Cup and cap

Births of all the rectangles take the empty foam to the row `G(a) ∏_p ∏_{j ≠ a p} (x_{a p} - x_j)⁻¹`
of the drawn closure of the braid without letters, `G` being the gauge of the colours `a`, and
deaths give the column `1 / G(a)`, both of degree `-(N - 1) m`.  Against the row times a
polynomial the column gives its residue, whose value at zero is the top coefficient.

* `GlFoam.BraidDrawing.cupRow_mem`, `GlFoam.BraidDrawing.capColumn_mem`: row and column.
* `GlFoam.BraidDrawing.exists_row_dotProduct_cap`: their pairing.
* `GlFoam.BraidDrawing.row_unitElement_mem`, `GlFoam.BraidDrawing.exists_capColumn`: the same in
  every frame of the word without letters connected to that one.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween Triangulation LinkPoly.FoamEvaluation

-- the rational structure of the rational functions with which rows are defined
attribute [local instance 2000] OreLocalization.instAlgebra

variable {N : ℕ}

/-- The gauge of the empty web is a row and its inverse a column, both of degree zero. -/
theorem levelGauge_empty_mem {Γ : PlaneWeb} (hΓ : Γ.numEdges = 0) :
    (fun γ : {γ // γ ∈ Γ.colourings N} =>
        ratFunMap N ℚ (SlabFoam.levelGauge (LevelData.empty N) γ.1)) ∈
      rowsOfDegree N Γ 0 ∧
    (fun γ : {γ // γ ∈ Γ.colourings N} =>
        ratFunMap N ℚ (SlabFoam.levelGauge (LevelData.empty N) γ.1)⁻¹) ∈
      columnsOfDegree N Γ 0 := by
  classical
  obtain rfl := PlaneWeb.eq_empty hΓ
  set F := Witness.emptyBetween
  have hh : F.toDecoratedFoam.IsHomogeneous := by rintro ⟨t⟩; exact t.elim0
  have hF : F.toFoam.IsClosed := isClosed_of_empty F
  have hsub : Subsingleton (Fin PlaneWeb.empty.numEdges → Finset (Fin N)) :=
    ⟨fun a b => funext fun e => e.elim0⟩
  have hcol : ∀ γ, colourVector N F γ =
      SlabFoam.levelGauge (LevelData.empty N) γ := by
    intro γ
    have hfill : IsFillable γ :=
      (hasDualFamilies_empty N).isFillable ⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
        fun p i => ⟨fun ⟨e, _⟩ => e.elim0, fun ⟨e, _⟩ => e.elim0⟩⟩
    refine Eq.trans ?_ ((mul_one _).trans rfl :
      SlabFoam.levelGauge (LevelData.empty N) γ * 1 =
      _)
    rw [← Witness.evaluation_of_numTriangles_eq_zero F.toDecoratedFoam rfl N,
      DecoratedFoam.evaluation, Finset.mul_sum]
    rw [colourVector, Finset.filter_true_of_mem fun c _ => Subsingleton.elim _ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hL := LevelData.hasParity_empty γ
    rw [SlabFoam.lowerWeight_eq_levelGauge_mul F c (Subsingleton.elim _ _) hfill hL fun i j _ => by
      obtain ⟨e₀, e₁⟩ := SlabFoam.startsAt_endsAt_of_empty_top F.toSlab c i j
      erw [e₀, e₁]
      exact SlabFoam.isLevelReference_empty]
    rw [Colouring.openWeight_empty _ hF, DecoratedFoam.colourValue_eq]
    ring
  have hcov : ∀ γ, colourCovector N F γ =
      (SlabFoam.levelGauge (LevelData.empty N) γ)⁻¹ := by
    intro γ
    refine eq_inv_of_mul_eq_one_left ?_
    have e := algebraMap_polynomialValue_int (N := N) F F
    rw [polynomialValue_emptyBetween_stack, map_one, dotProduct,
      Fintype.sum_subsingleton _ γ, hcol] at e
    rw [mul_comm, ← e]
  constructor
  · refine ⟨Finsupp.single F 1, ?_, ?_⟩
    · exact Submodule.subset_span
        ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hh, by rw [degree_emptyBetween]; simp,
          rfl⟩
    · rw [colourRowMap_apply, colourRow_single]
      funext γ
      rw [map_one, one_mul, hcol]
  · refine ⟨Finsupp.single F 1, ?_, ?_⟩
    · exact Submodule.subset_span
        ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hh, by rw [degree_emptyBetween]; simp,
          rfl⟩
    · rw [colourColumnMap_apply, colourColumn_single]
      funext γ
      rw [map_one, one_mul, hcov]

namespace BraidDrawing

variable {m : ℕ}

/-- The factor of coloured rectangles in the row of the cup. -/
noncomputable def circleFactor (κ : Fin m → Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∏ q, ∏ i ∈ κ q, (∏ j ∈ Finset.univ.erase i, diagonal ℤ i j)⁻¹

/-- The row of the births of the first `p` rectangles. -/
noncomputable def circleRow (m N p : ℕ) : ColouringFunction N (circleWeb m p) := fun γ =>
  ratFunMap N ℚ (SlabFoam.levelGauge (circleData (circleColours γ.1)) γ.1 *
    circleFactor (circleColours γ.1))

/-- The column of their deaths. -/
noncomputable def circleColumn (m N p : ℕ) : ColouringFunction N (circleWeb m p) := fun γ =>
  ratFunMap N ℚ (SlabFoam.levelGauge (circleData (circleColours γ.1)) γ.1)⁻¹

/-- **The colouring before a birth.**  It is the only one that has an entry. -/
theorem exists_predecessor (q : Fin m) (γ' : {γ // γ ∈ (circleWeb m (q + 1)).colourings N}) :
    ∃ a γ₀, (circleWeb m q).IsColouring γ₀ ∧
      (diagram (emptyWord m)).IsPigmentChange a (circleThickness q) (circleThickness (q + 1))
        ((diagram (emptyWord m)).webColour (circleThickness q) γ₀)
        ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ'.1) ∧
      ∀ γ : Fin (circleWeb m q).numEdges → Finset (Fin N),
        (∃ b, (diagram (emptyWord m)).IsPigmentChange b (circleThickness q)
          (circleThickness (q + 1)) ((diagram (emptyWord m)).webColour (circleThickness q) γ)
          ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ'.1)) → γ = γ₀ := by
  classical
  have hγ' : (circleWeb m (q + 1)).IsColouring γ'.1 := (Finset.mem_filter.1 γ'.2).2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((card_circleColours hγ' q).trans (by simp))
  have hκ := (DrawnDiagram.isPieceColouring_webColour_iff (isThinning_circles (q + 1))).2 hγ'
  obtain ⟨κ, hκ₀, hstep⟩ := DrawnDiagram.exists_pigmentChange (isThinning_circles (q + 1))
    (isThinning_circles (q : ℕ)) hκ a fun x => by
      obtain ⟨j, r, rfl⟩ := exists_piece_seg x
      rcases eq_or_ne r q with rfl | hr
      · refine .inr (.inr ⟨by simp [circleThickness], ?_⟩)
        rw [webColour_seg hγ' j r, ha]
        exact Finset.mem_singleton_self a
      · have : (r : ℕ) ≠ q := fun e => hr (Fin.ext e)
        refine .inl ?_
        simp only [circleThickness, piecePosition_seg]
        split_ifs <;> omega
  obtain ⟨γ₀, hγ₀, e₀⟩ := hκ₀.exists_colouring (isThinning_circles (q : ℕ))
  have h₀ : (diagram (emptyWord m)).IsPigmentChange a (circleThickness q) (circleThickness (q + 1))
      ((diagram (emptyWord m)).webColour (circleThickness q) γ₀)
      ((diagram (emptyWord m)).webColour (circleThickness (q + 1)) γ'.1) := by
    rw [e₀]; exact hstep.symm
  refine ⟨a, γ₀, hγ₀, h₀, fun γ ⟨b, hb⟩ => ?_⟩
  have e := circleColours_change q hb q
  rw [if_pos rfl, ha] at e
  obtain rfl : a = b := Finset.singleton_injective e
  exact DrawnDiagram.webColour_injective (hb.symm.unique h₀.symm)

/-- **The births and the deaths** of the first `p` rectangles. -/
theorem circleRow_mem_and_circleColumn_mem : ∀ p, p ≤ m →
    circleRow m N p ∈ rowsOfDegree N (circleWeb m p) (-(((N : ℤ) - 1) * p)) ∧
      circleColumn m N p ∈ columnsOfDegree N (circleWeb m p) (-(((N : ℤ) - 1) * p))
  | 0, _ => by
    classical
    have h0 : (circleWeb m 0).numEdges = 0 := by
      show ((diagram (emptyWord m)).pieceSupport (circleThickness 0)).card = 0
      rw [Finset.card_eq_zero, DrawnDiagram.pieceSupport, Finset.filter_eq_empty_iff]
      exact fun k _ h => h (by simp [circleThickness])
    have hκ : ∀ γ : {γ // γ ∈ (circleWeb m 0).colourings N},
        circleColours γ.1 = fun _ => ∅ := fun γ => funext fun q => Finset.card_eq_zero.1
      ((card_circleColours (Finset.mem_filter.1 γ.2).2 q).trans (by simp))
    have hL : circleData (fun _ : Fin m => (∅ : Finset (Fin N))) = LevelData.empty N := by
      simp only [circleData, circlesWith, LevelData.empty]
      congr <;> funext i <;> simp
      all_goals rfl
    obtain ⟨hr, hc⟩ := levelGauge_empty_mem (N := N) h0
    simp only [Nat.cast_zero, mul_zero, neg_zero]
    exact ⟨by convert hr using 1; funext γ; simp [circleRow, hκ γ, hL, circleFactor],
      by convert hc using 1; funext γ; simp [circleColumn, hκ γ, hL]⟩
  | p + 1, hp => by
    classical
    obtain ⟨hr, hc⟩ := circleRow_mem_and_circleColumn_mem p (by omega)
    let q : Fin m := ⟨p, by omega⟩
    have hd : ∀ n, HasDualFamilies N (circleWeb m n) := fun n =>
      (isThinning_circles n).hasDualFamilies N
    have hb := (isMatrixOfDegree_birth (N := N) q).vecMul_mem (hd _) hr
    have hk := (isMatrixOfDegree_death (N := N) q).mulVec_mem (hd _) hc
    rw [show -(((N : ℤ) - 1) * (p : ℕ)) + -((N : ℤ) - 1) = -(((N : ℤ) - 1) * (p + 1 : ℕ)) by
      push_cast; ring] at hb
    rw [show -((N : ℤ) - 1) + -(((N : ℤ) - 1) * (p : ℕ)) = -(((N : ℤ) - 1) * (p + 1 : ℕ)) by
      push_cast; ring] at hk
    have hstep : ∀ γ' : {γ // γ ∈ (circleWeb m (p + 1)).colourings N},
        Matrix.vecMul (circleRow m N p) (rationalMatrix (SlabFoam.colourMatrix N (birth q)))
            γ' = -circleRow m N (p + 1) γ' ∧
          Matrix.mulVec (rationalMatrix (SlabFoam.colourMatrix N (death q)))
            (circleColumn m N p) γ' = circleColumn m N (p + 1) γ' := by
      intro γ'
      have hγ' : (circleWeb m (p + 1)).IsColouring γ'.1 := (Finset.mem_filter.1 γ'.2).2
      obtain ⟨a, γ₀, hγ₀, h₀, huniq⟩ := exists_predecessor q γ'
      let γ₁ : {γ // γ ∈ (circleWeb m p).colourings N} :=
        ⟨γ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ₀⟩⟩
      have hb₀ := colourMatrix_birth q hγ₀ hγ' h₀
      have hd₀ := colourMatrix_death q hγ₀ hγ' h₀
      have hfac : circleFactor (circleColours γ'.1) =
          circleFactor (circleColours γ₀) * (∏ j ∈ Finset.univ.erase a, diagonal ℤ a j)⁻¹ := by
        have h0 : circleColours γ₀ q = ∅ :=
          DrawnDiagram.webColour_of_absent _ (by simp [circleThickness, q])
        have e : ∀ r, circleColours γ'.1 r = if r = q then {a} else circleColours γ₀ r :=
          circleColours_change q h₀
        simp only [circleFactor, e]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
          ← Finset.mul_prod_erase Finset.univ (fun r => ∏ i ∈ circleColours γ₀ r,
            (∏ j ∈ Finset.univ.erase i, diagonal ℤ i j)⁻¹) (Finset.mem_univ q),
          if_pos rfl, Finset.prod_singleton, h0, Finset.prod_empty, one_mul, mul_comm]
        refine congrArg (· * _) (Finset.prod_congr rfl fun r hr => ?_)
        rw [if_neg (Finset.mem_erase.1 hr).1]
      constructor
      · show ∑ γ, circleRow m N p γ * rationalMatrix _ γ γ' = _
        rw [Fintype.sum_eq_single γ₁ fun γ hne => ?_]
        · simp only [circleRow, rationalMatrix, γ₁, hfac, ← map_mul, ← map_neg]
          congr 1
          linear_combination circleFactor (circleColours γ₀) * hb₀
        · refine mul_eq_zero_of_right _ ?_
          show ratFunMap N ℚ (SlabFoam.colourMatrix N (birth q) γ.1 γ'.1) = 0
          rw [show SlabFoam.colourMatrix N (birth q) γ.1 γ'.1 = 0 from by_contra fun h => ?_,
            map_zero]
          obtain ⟨-, -, b, hb⟩ := (DrawnDiagram.isPieceStep_slab (N := N) (isThinning_circles p)
            (isThinning_circles (p + 1)) (isCycleStep_circle q)).exists_of_ne_zero h
          exact hne (Subtype.ext (huniq γ.1 ⟨b, hb⟩))
      · show ∑ γ, rationalMatrix _ γ' γ * circleColumn m N p γ = _
        rw [Fintype.sum_eq_single γ₁ fun γ hne => ?_]
        · simp only [circleColumn, rationalMatrix, γ₁, ← map_mul]
          congr 1
          have h1 := SlabFoam.levelGauge_ne_zero 
            (L := circleData (circleColours γ'.1)) ((isThinning_circles (p + 1)).isFillable _ hγ')
          have h2 := SlabFoam.levelGauge_ne_zero 
            (L := circleData (circleColours γ₀)) ((isThinning_circles p).isFillable _ hγ₀)
          field_simp
          linear_combination hd₀
        · refine mul_eq_zero_of_left ?_ _
          show ratFunMap N ℚ (SlabFoam.colourMatrix N (death q) γ'.1 γ.1) = 0
          rw [show SlabFoam.colourMatrix N (death q) γ'.1 γ.1 = 0 from by_contra fun h => ?_,
            map_zero]
          obtain ⟨-, -, b, hb⟩ := (DrawnDiagram.isPieceStep_slab (N := N)
            (isThinning_circles (p + 1)) (isThinning_circles p)
            (isCycleStep_circle q).symm).exists_of_ne_zero h
          exact hne (Subtype.ext (huniq γ.1 ⟨b, hb.symm⟩))
    refine ⟨?_, (funext fun γ' => (hstep γ').2) ▸ hk⟩
    rw [show circleRow m N (p + 1) = -Matrix.vecMul (circleRow m N p)
      (rationalMatrix (SlabFoam.colourMatrix N (birth q))) from
        funext fun γ' => by rw [Pi.neg_apply, (hstep γ').1, neg_neg]]
    exact neg_mem hb

/-- The factor of colours, one for each rectangle, is that of their level. -/
theorem ratFunMap_circleFactor_singleton (y : Fin m → Fin N) :
    ratFunMap N ℚ (circleFactor fun q => {y q}) = levelFactor N y := by
  simp only [circleFactor, levelFactor, Finset.prod_singleton, map_prod, map_inv₀, diagonal,
    ratFunMap, IsLocalization.map_eq, map_sub, MvPolynomial.map_X]

/-- Without letters every point is the level of a colouring, and of one alone. -/
theorem level_bijective (r : (diagram (emptyWord m)).State) :
    Function.Bijective fun a : LevelColouring (emptyWord m) N r => a.1 0 :=
  ⟨fun a b h => Subtype.ext (funext fun l => by rw [Fin.fin_one_eq_zero l]; exact h),
    fun y => ⟨⟨fun _ => y, rfl, fun c => c.elim0⟩, rfl⟩⟩

/-- The data of a coloured resolution without letters count the colours. -/
theorem levelData_emptyWord (r : (diagram (emptyWord m)).State)
    (a : LevelColouring (emptyWord m) N r) :
    levelData a = circleData fun q => {a.1 0 q} := by
  classical
  have hword : wideWord (emptyWord m) r = [] := rfl
  have hcirc : ∀ i, Vinyl.strandCircles (k := m) i [] (a.1 0) [] =
      (circlesWith (fun q => ({a.1 0 q} : Finset (Fin N))) i).card := fun i => by
    rw [Vinyl.strandCircles, Finset.card_image_of_injective _ fun p p' h => ?_]
    · congr 1
      ext q
      simp [circlesWith, eq_comm]
    · obtain ⟨n, hn⟩ := Quotient.exact h
      have h1 : Vinyl.strandPerm (k := m) [] [] = 1 := Equiv.ext fun _ => rfl
      simpa [h1] using hn
  simp only [levelData, circleData, hword,
    show Vinyl.choicesOf (wide (emptyWord m) r) a.1 = [] from rfl, hcirc, Vinyl.pairLetters,
    Nat.cast_zero, sub_zero]
  congr 1
  funext i j
  have hnil : colouringEvents (emptyWord m) N r a i j = [] := by
    simp [colouringEvents, labelledWord, Vinyl.levelEvents, Vinyl.rankEvents]
  simp [levelRefs, hnil, eventPoints]

/-- The gauge of a colouring without letters. -/
theorem colouringGauge_emptyWord (r : (diagram (emptyWord m)).State)
    (a : LevelColouring (emptyWord m) N r) :
    colouringGauge a = SlabFoam.levelGauge (circleData fun q => {a.1 0 q})
      (levelColouringEquiv (emptyWord m) N r a).1 := by
  rw [colouringGauge, levelData_emptyWord]
  refine (congrArg _ ?_).trans (mul_one _)
  have h : ∀ i j : Fin N, Vinyl.choiceGauge i j (labelledWord (emptyWord m) r) (a.1 0)
      (Vinyl.choicesOf (wide (emptyWord m) r) a.1) = 0 := fun i j => by
    simp [Vinyl.choiceGauge, labelledWord, Vinyl.levelEvents, Vinyl.rankEvents, eventPoints,
      eventGauge, List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
  simp [Vinyl.gaugeSign, h]

/-- The row and the column of all rectangles on any presentation of their thicknesses. -/
theorem circleRow_mem_of_eq {g : (diagram (emptyWord m)).Piece → ℕ}
    (hg : (diagram (emptyWord m)).IsThinning (circleState m) g) (e : g = circleThickness m) :
    (fun γ : {γ // γ ∈ ((diagram (emptyWord m)).pieceWeb hg).colourings N} =>
        ratFunMap N ℚ (SlabFoam.levelGauge (circleData fun q =>
            (diagram (emptyWord m)).webColour g γ.1 (.inl (seg (emptyWord m) 0 q))) γ.1 *
          circleFactor fun q =>
            (diagram (emptyWord m)).webColour g γ.1 (.inl (seg (emptyWord m) 0 q)))) ∈
      rowsOfDegree N ((diagram (emptyWord m)).pieceWeb hg) (-(((N : ℤ) - 1) * m)) ∧
    (fun γ : {γ // γ ∈ ((diagram (emptyWord m)).pieceWeb hg).colourings N} =>
        ratFunMap N ℚ (SlabFoam.levelGauge (circleData fun q =>
            (diagram (emptyWord m)).webColour g γ.1 (.inl (seg (emptyWord m) 0 q))) γ.1)⁻¹) ∈
      columnsOfDegree N ((diagram (emptyWord m)).pieceWeb hg) (-(((N : ℤ) - 1) * m)) := by
  subst e
  exact circleRow_mem_and_circleColumn_mem m le_rfl

variable (r : (diagram (emptyWord m)).State)

/-- The colour of the segment at the top of a position. -/
theorem pieceColour_top (a : LevelColouring (emptyWord m) N r) (q : Fin m) :
    (diagram (emptyWord m)).pieceColour r (levelColouringEquiv (emptyWord m) N r a).1
      (.inl (seg (emptyWord m) 0 q)) = {a.1 0 q} := by
  obtain rfl : r = circleState m := funext fun c => c.elim0
  have hp := pieceThickness_eq_one (m := m) (.inl (seg (emptyWord m) 0 q))
  obtain ⟨i, hi⟩ := exists_pieceAt (w := emptyWord m) (r := circleState m)
    (x := .inl (seg (emptyWord m) 0 q)) (by rw [hp]; exact one_ne_zero)
  rw [← hi]
  refine ((diagram (emptyWord m)).pieceColour_pieceAt _ i).trans ?_
  show pieceColour (emptyWord m) N (circleState m) a.1 _ = _
  rw [hi, pieceColour_tail (tailPt_seg _ _ _) (by rw [hp]; exact one_ne_zero)]
  show ({a.1 (levelIndex (emptyWord m) 0) q} : Finset (Fin N)) = _
  exact congrArg (fun l => ({a.1 l q} : Finset (Fin N)))
    (Fin.ext (Nat.lt_one_iff.1 (levelIndex (emptyWord m) 0).2))

/-- **The cup.** -/
theorem cupRow_mem :
    (resolutionFrame (emptyWord m) N r rfl).gauge ∈
      rowsOfDegree N ((diagram (emptyWord m)).resolution r) (-(((N : ℤ) - 1) * m)) := by
  obtain rfl : r = circleState m := funext fun c => c.elim0
  have key := (circleRow_mem_of_eq (N := N)
    ((diagram (emptyWord m)).isThinning_pieceThickness (circleState m))
    (funext fun x => by rw [pieceThickness_eq_one]; simp [circleThickness])).1
  refine (congrArg (· ∈ _) (funext fun χ => ?_)).mpr key
  obtain ⟨a, rfl⟩ := (levelColouringEquiv (emptyWord m) N (circleState m)).surjective χ
  erw [gauge_levelColouringEquiv, DrawnDiagram.webColour_pieceThickness, colouringGauge_emptyWord]
  simp only [pieceColour_top, map_mul, ratFunMap_circleFactor_singleton]
  rfl

/-- **The cap.** -/
theorem capColumn_mem :
    (fun χ => ratFunMap N ℚ
      (colouringGauge ((levelColouringEquiv (emptyWord m) N r).symm χ))⁻¹) ∈
      columnsOfDegree N ((diagram (emptyWord m)).resolution r) (-(((N : ℤ) - 1) * m)) := by
  obtain rfl : r = circleState m := funext fun c => c.elim0
  have key := (circleRow_mem_of_eq (N := N)
    ((diagram (emptyWord m)).isThinning_pieceThickness (circleState m))
    (funext fun x => by rw [pieceThickness_eq_one]; simp [circleThickness])).2
  refine (congrArg (· ∈ _) (funext fun χ => ?_)).mpr key
  obtain ⟨a, rfl⟩ := (levelColouringEquiv (emptyWord m) N (circleState m)).surjective χ
  erw [Equiv.symm_apply_apply, DrawnDiagram.webColour_pieceThickness, colouringGauge_emptyWord]
  simp only [pieceColour_top]
  rfl

/-- The gauge of a colouring does not vanish. -/
theorem colouringGauge_emptyWord_ne_zero (a : LevelColouring (emptyWord m) N r) :
    colouringGauge a ≠ 0 := by
  classical
  rw [colouringGauge_ne_zero_iff]
  exact SlabFoam.levelGauge_ne_zero (((diagram (emptyWord m)).isThinning_pieceThickness
    r).isFillable
    _ (Finset.mem_filter.1 (levelColouringEquiv (emptyWord m) N r a).2).2)

/-- **Cup against cap.**  The row of an element pairs with the cap to a symmetric polynomial
whose value at zero is the top coefficient. -/
theorem exists_row_dotProduct_cap [NeZero N] (z : Vinyl.invariants (Vinyl.bottSamelson m [])) :
    ∃ s : SymPoly N ℚ, symPolyMap N s =
        (resolutionFrame (emptyWord m) N r rfl).rows.row z ⬝ᵥ
        (fun χ => ratFunMap N ℚ
          (colouringGauge ((levelColouringEquiv (emptyWord m) N r).symm χ))⁻¹) ∧
      evalZero N ℚ s = Vinyl.topCoefficient N m z.1 := by
  classical
  obtain ⟨q, hq, hv, hc, -⟩ :=
    Vinyl.exists_isSymmetric_pointResidue (σ := Fin N) (Vinyl.toPolynomial z.1)
  refine ⟨⟨q, hq⟩, ?_, by rw [Fintype.card_fin] at hc; exact hc⟩
  show algebraMap _ _ q = _
  rw [hv, Vinyl.pointResidue, dotProduct]
  erw [← (levelColouringEquiv (emptyWord m) N r).sum_comp]
  rw [Subsingleton.elim (Classical.decEq (Fin m)) (instDecidableEqFin m)]
  refine Eq.symm (Fintype.sum_bijective (fun a : LevelColouring (emptyWord m) N r => a.1 0)
    (level_bijective r) _ _ fun a => ?_)
  erw [Vinyl.WordFrame.rows_row_apply, gauge_levelColouringEquiv, choice_levelColouringEquiv,
    Equiv.symm_apply_apply, Vinyl.wordEval_nil, map_inv₀]
  have hne := (map_ne_zero (ratFunMap N ℚ)).2 (colouringGauge_emptyWord_ne_zero r a)
  rw [show ∀ G K V : FractionRing (MvPolynomial (Fin N) ℚ), G * K * V * G⁻¹ = G * G⁻¹ * (V * K)
    from fun G K V => by ring, mul_inv_cancel₀ hne, one_mul]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename _ _),
    ← MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_rename]
  rfl

variable (m N)

/-- **The cup field.**  In connected frames of the word without letters the unit has the row of a
cup. -/
theorem row_unitElement_mem
    (hconn : ∀ Φ ∈ resolutionFrames N m [], ∀ Φ' ∈ resolutionFrames N m [],
      Φ.rows.IsRealised Φ'.rows LinearMap.id 0) :
    ∀ Φ ∈ resolutionFrames N m [],
      Φ.rows.row (Vinyl.unitElement m) ∈ rowsOfDegree N Φ.web (-(((N : ℤ) - 1) * m)) := by
  intro Φ hΦ
  obtain ⟨-, M, hM, hrow⟩ := hconn _ (resolutionFrame_mem (emptyWord m) N (circleState m) rfl) _ hΦ
  have h₀ : (resolutionFrame (emptyWord m) N (circleState m) rfl).rows.row (Vinyl.unitElement m) =
      (resolutionFrame (emptyWord m) N (circleState m) rfl).gauge := funext fun χ => by
    erw [Vinyl.WordFrame.rows_row_apply, Vinyl.wordEval_nil]
    simp [Vinyl.unitElement]
  have hk := hM.vecMul_mem Φ.hasDualFamilies (cupRow_mem (N := N) (circleState m))
  rw [add_zero] at hk
  refine (congrArg (· ∈ _) ((hrow _).trans (congrArg (Matrix.vecMul · M) h₀))).mpr hk

/-- **The cap field.**  In connected frames of the word without letters a column reads off the top
coefficient. -/
theorem exists_capColumn [NeZero N]
    (hconn : ∀ Φ ∈ resolutionFrames N m [], ∀ Φ' ∈ resolutionFrames N m [],
      Φ.rows.IsRealised Φ'.rows LinearMap.id 0) :
    ∀ Φ ∈ resolutionFrames N m [],
      ∃ κ ∈ columnsOfDegree N Φ.web (-(((N : ℤ) - 1) * m)),
        ∀ z : Vinyl.invariants (Vinyl.bottSamelson m []), ∃ s,
          symPolyMap N s = Φ.rows.row z ⬝ᵥ κ ∧ evalZero N ℚ s = Vinyl.topCoefficient N m z.1 := by
  intro Φ hΦ
  obtain ⟨-, M, hM, hrow⟩ := hconn _ hΦ _ (resolutionFrame_mem (emptyWord m) N (circleState m) rfl)
  have hk := hM.mulVec_mem Φ.hasDualFamilies
    (capColumn_mem (circleState m))
  rw [zero_add] at hk
  refine ⟨_, hk, fun z => ?_⟩
  obtain ⟨s, hs, hs'⟩ := exists_row_dotProduct_cap (N := N) (circleState m) z
  refine ⟨s, hs.trans ?_, hs'⟩
  exact (congrArg (· ⬝ᵥ _) (hrow z)).trans (Matrix.dotProduct_mulVec _ _ _).symm

end BraidDrawing

end GlFoam
