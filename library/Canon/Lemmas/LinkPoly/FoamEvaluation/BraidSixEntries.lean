/-
The colour matrices of six-valent foams as coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylSixMatrices

/-!
# The six-valent foam as local coefficients

Against the rational gauges the colour matrix of a six-valent foam has the coefficients of the
six-valent map below the letters before the frame.

* `GlFoam.BraidSix.sixMatrix_ofFn`: the coefficients at linked choices.
* `GlFoam.BraidDrawing.IsSixFrame.entries_braid`,
  `GlFoam.BraidDrawing.IsSixFrame.entries_braidBack`: the entries.
-/

namespace GlFoam

open Triangulation MvPolynomial

set_option maxSynthPendingDepth 3

namespace BraidSix

open Vinyl

/-- The coefficients at two choices of three letters are those of the linked choices. -/
theorem sixMatrix_ofFn {k N : ℕ}
    (A B : (Fin k → Fin N) → FractionRing (MvPolynomial (Fin N) ℚ)) (z : Fin k → Fin N)
    (back : Bool) (e e' : Fin 3 → Bool) (t t' : List Bool) :
    sixMatrix A B z (List.ofFn e' ++ t') (List.ofFn e ++ t) =
      if t = t' ∧ IsLinked back e e' then (if e 1 then 1 else if e 0 then -B z else A z)
      else 0 := by
  obtain ⟨x₀, x₁, x₂, rfl⟩ : ∃ x₀ x₁ x₂, e = ![x₀, x₁, x₂] :=
    ⟨e 0, e 1, e 2, funext fun q => by fin_cases q <;> rfl⟩
  obtain ⟨y₀, y₁, y₂, rfl⟩ : ∃ y₀ y₁ y₂, e' = ![y₀, y₁, y₂] :=
    ⟨e' 0, e' 1, e' 2, funext fun q => by fin_cases q <;> rfl⟩
  cases back <;> cases x₀ <;> cases x₁ <;> cases x₂ <;> cases y₀ <;> cases y₁ <;> cases y₂ <;>
    simp +decide [sixMatrix] <;> split_ifs <;> simp

end BraidSix

namespace BraidDrawing

open Vinyl BraidSix

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' r'' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ}

namespace IsSixFrame

section

variable {back : Bool} (h : IsSixFrame w c a p back r r')
  {hg' : (diagram w).IsThinning r'' ((diagram w).pieceThickness r')}
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}
  (hW : DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
    (BraidSix.program back) W)

include h hW

/-- Colourings that are not matched or have two colours at the frame are not joined. -/
theorem colourMatrix_eq_zero (α : LevelColouring w N r) (β : LevelColouring w N r')
    (hno : ¬ (Function.Injective (h.roles α) ∧ IsMatched p α β)) :
    SlabFoam.colourMatrix N W (levelColouringEquiv w N r α).1
      (levelColouringEquiv w N r' β).1 = 0 := by
  classical
  rw [SlabFoam.colourMatrix]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨hb, ht⟩ := (Finset.mem_filter.1 hy).2
  obtain ⟨A, κ, hκ, h₀, h₅, -⟩ := h.exists_history hW hb ht
  exact absurd ⟨h.injective_of_history hκ h₀ h₅, h.isMatched_of_history hκ h₀ h₅⟩ hno

/-- **The entry of two matched colourings.** -/
theorem colourMatrix_mul_gauge_six {α : LevelColouring w N r} {β : LevelColouring w N r'}
    (hf : Function.Injective (h.roles α)) (hm : IsMatched p α β)
    (hl : BraidSix.IsLinked back (sixChoice c back α) (sixChoice c (!back) β)) :
    SlabFoam.colourMatrix N W (levelColouringEquiv w N r α).1
        (levelColouringEquiv w N r' β).1 * colouringGauge α =
      colouringGauge β * weight back (sixChoice c back α) (h.roles α) := by
  classical
  obtain ⟨y, hb, ht⟩ := h.exists_colouring hW hf hm hl
  rw [SlabFoam.colourMatrix, Finset.sum_eq_single y (fun z hz hne => absurd
      (h.colouring_unique hW (Finset.mem_filter.1 hz).2.1 (Finset.mem_filter.1 hz).2.2 hb ht) hne)
    fun hy => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ y, hb, ht⟩) hy,
    hW.numerator_eq_one, map_one, one_mul, h.transferWeight_six hW hb ht]

/-- **The entries**, for coefficients with the values of the two weights. -/
theorem entries_six {A B : (Fin m → Fin N) → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hA : ∀ α : LevelColouring w N r,
      A (α.1 (c 0).castSucc) = ratFunMap N ℚ (weight back straight (h.roles α)))
    (hB : ∀ α : LevelColouring w N r,
      -B (α.1 (c 0).castSucc) = ratFunMap N ℚ (weight back outerCrossed (h.roles α)))
    (α : LevelColouring w N r) (β : LevelColouring w N r') :
    ratFunMap N ℚ (SlabFoam.colourMatrix N W (levelColouringEquiv w N r α).1
        (levelColouringEquiv w N r' β).1 * colouringGauge α) =
      if α.1 0 = β.1 0 then ratFunMap N ℚ (colouringGauge β) *
        prefixMatrix ((before w r p).map fun d => (w.get d).1.1) (sixMatrix A B) (β.1 0)
          (choicesOf (wide w r') β.1) (choicesOf (wide w r) α.1)
      else 0 := by
  rw [h.choicesOf_eq α, h.symm.choicesOf_eq β, h.before_after.1, h.before_after.2,
    prefixMatrix_append _ _ _ _ _ _ _ (by simp) (by simp), sixMatrix_ofFn _ _ _ back]
  by_cases hm : IsMatched p α β
  swap
  · rw [h.colourMatrix_eq_zero hW α β fun e => hm e.2, zero_mul, map_zero]
    split_ifs with h₀ hA' hB'
    all_goals first
      | rfl
      | exact (mul_zero _).symm
      | exact absurd ((h.matched_iff α β).2 ⟨h₀, hA', hB'.1⟩) hm
  obtain ⟨h₀, eA, eB⟩ := (h.matched_iff α β).1 hm
  have hz : bottomLevel ((before w r p).map fun d => (w.get d).1.1) (β.1 0)
      ((before w r p).map fun d => decide (β.1 d.succ ≠ β.1 d.castSucc)) =
        α.1 (c 0).castSucc := by
    rw [← eA, ← h₀, h.bottomLevel_before]
  have hval : weight back (sixChoice c back α) (h.roles α) = if sixChoice c back α 1 then 1
      else weight back (if sixChoice c back α 0 then outerCrossed else straight) (h.roles α) := by
    simp only [weight_eq]
    cases sixChoice c back α 1 <;> cases sixChoice c back α 0 <;>
      simp [straight, outerCrossed]
  rw [if_pos h₀, if_pos eA, hz]
  by_cases hf : Function.Injective (h.roles α)
  · have hl : BraidSix.IsLinked back (sixChoice c back α) (sixChoice c (!back) β) :=
      funext fun q => hf (congrFun (IsMatched.levelAt_eq h hm) q)
    rw [if_pos ⟨eB, hl⟩, h.colourMatrix_mul_gauge_six hW hf hm hl, map_mul, hval]
    refine congrArg _ ?_
    split_ifs
    · exact map_one _
    · exact (hB α).symm
    · exact (hA α).symm
  rw [h.colourMatrix_eq_zero hW α β fun e => hf e.1, zero_mul, map_zero, eq_comm, mul_eq_zero]
  refine .inr ?_
  obtain ⟨x, hx⟩ : ∃ x, BraidSix.wideAt back x = true := ⟨1, by cases back <;> rfl⟩
  obtain ⟨g, f', hf', e⟩ := exists_two_of_not_injective hf (h.roles_ne α x hx)
  have hg : ∀ q, h.roles α q = f' (g q) := fun q => congrFun e q
  have hg' : ∀ q, h.symm.roles β q = f' (g q) := fun q =>
    (congrFun (IsMatched.roles_eq h hm) q).trans (hg q)
  obtain ⟨hs, -, h02⟩ := straight_of_two back g (sixChoice c back α) (sixChoice c (!back) β)
    (fun y hy e' => h.roles_ne α y hy (by
      simp only [hg]
      exact congrArg f' e'))
    (fun y hy e' => h.symm.roles_ne β y hy (by
      simp only [hg']
      exact congrArg f' e'))
    fun q => hf' (by
      rw [← hg, ← hg]
      exact congrFun (IsMatched.levelAt_eq h hm) q)
  split_ifs with h₁ h₂ h₃
  · exact absurd h₂ (by simp [hs])
  · exact absurd h₃ (by simp [hs])
  · rw [hA α, weight_eq]
    simp only [straight, Bool.false_eq_true, if_false, hg, h02]
    cases back <;> simp
  · rfl

end

/-- The rational function of a variable. -/
theorem ratFunMap_variable {w : List (Fin (m - 1) × Bool)} {r r' : (diagram w).State}
    {c : Fin 4 → Fin w.length} {back : Bool} (h : IsSixFrame w c a p back r r')
    (α : LevelColouring w N r) (q : Fin 3) :
    ratFunMap N ℚ (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (X (h.roles α q))) = levelPoint (α.1 (c 0).castSucc) (h.strand q) := by
  rw [ratFunMap, IsLocalization.map_eq, map_X]
  rfl

variable {hg' : (diagram w).IsThinning r'' ((diagram w).pieceThickness r')}
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}

/-- **The entries of the six-valent foam.** -/
theorem entries_braid (h : IsSixFrame w c a p false r r')
    (hW : DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
      (BraidSix.program false) W)
    (ha : a + 1 + 1 < m)
    (x : LevelColouring w N r) (y : LevelColouring w N r') :
    ratFunMap N ℚ (SlabFoam.colourMatrix N W (levelColouringEquiv w N r x).1
        (levelColouringEquiv w N r' y).1 * colouringGauge x) =
      if x.1 0 = y.1 0 then ratFunMap N ℚ (colouringGauge y) *
        prefixMatrix ((before w r p).map fun d => (w.get d).1.1) (sixMatrix
          (fun z => (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1 + 1, ha⟩) /
            (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1, by omega⟩))
          fun z => (levelPoint z ⟨a + 1, by omega⟩ - levelPoint z ⟨a + 1 + 1, ha⟩) /
            (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1, by omega⟩))
          (y.1 0) (choicesOf (wide w r') y.1) (choicesOf (wide w r) x.1)
      else 0 := by
  refine h.entries_six hW (fun α => ?_) (fun α => ?_) x y <;>
  · simp only [weight_eq, straight, outerCrossed, Matrix.cons_val_one, Matrix.cons_val_zero,
      Bool.false_eq_true, if_false, if_true, cond_false, map_neg, map_div₀, map_sub,
      ratFunMap_variable h]
    rfl

/-- **The entries of the foam back.** -/
theorem entries_braidBack (h : IsSixFrame w c a p true r r')
    (hW : DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
      (BraidSix.program true) W)
    (ha : a + 1 + 1 < m)
    (x : LevelColouring w N r) (y : LevelColouring w N r') :
    ratFunMap N ℚ (SlabFoam.colourMatrix N W (levelColouringEquiv w N r x).1
        (levelColouringEquiv w N r' y).1 * colouringGauge x) =
      if x.1 0 = y.1 0 then ratFunMap N ℚ (colouringGauge y) *
        prefixMatrix ((before w r p).map fun d => (w.get d).1.1) (sixMatrix
          (fun z => (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1 + 1, ha⟩) /
            (levelPoint z ⟨a + 1, by omega⟩ - levelPoint z ⟨a + 1 + 1, ha⟩))
          fun z => (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1, by omega⟩) /
            (levelPoint z ⟨a + 1, by omega⟩ - levelPoint z ⟨a + 1 + 1, ha⟩))
          (y.1 0) (choicesOf (wide w r') y.1) (choicesOf (wide w r) x.1)
      else 0 := by
  refine h.entries_six hW (fun α => ?_) (fun α => ?_) x y <;>
  · simp only [weight_eq, straight, outerCrossed, Matrix.cons_val_one, Matrix.cons_val_zero,
      Bool.false_eq_true, if_false, if_true, cond_true, map_neg, map_div₀, map_sub,
      ratFunMap_variable h]
    rfl

end IsSixFrame

end BraidDrawing

end GlFoam
