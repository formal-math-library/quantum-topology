/-
Families of matrix factorisations and grids with blocks under a change of rings.
-/
import Canon.Lemmas.Dowlin.BlockGrid
import Canon.Lemmas.Dowlin.Family.Crossing
import Canon.Lemmas.Dowlin.Family.Iterate
import Canon.Lemmas.Dowlin.Family.Pieces

/-!
# Change of rings in families of matrix factorisations

A ring map acts on a family of matrix factorisations and on a grid with blocks.  It commutes
with the resolution at the blocks, with the values and with the passage from a grid to its
family.

## Main declarations

* `FloerLinks.Detection.mapFamily`, `FloerLinks.Detection.total_mapFamily`.
* `FloerLinks.Detection.mapGrid`, `FloerLinks.Detection.family_mapGrid`.
-/

open MvPolynomial Matrix Function Dowlin Dowlin.Family Grid

namespace FloerLinks.Detection

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')

section Substitution

variable {σ : Type*} [DecidableEq σ]

/-- A change of the coefficients commutes with a substitution. -/
theorem map_substVar (j : σ) (x p : MvPolynomial σ R) :
    MvPolynomial.map φ (substVar j x p) =
      substVar j (MvPolynomial.map φ x) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases eq_or_ne i j with rfl | hi
    · simp [hp]
    · simp [hp, hi]

/-- A change of the coefficients commutes with a divided difference. -/
theorem map_divDiff (j : σ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (divDiff j p) = divDiff j (MvPolynomial.map φ p) := by
  refine eq_of_X_mul_eq (j := j) ?_
  rw [X_mul_divDiff, ← map_X φ j, ← map_mul, X_mul_divDiff, map_sub, map_substVar, map_zero]

end Substitution

variable {m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (F : Family R m ι) (κ : R)

/-- The image of a family under a change of rings. -/
noncomputable def mapFamily : Family R' m ι where
  mat c := (F.mat c).map (MvPolynomial.map φ)
  omega := φ F.omega
  slope j b := φ (F.slope j b)
  gauge j x := φ (F.gauge j x)
  sq c := by
    rw [← Matrix.map_mul, F.sq]
    refine Matrix.ext fun x y => ?_
    by_cases h : x = y <;> simp [h]
  intertwine c j := by
    refine Matrix.ext fun x y => ?_
    have h := congrArg (MvPolynomial.map φ) (F.intertwine_apply j c x y)
    simpa [diagonal_mul, mul_diagonal, map_substVar] using h

/-- The values of the image at a block. -/
theorem evalMat_mapFamily (j : Fin m) (c : Fin m → Bool) (b : Bool) :
    (mapFamily φ F).evalMat (φ κ) j c b = (F.evalMat κ j c b).map (MvPolynomial.map φ) := by
  refine Matrix.ext fun x y => ?_
  simp [evalMat, mapFamily, map_substVar]

/-- The divided differences of the image. -/
theorem evalDiff_mapFamily (j : Fin m) (c : Fin m → Bool) (b : Bool) :
    (mapFamily φ F).evalDiff (φ κ) j c b = (F.evalDiff κ j c b).map (MvPolynomial.map φ) := by
  refine Matrix.ext fun x y => ?_
  simp [evalDiff, mapFamily, map_substVar, map_divDiff]

/-- The maps between the two choices of the image. -/
theorem edgeMap_mapFamily (j : Fin m) (c : Fin m → Bool) :
    (mapFamily φ F).edgeMap (φ κ) j c = (F.edgeMap κ j c).map (MvPolynomial.map φ) := by
  have hd : diagonal (fun x => C ((mapFamily φ F).gauge j x)) =
      (diagonal fun x => (C (F.gauge j x) : MvPolynomial (Fin m) R)).map (MvPolynomial.map φ) := by
    rw [diagonal_map (map_zero _)]
    simp [mapFamily]
  simp only [edgeMap, evalDiff_mapFamily, hd, Matrix.map_add _ (map_add _)]
  congr 1
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, MvPolynomial.map_C]

/-- **Resolution at a block commutes with a change of rings.** -/
theorem res_mapFamily (j : Fin m) (s : Bool) :
    (mapFamily φ F).res (φ κ) j s = mapFamily φ (F.res κ j s) := by
  refine Family.eq_of_data (fun c x y => ?_) ?_ ?_ fun i x => ?_
  · obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    show (mapFamily φ F).slotMatrix (φ κ) j c s a b x y =
      MvPolynomial.map φ (F.slotMatrix κ j c s a b x y)
    have h1 : (1 : Matrix ι ι (MvPolynomial (Fin m) R')) x y =
        MvPolynomial.map φ ((1 : Matrix ι ι (MvPolynomial (Fin m) R)) x y) := by
      by_cases h : x = y <;> simp only [Matrix.one_apply, h, if_true, if_false, map_one, map_zero]
    cases s <;> fin_cases a <;> fin_cases b <;>
      simp only [slotMatrix, evalMat_mapFamily, edgeMap_mapFamily,
        Bool.false_eq_true, if_false, if_true, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.map_apply, Matrix.neg_apply,
        Matrix.zero_apply, map_neg, map_zero, h1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk]
  · simp [res, mapFamily]
  · funext i b
    rcases eq_or_ne i j with rfl | hi
    · simp [res, mapFamily]
    · simp [res, mapFamily, hi]
  · rcases eq_or_ne i j with rfl | hi
    · simp [res, mapFamily]
    · simp [res, mapFamily, hi]

/-- Renaming the indices commutes with a change of rings. -/
theorem reindex_mapFamily (e : ι ≃ ι') :
    (mapFamily φ F).reindex e = mapFamily φ (F.reindex e) :=
  Family.eq_of_data (fun _ _ _ => rfl) rfl rfl fun _ _ => rfl

/-- Resolution at the first blocks commutes with a change of rings. -/
theorem resUpTo_mapFamily (crossing : Fin m → Bool) :
    ∀ k (h : k ≤ m),
      (mapFamily φ F).resUpTo (φ κ) crossing k h = mapFamily φ (F.resUpTo κ crossing k h)
  | 0, _ => reindex_mapFamily φ F _
  | k + 1, h => by
    show (((mapFamily φ F).resUpTo (φ κ) crossing k _).res (φ κ) ⟨k, h⟩ _).reindex _ = _
    rw [resUpTo_mapFamily crossing k, res_mapFamily, reindex_mapFamily]
    rfl

/-- **The resolution at all blocks commutes with a change of rings.** -/
theorem total_mapFamily (crossing : Fin m → Bool) :
    (mapFamily φ F).total (φ κ) crossing = (F.total κ crossing).map φ := by
  refine Matrix.ext fun x y => ?_
  rw [Family.total, resUpTo_mapFamily]
  simp [Family.total, mapFamily, constantCoeff_map]

section Grid

variable {n : ℕ} (G : BlockGrid R n m)

/-- The image of a grid with blocks under a change of rings. -/
def mapGrid : BlockGrid R' n m where
  point := G.point
  weight := φ ∘ G.weight
  two_le := G.two_le
  rows_disjoint := G.rows_disjoint
  cols_disjoint := G.cols_disjoint
  weight_block t := by
    funext x
    have h := congrArg φ (congrFun (G.weight_block t) x)
    simp only [offBlock, apply_ite φ, map_one] at h ⊢
    exact h

/-- The points of the image. -/
theorem point_mapGrid : (mapGrid φ G).point = G.point :=
  rfl

/-- The weights of the image. -/
theorem weight_mapGrid : (mapGrid φ G).weight = φ ∘ G.weight :=
  rfl

/-- The four lines of a block of the image. -/
theorem lines_mapGrid (t : Fin m) :
    (mapGrid φ G).upperRow t = φ (G.upperRow t) ∧ (mapGrid φ G).lowerRow t = φ (G.lowerRow t) ∧
      (mapGrid φ G).leftCol t = φ (G.leftCol t) ∧ (mapGrid φ G).rightCol t = φ (G.rightCol t) := by
  simp [mapGrid, BlockGrid.upperRow, BlockGrid.lowerRow, BlockGrid.leftCol, BlockGrid.rightCol]

/-- The slopes of the image. -/
theorem slope_mapGrid (t : Fin m) (b : Bool) : (mapGrid φ G).slope t b = φ (G.slope t b) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := lines_mapGrid φ G t
  cases b <;> simp [BlockGrid.slope, h₁, h₂, h₃, h₄]

variable [Invertible (2 : R)] [Invertible (2 : R')]

omit [Fintype ι] [DecidableEq ι] in
/-- One half goes to one half. -/
theorem map_invOf_two : φ (⅟2 : R) = ⅟2 := by
  refine (invOf_eq_left_inv ?_).symm
  rw [← map_ofNat φ 2, ← map_mul, invOf_mul_self, map_one]

/-- The middles of the image. -/
theorem mid_mapGrid (t : Fin m) : (mapGrid φ G).mid t = φ (G.mid t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := lines_mapGrid φ G t
  simp [BlockGrid.mid, h₁, h₂, h₃, h₄, map_invOf_two]

/-- **The family of the image of a grid is the image of its family.** -/
theorem family_mapGrid (S : SignAssignment n) :
    (mapGrid φ G).family S = mapFamily φ (G.family S) := by
  have hmid : (mapGrid φ G).mid = φ ∘ G.mid := funext (mid_mapGrid φ G)
  refine Family.eq_of_data (fun c x y => ?_) ?_ ?_ fun i x => ?_
  · show weightedMatrix S ((mapGrid φ G).familyWeight c) x y =
      ((weightedMatrix S (G.familyWeight c)).map (MvPolynomial.map φ)) x y
    rw [weightedMatrix_map]
    congr 2
    funext p
    simp only [BlockGrid.familyWeight, BlockGrid.weightAt, weight_mapGrid, Function.comp_apply,
      Pi.mul_apply, point_mapGrid,
      Finset.prod_apply, map_mul, map_prod, MvPolynomial.map_C]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_cornerWeight]
    have ht := mid_mapGrid φ G t
    cases c t <;> simp [BlockGrid.choiceValues, ht]
  · show (mapGrid φ G).potentialZero (mapGrid φ G).mid = φ (G.potentialZero G.mid)
    simp only [BlockGrid.potentialZero, hmid, Function.comp_apply, map_add, map_sum, map_mul,
      map_sub, map_one, potential, weight_mapGrid, map_prod]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := lines_mapGrid φ G t
    rw [h₁, h₂, h₃, h₄]
  · funext i b
    exact slope_mapGrid φ G i b
  · show (if x ((mapGrid φ G).point i).1 = ((mapGrid φ G).point i).2 then _ else 1) = φ _
    simp only [BlockGrid.family, mid_mapGrid, apply_ite φ, map_one]
    rfl

end Grid

end FloerLinks.Detection
