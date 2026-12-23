/-
The torsion of the cells of the pants times a polygon capped by three solid tori.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Blocks
import Canon.Lemmas.Gauge.SeifertTorsion.Value

/-!
# The torsion of the capped cells

The complex of the cells of the pants times a polygon, capped by three solid tori along any
meridians with the given counts, has the torsion of the complex of the Seifert group: it is
acyclic and the inverse of the absolute value of its torsion is `∏ (3 - trace (Pᵢ ^ cᵢ)) / qᵢ`.

* `Gauge.SeifertTorsion.CappedCells`, `Gauge.SeifertTorsion.cappedBoundary`: the complex.
* `Gauge.SeifertTorsion.IsCapping.acyclic_and_inv_abs_torsion`: the theorem.
-/

open Matrix

set_option synthInstance.maxSize 512

namespace Gauge.SeifertTorsion

/-- The cells of the capped space in each dimension. -/
abbrev CappedCells (n m : ℕ) : ℕ → Type
  | 0 => PantsNode n × Fin (m + 1)
  | 1 => ProductEdge n m
  | 2 => ProductFace n m ⊕ Cap
  | 3 => (PantsFace × Fin (m + 1)) ⊕ Cap
  | _ + 4 => Empty

instance instFintypeCappedCells (n m : ℕ) : ∀ j, Fintype (CappedCells n m j)
  | 0 => inferInstanceAs (Fintype (PantsNode n × Fin (m + 1)))
  | 1 => inferInstanceAs (Fintype (ProductEdge n m))
  | 2 => inferInstanceAs (Fintype (ProductFace n m ⊕ Cap))
  | 3 => inferInstanceAs (Fintype ((PantsFace × Fin (m + 1)) ⊕ Cap))
  | _ + 4 => inferInstanceAs (Fintype Empty)

instance instDecidableEqCappedCells (n m : ℕ) : ∀ j, DecidableEq (CappedCells n m j)
  | 0 => inferInstanceAs (DecidableEq (PantsNode n × Fin (m + 1)))
  | 1 => inferInstanceAs (DecidableEq (ProductEdge n m))
  | 2 => inferInstanceAs (DecidableEq (ProductFace n m ⊕ Cap))
  | 3 => inferInstanceAs (DecidableEq ((PantsFace × Fin (m + 1)) ⊕ Cap))
  | _ + 4 => inferInstanceAs (DecidableEq Empty)

/-- The pairs of matched cells, by the dimension of the upper one. -/
abbrev CellPair (n m : ℕ) : ℕ → Type
  | 0 => Empty
  | 1 => NodePair n m
  | 2 => EdgePair n m
  | 3 => FacePair m
  | _ + 4 => Empty

instance instFintypeCellPair (n m : ℕ) : ∀ j, Fintype (CellPair n m j)
  | 0 => inferInstanceAs (Fintype Empty)
  | 1 => inferInstanceAs (Fintype (NodePair n m))
  | 2 => inferInstanceAs (Fintype (EdgePair n m))
  | 3 => inferInstanceAs (Fintype (FacePair m))
  | _ + 4 => inferInstanceAs (Fintype Empty)

instance instDecidableEqCellPair (n m : ℕ) : ∀ j, DecidableEq (CellPair n m j)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq (NodePair n m))
  | 2 => inferInstanceAs (DecidableEq (EdgePair n m))
  | 3 => inferInstanceAs (DecidableEq (FacePair m))
  | _ + 4 => inferInstanceAs (DecidableEq Empty)

/-- The cells of the coarse complex. -/
abbrev CoarseCells : ℕ → Type
  | 0 => Unit × Unit
  | 1 => (Fin 2 × Unit) ⊕ (Unit × Unit)
  | 2 => (Fin 2 × Unit) ⊕ Fin 3
  | 3 => Fin 3
  | _ + 4 => Empty

instance instFintypeCoarseCells : ∀ j, Fintype (CoarseCells j)
  | 0 => inferInstanceAs (Fintype (Unit × Unit))
  | 1 => inferInstanceAs (Fintype ((Fin 2 × Unit) ⊕ (Unit × Unit)))
  | 2 => inferInstanceAs (Fintype ((Fin 2 × Unit) ⊕ Fin 3))
  | 3 => inferInstanceAs (Fintype (Fin 3))
  | _ + 4 => inferInstanceAs (Fintype Empty)

instance instDecidableEqCoarseCells : ∀ j, DecidableEq (CoarseCells j)
  | 0 => inferInstanceAs (DecidableEq (Unit × Unit))
  | 1 => inferInstanceAs (DecidableEq ((Fin 2 × Unit) ⊕ (Unit × Unit)))
  | 2 => inferInstanceAs (DecidableEq ((Fin 2 × Unit) ⊕ Fin 3))
  | 3 => inferInstanceAs (DecidableEq (Fin 3))
  | _ + 4 => inferInstanceAs (DecidableEq Empty)

/-- Two blocks of three as six. -/
def twoBlocks : (Fin 2 × Unit) × Fin 3 ≃ Fin 3 ⊕ Fin 3 where
  toFun x := if x.1.1 = 0 then Sum.inl x.2 else Sum.inr x.2
  invFun := Sum.elim (fun v => ((0, ()), v)) fun v => ((1, ()), v)
  left_inv := by
    rintro ⟨⟨j, ⟨⟩⟩, v⟩
    fin_cases j <;> rfl
  right_inv := by rintro (v | v) <;> rfl

/-- One block of three. -/
def oneBlock : (Unit × Unit) × Fin 3 ≃ Fin 3 where
  toFun x := x.2
  invFun v := (((), ()), v)
  left_inv := by
    rintro ⟨⟨⟨⟩, ⟨⟩⟩, v⟩
    rfl
  right_inv _ := rfl

/-- The blocks of the coarse cells as the chains of the Seifert complex. -/
def coarseChains : ∀ j, CoarseCells j × Fin 3 ≃ Chains j
  | 0 => oneBlock
  | 1 => (Equiv.sumProdDistrib _ _ _).trans
      (Equiv.sumCongr twoBlocks oneBlock)
  | 2 => (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr twoBlocks (Equiv.prodComm _ _))
  | 3 => Equiv.prodComm _ _
  | _ + 4 => Equiv.equivOfIsEmpty _ _

/-- The matching in all degrees. -/
def cellPairEquiv (n m : ℕ) :
    ∀ j, CoarseCells j ⊕ (CellPair n m (j + 1) ⊕ CellPair n m j) ≃ CappedCells n m j
  | 0 => nodePairEquiv
  | 1 => edgePairEquiv
  | 2 => facePairEquiv
  | 3 => ballPairEquiv
  | _ + 4 => Equiv.equivOfIsEmpty _ _

variable {n m : ℕ}

/-- The boundaries of the capped cells in all degrees. -/
def cappedBoundary (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1))
    (γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ))
    (β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) (k : Fin 3 → Fin 4 → ℕ) :
    ∀ j, Matrix (CappedCells n m j) (CappedCells n m (j + 1)) (Matrix (Fin 3) (Fin 3) ℝ)
  | 0 => productBoundaryOne P mid m
  | 1 => cappedTwo P mid γ
  | 2 => cappedThree P mid β k
  | _ + 3 => 0

/-- The coarse boundaries in all degrees. -/
def coarseBoundary (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q c : Fin 3 → ℕ) (p : Fin 3 → ℤ)
    (d : Fin 3 → ℝ) : ∀ j, Matrix (CoarseCells j) (CoarseCells (j + 1)) (Matrix (Fin 3) (Fin 3) ℝ)
  | 0 => wedgeCircleBoundaryOne P
  | 1 => coarseTwo P q p
  | 2 => coarseThree P q c p d
  | _ + 3 => 0

/-- Matrices of blocks multiply like their blocks. -/
theorem blockMatrix_mul {α β γ : Type*} [Fintype β]
    (F : Matrix α β (Matrix (Fin 3) (Fin 3) ℝ)) (G : Matrix β γ (Matrix (Fin 3) (Fin 3) ℝ)) :
    blockMatrix (F * G) = blockMatrix F * blockMatrix G := by
  ext x y
  simp [blockMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The boundary of the Seifert complex is the coarse boundary. -/
theorem differential_eq_coarseBoundary (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q c : Fin 3 → ℕ)
    (p : Fin 3 → ℤ) (d : Fin 3 → ℝ) (j : ℕ) :
    differential P q c p d j = (blockMatrix (coarseBoundary P q c p d j)).submatrix
      (coarseChains j).symm (coarseChains (j + 1)).symm := by
  have hloop : ∀ (G : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 2) (v v' i : Fin 3),
      (loops P * blockDiagonal G) (if s = 0 then Sum.inl v else Sum.inr v) (v', i) =
        (loopColumn P i s * G i) v v' := by
    intro G s v v' i
    rw [loops, concat_mul_blockDiagonal]
    fin_cases i <;> fin_cases s <;> simp [concat, loopColumn, fromRows_mul]
  match j with
  | 0 =>
    ext x ((y | y) | y) <;>
      simp [differential, boundaryOne, foxRow, coarseBoundary, wedgeCircleBoundaryOne,
        tensorMatrix, wedgeBoundary, blockMatrix, coarseChains, twoBlocks, oneBlock]
  | 1 =>
    ext (x | x) ((y | y) | ⟨y, i⟩) <;>
      simp [differential, boundaryTwo, foxRow, coarseBoundary, coarseTwo, wedgeCircleBoundaryTwo,
        coarseDisc, tensorMatrix, wedgeBoundary, blockMatrix, coarseChains, twoBlocks,
        oneBlock, concat,
        powerSums]
    · rcases x with x | x
      · exact hloop _ 0 x y i
      · exact hloop _ 1 x y i
  | 2 =>
    ext (x | ⟨x, i'⟩) ⟨y, i⟩
    · rcases x with x | x
      · simpa [differential, boundaryThree, coarseBoundary, coarseThree, blockMatrix,
          coarseChains, twoBlocks, oneBlock] using congrArg Neg.neg (hloop _ 0 x y i)
      · simpa [differential, boundaryThree, coarseBoundary, coarseThree, blockMatrix,
          coarseChains, twoBlocks, oneBlock] using congrArg Neg.neg (hloop _ 1 x y i)
    · rcases eq_or_ne i' i with rfl | h <;>
        simp [differential, boundaryThree, coarseBoundary, coarseThree, blockMatrix,
          coarseChains, blockDiagonal_apply, *]
  | _ + 3 =>
    ext x y
    simp [differential, coarseBoundary, blockMatrix]

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → Fin 3 → ℝ} {mid : Fin (n + 1)}
  {γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)}
  {β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)}
  {k : Fin 3 → Fin 4 → ℕ} {q c : Fin 3 → ℕ} {p : Fin 3 → ℤ}

/-- The boundaries of the capped cells form a complex. -/
theorem IsCapping.cappedBoundary_mul (h : IsCapping P mid γ β k q c p)
    (hP : P 1 * P 0 * P 2 = 1) (hmid : mid ≠ 0) :
    ∀ j, cappedBoundary P mid γ β k j * cappedBoundary P mid γ β k (j + 1) = 0
  | 0 => by
    change productBoundaryOne P mid m * cappedTwo P mid γ = 0
    rw [cappedTwo, mul_fromCols, productBoundaryOne_mul_two (mul_eq_one_comm.1 hP) hmid,
      h.boundary_disc, fromCols_zero]
  | 1 => by
    change cappedTwo P mid γ * cappedThree P mid β k = 0
    rw [cappedTwo, cappedThree, fromCols_mul_fromBlocks,
      productBoundaryTwo_mul_three (mul_eq_one_comm.1 hP) hmid, Matrix.mul_zero, add_zero,
      h.boundary_ball, fromCols_zero]
  | 2 => Matrix.mul_zero _
  | _ + 3 => Matrix.mul_zero _

/-- The projection in all degrees. -/
def cappedProjection (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Z : Matrix (Fin 2 × Unit) Cap (Matrix (Fin 3) (Fin 3) ℝ))
    (κ : Cap → Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ j, Matrix (CoarseCells j) (CappedCells n m j) (Matrix (Fin 3) (Fin 3) ℝ)
  | 0 => productProjectionZero
  | 1 => productProjectionOne P
  | 2 => cappedProjectionTwo P Z κ
  | 3 => cappedProjectionThree ν
  | _ + 4 => 0

variable {Z : Matrix (Fin 2 × Unit) Cap (Matrix (Fin 3) (Fin 3) ℝ)}
  {κ : Cap → Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}

/-- The projection kills the upper cells of the matching. -/
theorem cappedProjection_pair_eq_zero :
    ∀ j (x : CoarseCells j) (y : CellPair n m j),
      cappedProjection P Z κ ν j x (cellPairEquiv n m j (Sum.inr (Sum.inr y))) = 0 := by
  rintro (_ | _ | _ | _ | j)
  · exact fun _ y => y.elim
  · rintro (x | x) (⟨y, l⟩ | ⟨⟨i, j⟩, hy⟩) <;>
      simp [cappedProjection, cellPairEquiv, edgePairEquiv, productProjectionOne, tensorMatrix,
        polygonEdge,
        pantsEdgeEquiv, treeEdge]
    by_cases hj : j = 0 <;> simp [wedgeEdge, hj]
  · rintro (x | x) (⟨y, l⟩ | y | ⟨⟨i, j⟩, hy⟩) <;>
      simp [cappedProjection, cellPairEquiv, facePairEquiv, cappedProjectionTwo,
        productProjectionTwo,
        tensorMatrix, polygonEdge, pantsEdgeEquiv, treeEdge]
    by_cases hj : j = 0 <;> simp [wedgeEdge, hj]
  · rintro x (⟨y, l⟩ | y | y) <;>
      simp [cappedProjection, cellPairEquiv, ballPairEquiv, cappedProjectionThree]
  · exact fun x => x.elim

/-- The projection is unimodular on the coarse cells. -/
theorem det_cappedProjection_mul_self (hκ : ∀ i, κ (i, false) = 1) (hν : ∀ i, (ν i).det = 1)
    (j : ℕ) :
    (blockMatrix ((cappedProjection P Z κ ν j).submatrix id
        fun x => cellPairEquiv n m j (Sum.inl x))).det *
      (blockMatrix ((cappedProjection P Z κ ν j).submatrix id
        fun x => cellPairEquiv n m j (Sum.inl x))).det = 1 := by
  match j with
  | 0 =>
    refine det_blockMatrix_mul_self _ (fun _ => 0) 
      (fun y x hyx => absurd (Subsingleton.elim y x) hyx) ?_
    simp [cappedProjection, cellPairEquiv, nodePairEquiv, productProjectionZero, tensorMatrix,
      wedgeNode, polygonNode]
  | 1 =>
    refine det_blockMatrix_mul_self _ (fun _ => 0) ?_ ?_
    · rintro (⟨y, ⟨⟩⟩ | y) (⟨x, ⟨⟩⟩ | x) hyx hne'
      · fin_cases x <;> fin_cases y <;>
          simp [cappedProjection, cellPairEquiv, edgePairEquiv, productProjectionOne, tensorMatrix,
            wedgeEdge, pantsEdgeEquiv, loopColumn] at hne' hyx
      all_goals
        simp [cappedProjection, cellPairEquiv, edgePairEquiv, productProjectionOne] at hne' hyx
      exact absurd (Subsingleton.elim y x) hyx
    · rintro (⟨x, ⟨⟩⟩ | x)
      · fin_cases x <;>
          simp [cappedProjection, cellPairEquiv, edgePairEquiv, productProjectionOne, tensorMatrix,
            wedgeEdge, pantsEdgeEquiv, loopColumn, polygonNode]
      · simp [cappedProjection, cellPairEquiv, edgePairEquiv, productProjectionOne, tensorMatrix,
          wedgeNode, polygonEdge]
  | 2 =>
    refine det_blockMatrix_mul_self _ (Sum.elim (fun _ => 1) fun _ => 0) ?_ ?_
    · rintro (⟨y, ⟨⟩⟩ | y) (⟨x, ⟨⟩⟩ | x) hyx hne'
      · fin_cases x <;> fin_cases y <;>
          simp [cappedProjection, cellPairEquiv, facePairEquiv, cappedProjectionTwo, 
            productProjectionTwo, tensorMatrix, wedgeEdge, pantsEdgeEquiv, loopColumn] at hne' hyx
      · exact Nat.zero_lt_one
      all_goals
        simp [cappedProjection, cellPairEquiv, facePairEquiv, cappedProjectionTwo] at hne' hyx
      exact absurd hne'.1 hyx
    · rintro (⟨x, ⟨⟩⟩ | x)
      · fin_cases x <;>
          simp [cappedProjection, cellPairEquiv, facePairEquiv, cappedProjectionTwo, 
            productProjectionTwo, tensorMatrix, wedgeEdge, pantsEdgeEquiv, loopColumn, polygonEdge]
      · simp [cappedProjection, cellPairEquiv, facePairEquiv, cappedProjectionTwo, hκ]
  | 3 =>
    refine det_blockMatrix_mul_self _ (fun _ => 0) (fun y x hyx hne' => ?_) fun x => ?_
    · simp [cappedProjection, cellPairEquiv, ballPairEquiv, cappedProjectionThree, hyx] at hne'
    · simp [cappedProjection, cellPairEquiv, ballPairEquiv, cappedProjectionThree, hν]
  | _ + 4 => simp [Matrix.det_isEmpty]

/-- **The torsion of the capped cells.** -/
theorem IsCapping.acyclic_and_inv_abs_torsion (h : IsCapping P mid γ β k q c p)
    (hax : ∀ i, IsAxis (P i) (a i) (q i)) (hP : P 1 * P 0 * P 2 = 1)
    (hfix : ∀ v, P 0 *ᵥ v = v → P 1 *ᵥ v = v → v = 0) (hne : ∀ i, P i ^ c i ≠ 1) (hmid : mid ≠ 0)
    (hM : ∀ j, blockMatrix (cappedBoundary P mid γ β k j) *
      blockMatrix (cappedBoundary P mid γ β k (j + 1)) = 0)
    {N : ℕ → ℕ} (e : ∀ j, CappedCells n m j × Fin 3 ≃ Fin (N j)) :
    (Torsion.matrixComplex (fun j => blockMatrix (cappedBoundary P mid γ β k j)) hM).Acyclic ∧
      |Torsion.acyclicTorsion
          (Torsion.matrixComplex (fun j => blockMatrix (cappedBoundary P mid γ β k j)) hM)
          (Torsion.matrixBasis (fun j => blockMatrix (cappedBoundary P mid γ β k j)) hM e)|⁻¹ =
        ∏ i, (3 - (P i ^ c i).trace) / q i := by
  classical
  have hdet : ∀ i, (P i).det = 1 := fun i => (hax i).det_eq_one
  obtain ⟨d, Z, κ, ν, hσ, hκ, hν, hone, htwo⟩ := h.exists_projection hax hP hmid
  have hM₀ := differential_mul_differential hP (fun i => (hax i).pow_eq_one) c p d
  let φ : ∀ j, Matrix (CoarseCells j) (CappedCells n m j) (Matrix (Fin 3) (Fin 3) ℝ) :=
    cappedProjection P Z κ ν
  have hchain : ∀ j, φ j * cappedBoundary P mid γ β k j =
      coarseBoundary P q c p d j * φ (j + 1) := by
    rintro (_ | _ | _ | j)
    · exact productProjectionZero_mul_boundary hP
    · exact hone
    · exact htwo
    · exact Matrix.ext fun _ y => Empty.elim y
  let E : ∀ j, Chains j ⊕ (CellPair n m (j + 1) × Fin 3 ⊕ CellPair n m j × Fin 3) ≃
      CappedCells n m j × Fin 3 := fun j =>
    ((Equiv.sumCongr (coarseChains j).symm (Equiv.sumProdDistrib _ _ _).symm).trans
      (Equiv.sumProdDistrib _ _ _).symm).trans
      (Equiv.prodCongr (cellPairEquiv n m j) (Equiv.refl _))
  let Φ : ∀ j, Matrix (Chains j) (CappedCells n m j × Fin 3) ℝ := fun j =>
    (blockMatrix (φ j)).submatrix (coarseChains j).symm id
  have hΦ : ∀ j, Φ j * blockMatrix (cappedBoundary P mid γ β k j) =
      differential P q c p d j * Φ (j + 1) := by
    intro j
    calc Φ j * blockMatrix (cappedBoundary P mid γ β k j) =
        (blockMatrix (φ j * cappedBoundary P mid γ β k j)).submatrix (coarseChains j).symm id := by
          rw [blockMatrix_mul]
          rfl
      _ = _ := by
          rw [hchain, differential_eq_coarseBoundary, blockMatrix_mul]
          exact (Matrix.submatrix_mul_equiv (blockMatrix (coarseBoundary P q c p d j))
            (blockMatrix (φ (j + 1))) _ _ _).symm
  have : IsEmpty (CellPair n m 0 × Fin 3) := ⟨fun x => x.1.elim⟩
  have hblock : ∀ j, (Torsion.matchingBlock (ι := Chains) (τ := fun j => CellPair n m j × Fin 3)
      (fun j => blockMatrix (cappedBoundary P mid γ β k j)) E j).det *
      (Torsion.matchingBlock (ι := Chains) (τ := fun j => CellPair n m j × Fin 3)
      (fun j => blockMatrix (cappedBoundary P mid γ β k j)) E j).det = 1 := by
    rintro (_ | _ | _ | j)
    · exact det_nodeBlock_mul_self hmid
    · exact det_edgeBlock_mul_self hmid hdet γ
    · exact det_faceBlock_mul_self hmid hdet β k
    · simp [Matrix.det_isEmpty]
  have hcrit : ∀ j, ((Φ j).submatrix id fun x => E j (Sum.inl x)).det *
      ((Φ j).submatrix id fun x => E j (Sum.inl x)).det = 1 := by
    intro j
    have hK : ((Φ j).submatrix id fun x => E j (Sum.inl x)) =
        (blockMatrix ((φ j).submatrix id fun x => cellPairEquiv n m j (Sum.inl x))).submatrix
          (coarseChains j).symm (coarseChains j).symm := rfl
    rw [hK, Matrix.det_submatrix_equiv_self]
    exact det_cappedProjection_mul_self hκ hν j
  let e₀ : ∀ j, Chains j ≃ Fin (Fintype.card (Chains j)) := fun j => Fintype.equivFin _
  have hN : ∀ i, 3 < i → N i = 0 := by
    intro i hi
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 4 := ⟨i - 4, by omega⟩
    simpa using (Fintype.card_congr (e (l + 4))).symm
  have hN₀ : ∀ i, 3 < i → Fintype.card (Chains i) = 0 := by
    intro i hi
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 4 := ⟨i - 4, by omega⟩
    rfl
  have hcmp := Torsion.abs_acyclicTorsion_eq_of_matching (ι := Chains)
    (τ := fun j => CellPair n m j × Fin 3)
    (fun j => blockMatrix (cappedBoundary P mid γ β k j)) hM E hblock (differential P q c p d) hM₀
    Φ hΦ (fun j i x => by
      show φ j ((coarseChains j).symm i).1 (cellPairEquiv n m j (Sum.inr (Sum.inr x.1)))
        ((coarseChains j).symm i).2 x.2 = 0
      exact congrFun (congrFun (cappedProjection_pair_eq_zero j _ x.1) _) _) hcrit e₀ e 3 hN₀ hN
  have hval := SeifertTorsion.acyclic_and_inv_abs_torsion hax hP hfix c p d hσ hne hM₀ e₀
  exact ⟨hcmp.1.2 hval.1, by rw [hcmp.2 hval.1]; exact hval.2⟩

end Gauge.SeifertTorsion
