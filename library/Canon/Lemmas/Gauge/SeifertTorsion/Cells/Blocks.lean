/-
The blocks of the boundaries between matched cells of the capped pants times a polygon.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Pairs
import Canon.Lemmas.Torsion.Matching

/-!
# The matched blocks are unimodular

Each block of the boundary between matched cells is triangular for a rank, with invertible
coefficients on the diagonal, whatever the meridians and the bands are.

* `Gauge.SeifertTorsion.blockMatrix`: a matrix of blocks as a matrix.
* `Gauge.SeifertTorsion.det_nodeBlock_mul_self`, `Gauge.SeifertTorsion.det_edgeBlock_mul_self`,
  `Gauge.SeifertTorsion.det_faceBlock_mul_self`: the three blocks.
-/

open Matrix

set_option synthInstance.maxSize 512

namespace Gauge.SeifertTorsion

/-- A matrix of blocks of size `3` as a matrix. -/
def blockMatrix {α β : Type*} (F : Matrix α β (Matrix (Fin 3) (Fin 3) ℝ)) :
    Matrix (α × Fin 3) (β × Fin 3) ℝ :=
  of fun x y => F x.1 y.1 x.2 y.2

/-- A matrix of blocks that is triangular for a rank, with diagonal blocks of determinant of
square `1`, has determinant of square `1`. -/
theorem det_blockMatrix_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (F : Matrix α α (Matrix (Fin 3) (Fin 3) ℝ)) (r : α → ℕ)
    (h : ∀ y x, y ≠ x → F y x ≠ 0 → r x < r y) (hd : ∀ x, (F x x).det * (F x x).det = 1) :
    (blockMatrix F).det * (blockMatrix F).det = 1 := by
  classical
  let ε : α → α → ℝ := fun y x => if F y x = 0 then 0 else 1
  have hne : ∀ x, F x x ≠ 0 := fun x h0 => by
    simpa [h0] using hd x
  have hF : blockMatrix F = of fun a c : α × Fin 3 => ε a.1 c.1 * F a.1 c.1 a.2 c.2 := by
    ext a c
    by_cases h0 : F a.1 c.1 = 0 <;> simp [blockMatrix, ε, h0]
  rw [hF]
  refine Torsion.det_twisted_mul_self_eq_one ε F r (fun y x hyx hε => h y x hyx fun h0 => ?_)
    (fun x => by simp [ε, hne x]) hd
  simp [ε, h0] at hε

variable {n m : ℕ} {mid : Fin (n + 1)} {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}

/-- The rank of a node in the tree: it grows towards the root. -/
def treeRank (x : PantsNode n) : ℕ :=
  (2 - x.1) * (n + 2) + if x.2 = 0 then n + 1 else x.2

/-- The rank of a node is bounded. -/
theorem treeRank_lt (x : PantsNode n) : treeRank x < 3 * (n + 2) := by
  obtain ⟨i, j⟩ := x
  have h1 := j.isLt
  simp only [treeRank]
  fin_cases i <;> split_ifs <;> simp <;> omega

/-- A tree edge starts at its node. -/
theorem pantsEdgeBoundary_treeEdge_self (hmid : mid ≠ 0) (x : TreeNode n) :
    pantsEdgeBoundary P mid x.1 (treeEdge x.1) = -1 := by
  obtain ⟨⟨i, j⟩, hx⟩ := x
  have h1 : (1 : Fin (n + 1)) ≠ 0 := fun h => hmid <| by
    have hn : n = 0 := by simpa [Fin.ext_iff, Nat.one_mod_eq_zero_iff] using h
    subst hn
    exact Fin.ext (by omega)
  by_cases h : j = 0
  · subst h
    have hi : i ≠ 0 := fun e => hx (by rw [e])
    simp [treeEdge, pantsEdgeBoundary, Ne.symm hmid]
  · simp [treeEdge, pantsEdgeBoundary, h, h1]

/-- A tree edge ends closer to the root. -/
theorem treeRank_lt_of_boundary {x y : TreeNode n} (hyx : y ≠ x)
    (h : pantsEdgeBoundary P mid y.1 (treeEdge x.1) ≠ 0) (hmid : mid ≠ 0) :
    treeRank x.1 < treeRank y.1 := by
  obtain ⟨⟨i, j⟩, hx⟩ := x
  obtain ⟨⟨k, l⟩, hy⟩ := y
  have hne : (k, l) ≠ (i, j) := fun e => hyx (Subtype.ext e)
  by_cases hj : j = 0
  · subst hj
    simp [treeEdge, pantsEdgeBoundary, hne] at h
    obtain ⟨rfl, rfl⟩ := h
    have hi : i ≠ 0 := fun e => hx (by rw [e])
    have h0 : (0 : ℕ) < l := Nat.pos_of_ne_zero fun e => hmid (Fin.ext e)
    simp only [treeRank, hmid, if_false]
    fin_cases i
    · exact absurd rfl hi
    all_goals (simp; try omega)
  · simp [treeEdge, pantsEdgeBoundary, hj, hne] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [treeRank, hj, if_false]
    have h2 := j.isLt
    rcases eq_or_ne j (Fin.last n) with rfl | hlast
    · simp [Fin.last_add_one]
    · have h1 : (j + 1).val = j.val + 1 := by rw [Fin.val_add_one, if_neg hlast]
      have h3 : j + 1 ≠ 0 := fun e => by rw [e] at h1; simp at h1
      simp [h3, h1]

/-- The edges of the polygon in the matching. -/
theorem polygonBoundary_succ_castSucc (k' k : Fin m) :
    polygonBoundary m k'.succ k.castSucc =
      (if k' = k then 1 else 0) - if k'.val + 1 = k.val then 1 else 0 := by
  simp [polygonBoundary, Fin.ext_iff, Fin.val_add_one]
  have := k.isLt
  grind

/-- The block from the edges to the nodes. -/
def nodeBlock (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1)) (m : ℕ) :
    Matrix (NodePair n m) (NodePair n m) (Matrix (Fin 3) (Fin 3) ℝ) :=
  (productBoundaryOne P mid m).submatrix (fun a => nodePairEquiv (Sum.inr (Sum.inl a)))
    fun b => edgePairEquiv (Sum.inr (Sum.inr b))

/-- The block from the edges to the nodes is unimodular. -/
theorem det_nodeBlock_mul_self (hmid : mid ≠ 0) :
    (blockMatrix (nodeBlock P mid m)).det * (blockMatrix (nodeBlock P mid m)).det = 1 := by
  refine det_blockMatrix_mul_self _ (Sum.elim (fun x => m - x.2.val)
    fun y => m + 1 + treeRank y.1) ?_ ?_
  · rintro (⟨y, k'⟩ | y) (⟨x, k⟩ | x) hne h <;>
      simp [nodeBlock, nodePairEquiv, edgePairEquiv, productBoundaryOne, tensorMatrix,
        pantsEdgeEquiv] at h ⊢
    · have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      rw [polygonBoundary_succ_castSucc] at h1
      have hyx : y = x := by simpa [Matrix.one_apply] using h2
      have hk : k' ≠ k := fun e => hne (by rw [hyx, e])
      simp [hk] at h1
      have := k.isLt
      omega
    · omega
    · exact treeRank_lt_of_boundary (fun e => hne (by rw [e])) h hmid
  · rintro (⟨x, k⟩ | x)
    · simp [nodeBlock, nodePairEquiv, edgePairEquiv, productBoundaryOne, tensorMatrix,
        polygonBoundary_succ_castSucc]
    · simp [nodeBlock, nodePairEquiv, edgePairEquiv, productBoundaryOne, tensorMatrix,
        pantsEdgeEquiv, pantsEdgeBoundary_treeEdge_self hmid, det_neg]
      norm_num

/-- The block from the faces to the edges. -/
def edgeBlock (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1))
    (γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) :
    Matrix (EdgePair n m) (EdgePair n m) (Matrix (Fin 3) (Fin 3) ℝ) :=
  (cappedTwo P mid γ).submatrix (fun a => edgePairEquiv (Sum.inr (Sum.inl a)))
    fun b => facePairEquiv (Sum.inr (Sum.inr b))

/-- The block from the faces to the edges is unimodular. -/
theorem det_edgeBlock_mul_self (hmid : mid ≠ 0) (hdet : ∀ i, (P i).det = 1)
    (γ : Matrix (ProductEdge n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) :
    (blockMatrix (edgeBlock P mid γ)).det * (blockMatrix (edgeBlock P mid γ)).det = 1 := by
  refine det_blockMatrix_mul_self _ (Sum.elim (fun x => 3 * (n + 2) + 1 + (m - x.2.val))
    (Sum.elim (fun b => 3 * (n + 2) + m + 2 + cond b 1 0) fun y => treeRank y.1)) ?_ ?_
  · rintro (⟨y, k'⟩ | b' | y) (⟨x, k⟩ | b | x) hne h <;>
      simp [edgeBlock, edgePairEquiv, facePairEquiv, cappedTwo, productBoundaryTwo, tensorMatrix,
        pantsEdgeEquiv, Matrix.one_apply] at h ⊢
    · obtain ⟨hyx, h1⟩ := h
      rw [polygonBoundary_succ_castSucc] at h1
      have hk : k' ≠ k := fun e => hne (by rw [hyx, e])
      simp [hk] at h1
      have := k.isLt
      omega
    · have := treeRank_lt x.1
      omega
    · omega
    · cases b <;> cases b' <;>
        simp [closingEdge, pantsFaceBoundary, hmid] at h hne ⊢
    · exact absurd (pantsEdgeEquiv.injective (a₁ := Sum.inr (Sum.inl b'))
        (a₂ := Sum.inr (Sum.inr x)) h.1) (by simp)
    · exact absurd h.1.symm (Fin.castSucc_lt_last k).ne
    · exact treeRank_lt_of_boundary (fun e => hne (by rw [e])) h hmid
  · rintro (⟨x, k⟩ | b | x)
    · simp [edgeBlock, edgePairEquiv, facePairEquiv, cappedTwo, productBoundaryTwo, tensorMatrix,
        polygonBoundary_succ_castSucc, det_neg]
      norm_num
    · cases b <;> simp [edgeBlock, edgePairEquiv, facePairEquiv, cappedTwo, productBoundaryTwo,
        tensorMatrix, pantsEdgeEquiv, closingEdge, pantsFaceBoundary, hmid,
        arcPrefix, hdet]
    · simp [edgeBlock, edgePairEquiv, facePairEquiv, cappedTwo, productBoundaryTwo, tensorMatrix,
        pantsEdgeEquiv, pantsEdgeBoundary_treeEdge_self hmid, det_neg]
      norm_num

/-- The block from the cells of dimension `3` to the faces. -/
def faceBlock (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (mid : Fin (n + 1))
    (β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) (k : Fin 3 → Fin 4 → ℕ) :
    Matrix (FacePair m) (FacePair m) (Matrix (Fin 3) (Fin 3) ℝ) :=
  (cappedThree P mid β k).submatrix (fun a => facePairEquiv (Sum.inr (Sum.inl a)))
    fun b => ballPairEquiv (Sum.inr (Sum.inr b))

/-- The block from the cells of dimension `3` to the faces is unimodular. -/
theorem det_faceBlock_mul_self (hmid : mid ≠ 0) (hdet : ∀ i, (P i).det = 1)
    (β : Matrix (ProductFace n m) Cap (Matrix (Fin 3) (Fin 3) ℝ)) (e : Fin 3 → Fin 4 → ℕ) :
    (blockMatrix (faceBlock P mid β e)).det * (blockMatrix (faceBlock P mid β e)).det = 1 := by
  refine det_blockMatrix_mul_self _ (Sum.elim (fun x => m + 3 - x.2.val)
    (Sum.elim (fun b => 1 + cond b 1 0) fun _ => 0)) ?_ ?_
  · rintro (⟨y, k'⟩ | b' | i') (⟨x, k⟩ | b | i) hne h <;>
      simp [faceBlock, facePairEquiv, ballPairEquiv, cappedThree, productBoundaryThree,
        tensorMatrix, pantsEdgeEquiv, ballBoundary, Matrix.one_apply] at h ⊢
    · obtain ⟨hyx, h1⟩ := h
      rw [polygonBoundary_succ_castSucc] at h1
      have hk : k' ≠ k := fun e => hne (by rw [hyx, e])
      simp [hk] at h1
      have := k.isLt
      omega
    · have := k'.isLt
      cases b <;> simp <;> omega
    · have := k'.isLt
      omega
    · exact absurd h.1.symm (Fin.castSucc_lt_last k).ne
    · cases b <;> cases b' <;>
        simp [closingEdge, pantsFaceBoundary, hmid] at h hne ⊢
    · exact hne (by rw [h.1])
  · rintro (⟨x, k⟩ | b | i)
    · simp [faceBlock, facePairEquiv, ballPairEquiv, cappedThree, productBoundaryThree,
        tensorMatrix, polygonBoundary_succ_castSucc]
    · cases b <;> simp [faceBlock, facePairEquiv, ballPairEquiv, cappedThree,
        productBoundaryThree, tensorMatrix, pantsEdgeEquiv, closingEdge, pantsFaceBoundary,
        hmid, arcPrefix, hdet]
    · simp [faceBlock, facePairEquiv, ballPairEquiv, cappedThree, ballBoundary, hdet]

end Gauge.SeifertTorsion
