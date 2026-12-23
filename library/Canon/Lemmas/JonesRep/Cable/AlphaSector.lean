import Canon.Lemmas.JonesRep.Cable.CoarseGen

/-!
# The sector of dimension two of three cables of three strands at `r = 9`

For `r = 9` and cables of three strands, the coarse walks of three cables that end at the
vertex `2` are `(1, 4, 3, 2)` and `(1, 4, 5, 2)`. The first generator of the coarse face model is
diagonal on this sector; this file proves that the second one is not, so that the sector is
irreducible.

The argument uses the Temperley–Lieb matrices at the boundaries of the cables. They do not
preserve the cable space, but their compressions to the coarse vectors are intertwined by the
generators of the face model:

* `compress_fineTL_mul_gen`: the compression of the Temperley–Lieb matrix `m * (k + 1) + i`
  times `G_k * G_{k + 1}` is `G_k * G_{k + 1}` times the compression of the matrix `m * k + i`;
* `compress_fineTL_apply_eq_zero`: the compression of a Temperley–Lieb matrix has no entry
  between coarse walks that differ at a vertex other than the one at its time;
* `compress_fineTL_apply_ne_zero`: the compression of a Temperley–Lieb matrix at the boundary of
  two cables has a nonzero entry between two coarse walks as soon as two fine walks through
  them are joined by the matrix: all the terms of the entry are nonnegative.

For the sector above, the compression at the boundary of the first two cables is therefore
diagonal, the one at the boundary of the last two cables is not, and a diagonal product
`G_0 * G_1` cannot intertwine them:

* `gen_one_apply_ne_zero`: the second generator has no zero entry between the two walks of the
  sector;
* `eq_smul_one_of_commute_gen`: a matrix on the sector that commutes with the two generators is
  a scalar matrix, if the two diagonal entries of the first generator are different.
-/

namespace JonesRep.Cable

open Matrix

variable {r m n ℓ k : ℕ}

/-! ### Compressions of the Temperley–Lieb matrices -/

/-- The entries of the Temperley–Lieb matrices are nonnegative. -/
theorem tl_apply_nonneg {N : ℕ} (i : Fin (N - 1)) (p q : Path r N ℓ) : 0 ≤ tl r N ℓ i p q := by
  unfold tl
  split_ifs
  · exact div_nonneg (Real.sqrt_nonneg _) (weight_nonneg (q.vertex_lt (by omega)).le)
  · exact le_rfl

/-- The coordinates in the coarse vectors of the image of a vector under a crossing of two
cables: the transposed form of `cableBraid_mul_colMatrix`. -/
theorem transpose_colMatrix_mul_cableBraid (hk : k + 2 ≤ n) :
    (colMatrix (coarseVec r m n ℓ))ᵀ * cableBraid r m n ℓ k =
      Face.gen r (Adm r m) (lastBlock r m) n ℓ k * (colMatrix (coarseVec r m n ℓ))ᵀ := by
  have h := cableBraid_mul_colMatrix (r := r) (m := m) (ℓ := ℓ) hk
  have hC := star_mul_cableBraid r m n ℓ k
  have hG : Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
      star (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (gen_mem_unitaryGroup hk)
  have h1 : star (cableBraid r m n ℓ k) * colMatrix (coarseVec r m n ℓ) =
      colMatrix (coarseVec r m n ℓ) * star (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) := by
    calc star (cableBraid r m n ℓ k) * colMatrix (coarseVec r m n ℓ)
        = star (cableBraid r m n ℓ k) * (colMatrix (coarseVec r m n ℓ) *
            Face.gen r (Adm r m) (lastBlock r m) n ℓ k) *
              star (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hG, Matrix.mul_one]
      _ = star (cableBraid r m n ℓ k) * cableBraid r m n ℓ k * colMatrix (coarseVec r m n ℓ) *
            star (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) := by
          rw [← h]
          simp only [Matrix.mul_assoc]
      _ = colMatrix (coarseVec r m n ℓ) * star (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) := by
          rw [hC, Matrix.one_mul]
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, conjTranspose_colMatrix] at h2
  exact h2

/-- The compressions of the Temperley–Lieb matrices among the strands of the cables `k` and
`k + 1`, also the one at their common boundary, are carried `m` places further by the product
of the generators `k` and `k + 1` of the coarse face model. -/
theorem compress_fineTL_mul_gen {i : ℕ} (hk : k + 3 ≤ n) (hi : i + 1 < m + m) :
    compress (coarseVec r m n ℓ) (fineTL r (m * n) ℓ (m * (k + 1) + i)) *
        (Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
          Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1)) =
      Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
          Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1) *
        compress (coarseVec r m n ℓ) (fineTL r (m * n) ℓ (m * k + i)) := by
  have h0 := cableBraid_mul_colMatrix (r := r) (m := m) (ℓ := ℓ) (n := n) (k := k) (by omega)
  have h1 := cableBraid_mul_colMatrix (r := r) (m := m) (ℓ := ℓ) (n := n) (k := k + 1) (by omega)
  have t0 := transpose_colMatrix_mul_cableBraid (r := r) (m := m) (ℓ := ℓ) (n := n) (k := k)
    (by omega)
  have t1 := transpose_colMatrix_mul_cableBraid (r := r) (m := m) (ℓ := ℓ) (n := n) (k := k + 1)
    (by omega)
  have hE := fineTL_mul_cableBraid_mul_cableBraid (r := r) (ℓ := ℓ) hk hi
  unfold compress
  calc (colMatrix (coarseVec r m n ℓ))ᵀ * fineTL r (m * n) ℓ (m * (k + 1) + i) *
          colMatrix (coarseVec r m n ℓ) *
        (Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
          Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1))
      = (colMatrix (coarseVec r m n ℓ))ᵀ * fineTL r (m * n) ℓ (m * (k + 1) + i) *
          (colMatrix (coarseVec r m n ℓ) * Face.gen r (Adm r m) (lastBlock r m) n ℓ k) *
            Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1) := by
        simp only [Matrix.mul_assoc]
    _ = (colMatrix (coarseVec r m n ℓ))ᵀ * fineTL r (m * n) ℓ (m * (k + 1) + i) *
          cableBraid r m n ℓ k *
            (colMatrix (coarseVec r m n ℓ) * Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1)) := by
        rw [← h0]
        simp only [Matrix.mul_assoc]
    _ = (colMatrix (coarseVec r m n ℓ))ᵀ *
          (fineTL r (m * n) ℓ (m * (k + 1) + i) *
            (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1))) *
              colMatrix (coarseVec r m n ℓ) := by
        rw [← h1]
        simp only [Matrix.mul_assoc]
    _ = (colMatrix (coarseVec r m n ℓ))ᵀ * cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) *
          fineTL r (m * n) ℓ (m * k + i) * colMatrix (coarseVec r m n ℓ) := by
        rw [hE]
        simp only [Matrix.mul_assoc]
    _ = Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
          ((colMatrix (coarseVec r m n ℓ))ᵀ * cableBraid r m n ℓ (k + 1)) *
            fineTL r (m * n) ℓ (m * k + i) * colMatrix (coarseVec r m n ℓ) := by
        rw [t0]
        simp only [Matrix.mul_assoc]
    _ = Face.gen r (Adm r m) (lastBlock r m) n ℓ k *
          Face.gen r (Adm r m) (lastBlock r m) n ℓ (k + 1) *
        ((colMatrix (coarseVec r m n ℓ))ᵀ * fineTL r (m * n) ℓ (m * k + i) *
          colMatrix (coarseVec r m n ℓ)) := by
        rw [t1]
        simp only [Matrix.mul_assoc]

/-- The entries of the compression of a Temperley–Lieb matrix to the coarse vectors are real:
they are sums over pairs of walks of products of real numbers. -/
theorem compress_fineTL_apply {i : ℕ} (hi : i < m * n - 1) (c c' : CPath r m n ℓ) :
    compress (coarseVec r m n ℓ) (fineTL r (m * n) ℓ i) c c' =
      ((∑ x, ∑ y, coarseVec r m n ℓ c x * tl r (m * n) ℓ ⟨i, hi⟩ x y *
        coarseVec r m n ℓ c' y : ℝ) : ℂ) := by
  rw [compress_apply, fineTL_of_lt hi]
  push_cast
  rfl

/-- The compression of a Temperley–Lieb matrix has no entry between two coarse walks that
differ at a vertex other than the one at the time of the matrix. -/
theorem compress_fineTL_apply_eq_zero {i j : ℕ} {c c' : CPath r m n ℓ} (hj : j ≤ n)
    (hij : m * j ≠ i + 1) (h : c.vertex j ≠ c'.vertex j) :
    compress (coarseVec r m n ℓ) (fineTL r (m * n) ℓ i) c c' = 0 := by
  by_cases hi : i < m * n - 1
  · rw [compress_fineTL_apply hi]
    norm_cast
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hag : ∀ t : Fin (m * n + 1), (t : ℕ) ≠ (⟨i, hi⟩ : Fin (m * n - 1)) + 1 → x.1 t = y.1 t
    · by_cases hx : Through c x
      · by_cases hy : Through c' y
        · exact absurd (by rw [← hx j hj, ← hy j hj]; exact Path.vertex_eq_of_agree hag hij) h
        · simp [coarseVec, hy]
      · simp [coarseVec, hx]
    · rw [tl_eq_zero_of_not_agree _ x y hag]
      simp
  · rw [compress_apply, fineTL_of_le (by omega)]
    simp

/-- The compression of a Temperley–Lieb matrix at the boundary of two cables has a nonzero
entry between two coarse walks `c` and `c'` as soon as the matrix has an entry between a walk
through `c` and a walk through `c'`: all the terms of the entry of the compression are
nonnegative, because the two walks of a term visit the same vertices inside the cables. -/
theorem compress_fineTL_apply_ne_zero {i : ℕ} {c c' : CPath r m n ℓ} (hi : i + 2 ≤ m * n)
    (hmod : (i + 1) % m = 0) {x y : Path r (m * n) ℓ} (hx : Through c x) (hy : Through c' y)
    (hag : ∀ t : Fin (m * n + 1), (t : ℕ) ≠ i + 1 → x.1 t = y.1 t)
    (hflat : y.vertex i = y.vertex (i + 2)) :
    compress (coarseVec r m n ℓ) (fineTL r (m * n) ℓ i) c c' ≠ 0 := by
  have hi' : i < m * n - 1 := by omega
  rw [compress_fineTL_apply hi']
  norm_cast
  refine ne_of_gt ?_
  -- the two walks of a term have the same product of factors
  have hprod : ∀ x' y' : Path r (m * n) ℓ,
      (∀ t : Fin (m * n + 1), (t : ℕ) ≠ i + 1 → x'.1 t = y'.1 t) →
      ∏ t ∈ interior m n, etaFactor r (x'.vertex t) =
        ∏ t ∈ interior m n, etaFactor r (y'.vertex t) := by
    intro x' y' hag'
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [mem_interior] at ht
    rw [Path.vertex_eq_of_agree hag' (fun e => ht.2.2 (by rw [e]; exact hmod))]
  have hterm : ∀ x' y' : Path r (m * n) ℓ,
      0 ≤ coarseVec r m n ℓ c x' * tl r (m * n) ℓ ⟨i, hi'⟩ x' y' * coarseVec r m n ℓ c' y' := by
    intro x' y'
    by_cases hag' : ∀ t : Fin (m * n + 1), (t : ℕ) ≠ i + 1 → x'.1 t = y'.1 t
    · by_cases hx' : Through c x'
      · by_cases hy' : Through c' y'
        · unfold coarseVec
          rw [if_pos hx', if_pos hy', hprod x' y' hag', mul_right_comm, div_mul_div_comm]
          exact mul_nonneg (div_nonneg (mul_self_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (tl_apply_nonneg _ _ _)
        · simp [coarseVec, hy']
      · simp [coarseVec, hx']
    · rw [tl_eq_zero_of_not_agree _ x' y' hag']
      simp
  refine Finset.sum_pos' (fun x' _ => Finset.sum_nonneg fun y' _ => hterm x' y')
    ⟨x, Finset.mem_univ x, Finset.sum_pos' (fun y' _ => hterm x y') ⟨y, Finset.mem_univ y, ?_⟩⟩
  have hP : ∏ t ∈ interior m n, etaFactor r (y.vertex t) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    rw [mem_interior] at ht
    exact etaFactor_ne_zero (y.vertex_ne_zero (by omega)) (y.vertex_lt (by omega))
  have htl : 0 < tl r (m * n) ℓ ⟨i, hi'⟩ x y := by
    unfold tl
    rw [if_pos ⟨hag, hflat⟩]
    exact div_pos (Real.sqrt_pos.2 (mul_pos (x.weight_vertex_pos (by omega))
      (y.weight_vertex_pos (by omega)))) (y.weight_vertex_pos (by omega))
  unfold coarseVec
  rw [if_pos hx, if_pos hy, hprod x y hag, mul_right_comm, div_mul_div_comm]
  exact mul_pos (div_pos (mul_self_pos.2 hP)
    (mul_pos (Real.sqrt_pos.2 c.normSq_pos) (Real.sqrt_pos.2 c'.normSq_pos))) htl

/-! ### The sector `2` of three cables of three strands at `r = 9` -/

/-- A coarse walk of three cables of three strands to the vertex `2`, at `r = 9`, passes
through `4`, and then through `3` or `5`. -/
theorem CPath.vertex_nine_three (c : CPath 9 3 3 2) :
    c.vertex 1 = 4 ∧ (c.vertex 2 = 3 ∨ c.vertex 2 = 5) := by
  have h0 : Adm 9 3 (c.vertex 0) (c.vertex 1) := c.adm (j := 0) (by omega)
  have h1 : Adm 9 3 (c.vertex 1) (c.vertex 2) := c.adm (j := 1) (by omega)
  have h2 : Adm 9 3 (c.vertex 2) (c.vertex 3) := c.adm (j := 2) (by omega)
  rw [c.vertex_zero] at h0
  rw [c.vertex_last] at h2
  obtain ⟨-, -, -, -, a5, a6, -⟩ := h0
  obtain ⟨-, -, b3, -, -, -, -⟩ := h1
  obtain ⟨-, -, -, c4, -, c6, -⟩ := h2
  have e1 : c.vertex 1 = 4 := by omega
  refine ⟨e1, ?_⟩
  rw [e1] at b3
  omega

/-- Such a coarse walk is determined by its vertex after two cables. -/
theorem CPath.eq_of_vertex_two {c c' : CPath 9 3 3 2} (h : c.vertex 2 = c'.vertex 2) : c = c' :=
  CPath.ext_vertex fun j hj => by
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · rw [c.vertex_zero, c'.vertex_zero]
    · rw [c.vertex_nine_three.1, c'.vertex_nine_three.1]
    · exact h
    · rw [c.vertex_last, c'.vertex_last]

/-- The sector has two coarse walks. -/
theorem CPath.eq_or_eq_of_ne {c c' : CPath 9 3 3 2} (h : c ≠ c') (q : CPath 9 3 3 2) :
    q = c ∨ q = c' := by
  have hc := c.vertex_nine_three.2
  have hc' := c'.vertex_nine_three.2
  have hq := q.vertex_nine_three.2
  have hne : c.vertex 2 ≠ c'.vertex 2 := fun e => h (CPath.eq_of_vertex_two e)
  by_cases e : q.vertex 2 = c.vertex 2
  · exact Or.inl (CPath.eq_of_vertex_two e)
  · exact Or.inr (CPath.eq_of_vertex_two (by omega))

/-- The coarse walk `1, 4, 3, 2`. -/
def alphaLow : CPath 9 3 3 2 :=
  ⟨![1, 4, 3, 2], by decide⟩

/-- The coarse walk `1, 4, 5, 2`. -/
def alphaHigh : CPath 9 3 3 2 :=
  ⟨![1, 4, 5, 2], by decide⟩

/-- The coarse walk `alphaLow` is at the vertex `3` after two cables. -/
theorem vertex_alphaLow : alphaLow.vertex 2 = 3 := by decide

/-- The coarse walk `alphaHigh` is at the vertex `5` after two cables. -/
theorem vertex_alphaHigh : alphaHigh.vertex 2 = 5 := by decide

/-- The walk `1, 2, 3, 4, 3, 4, 3, 4, 3, 2` through the coarse walk `1, 4, 3, 2`. -/
def fineLow : Path 9 (3 * 3) 2 :=
  ⟨![1, 2, 3, 4, 3, 4, 3, 4, 3, 2], by decide⟩

/-- The walk `1, 2, 3, 4, 3, 4, 5, 4, 3, 2` through the coarse walk `1, 4, 5, 2`. -/
def fineHigh : Path 9 (3 * 3) 2 :=
  ⟨![1, 2, 3, 4, 3, 4, 5, 4, 3, 2], by decide⟩

/-- The walk `fineLow` passes through the vertices of every coarse walk in `CPath 9 3 3 2` whose
vertex after two cables is `3`. -/
theorem through_fineLow {c : CPath 9 3 3 2} (h : c.vertex 2 = 3) : Through c fineLow := by
  intro j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · rw [c.vertex_zero]
    decide
  · rw [c.vertex_nine_three.1]
    decide
  · rw [h]
    decide
  · rw [c.vertex_last]
    decide

/-- The walk `fineHigh` passes through the vertices of every coarse walk in `CPath 9 3 3 2` whose
vertex after two cables is `5`. -/
theorem through_fineHigh {c : CPath 9 3 3 2} (h : c.vertex 2 = 5) : Through c fineHigh := by
  intro j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · rw [c.vertex_zero]
    decide
  · rw [c.vertex_nine_three.1]
    decide
  · rw [h]
    decide
  · rw [c.vertex_last]
    decide

/-- The compression of the Temperley–Lieb matrix at the boundary of the first two cables is
diagonal. -/
theorem compress_fineTL_two_apply_of_ne {c c' : CPath 9 3 3 2} (h : c ≠ c') :
    compress (coarseVec 9 3 3 2) (fineTL 9 (3 * 3) 2 2) c c' = 0 :=
  compress_fineTL_apply_eq_zero (j := 2) (by omega) (by omega)
    fun e => h (CPath.eq_of_vertex_two e)

/-- The compression of the Temperley–Lieb matrix at the boundary of the last two cables is not
diagonal. -/
theorem compress_fineTL_five_apply_ne_zero {c c' : CPath 9 3 3 2} (h : c ≠ c') :
    compress (coarseVec 9 3 3 2) (fineTL 9 (3 * 3) 2 5) c c' ≠ 0 := by
  have hc := c.vertex_nine_three.2
  have hc' := c'.vertex_nine_three.2
  have hne : c.vertex 2 ≠ c'.vertex 2 := fun e => h (CPath.eq_of_vertex_two e)
  rcases hc with hc | hc
  · exact compress_fineTL_apply_ne_zero (by omega) (by omega) (through_fineLow hc)
      (through_fineHigh (by omega)) (by decide) (by decide)
  · exact compress_fineTL_apply_ne_zero (by omega) (by omega) (through_fineHigh hc)
      (through_fineLow (by omega)) (by decide) (by decide)

/-! ### The generators on the sector -/

/-- The first generator of a face model on the graph `Adm 9 3` is diagonal on the sector. -/
theorem gen_zero_apply_of_ne (B : ℕ → ℕ → ℕ → ℕ → ℂ) {c c' : CPath 9 3 3 2} (h : c ≠ c') :
    Face.gen 9 (Adm 9 3) B 3 2 0 c c' = 0 := by
  rw [Face.gen_apply, if_neg]
  intro hag
  exact h (CPath.eq_of_vertex_two
    ((CPath.agree_iff c c' (0 + 1)).1 hag 2 (by omega) (by omega)))

/-- The diagonal entries of the first generator on the sector. -/
theorem gen_zero_apply_self (B : ℕ → ℕ → ℕ → ℕ → ℂ) (c : CPath 9 3 3 2) :
    Face.gen 9 (Adm 9 3) B 3 2 0 c c = B 1 (c.vertex 2) 4 4 := by
  rw [Face.gen_apply, if_pos fun _ _ => rfl]
  show B (c.vertex 0) (c.vertex 2) (c.vertex 1) (c.vertex 1) = _
  rw [c.vertex_zero, c.vertex_nine_three.1]

/-- A unitary matrix has no zero column. -/
theorem exists_apply_ne_zero_of_mem_unitaryGroup {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (c : N) : ∃ q, U q c ≠ 0 := by
  by_contra h
  have h' : ∀ q, U q c = 0 := fun q => by_contra fun hq => h ⟨q, hq⟩
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU) c) c
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    Finset.sum_eq_zero fun q _ => by rw [h' q, mul_zero]] at h1
  exact zero_ne_one h1

/-- The second generator of the coarse face model has no zero entry off the diagonal on the
sector: otherwise the vector of a coarse walk would be an eigenvector of the product of the two
generators, which carries the compression of the Temperley–Lieb matrix at the first boundary of
the cables, a diagonal matrix, to the compression at the second boundary, which is not
diagonal. -/
theorem gen_one_apply_ne_zero {c c' : CPath 9 3 3 2} (h : c' ≠ c) :
    Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 1 c' c ≠ 0 := by
  intro h0
  have hrel : compress (coarseVec 9 3 3 2) (fineTL 9 (3 * 3) 2 5) *
        (Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 0 *
          Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 1) =
      Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 0 * Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 1 *
        compress (coarseVec 9 3 3 2) (fineTL 9 (3 * 3) 2 2) :=
    compress_fineTL_mul_gen (r := 9) (m := 3) (n := 3) (ℓ := 2) (k := 0) (i := 2) (by omega)
      (by omega)
  -- the column `c` of the product of the generators is supported at `c`
  have hY : ∀ q, q ≠ c → (Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 0 *
      Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 1) q c = 0 := by
    intro q hq
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : q = p
    · subst hp
      have hqc : q = c' := (CPath.eq_or_eq_of_ne h.symm q).resolve_left hq
      rw [hqc, h0, mul_zero]
    · rw [gen_zero_apply_of_ne _ hp, zero_mul]
  have hentry := congrFun (congrFun hrel c') c
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single c (fun q _ hq => by rw [hY q hq, mul_zero])
      (fun hc => absurd (Finset.mem_univ c) hc),
    Finset.sum_eq_single c (fun q _ hq => by rw [compress_fineTL_two_apply_of_ne hq, mul_zero])
      (fun hc => absurd (Finset.mem_univ c) hc), hY c' h, zero_mul] at hentry
  have hYc := (mul_eq_zero.1 hentry).resolve_left (compress_fineTL_five_apply_ne_zero h)
  obtain ⟨q, hq⟩ := exists_apply_ne_zero_of_mem_unitaryGroup
    (mul_mem (gen_mem_unitaryGroup (r := 9) (m := 3) (n := 3) (ℓ := 2) (k := 0) (by omega))
      (gen_mem_unitaryGroup (r := 9) (m := 3) (n := 3) (ℓ := 2) (k := 1) (by omega))) c
  by_cases hqc : q = c
  · rw [hqc] at hq
    exact hq hYc
  · exact hq (hY q hqc)

/-- The sector is irreducible: a matrix that commutes with the two generators of the coarse
face model is a scalar matrix, if the two diagonal entries of the first generator, the scalars
by which the crossing of two cables acts on the cable spaces of two cables to the vertices `3`
and `5`, are different. -/
theorem eq_smul_one_of_commute_gen (hne : lastBlock 9 3 1 3 4 4 ≠ lastBlock 9 3 1 5 4 4)
    {X : Matrix (CPath 9 3 3 2) (CPath 9 3 3 2) ℂ}
    (h0 : X * Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 0 =
      Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 0 * X)
    (h1 : X * Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 1 =
      Face.gen 9 (Adm 9 3) (lastBlock 9 3) 3 2 1 * X) :
    ∃ a : ℂ, X = a • (1 : Matrix (CPath 9 3 3 2) (CPath 9 3 3 2) ℂ) := by
  have hdiag : ∀ p q : CPath 9 3 3 2, p ≠ q → X p q = 0 := by
    intro p q hpq
    have e := congrFun (congrFun h0 p) q
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single q (fun s _ hs => by rw [gen_zero_apply_of_ne _ hs, mul_zero])
        (fun hc => absurd (Finset.mem_univ q) hc),
      Finset.sum_eq_single p (fun s _ hs => by rw [gen_zero_apply_of_ne _ (Ne.symm hs), zero_mul])
        (fun hc => absurd (Finset.mem_univ p) hc),
      gen_zero_apply_self, gen_zero_apply_self] at e
    have hB : lastBlock 9 3 1 (q.vertex 2) 4 4 ≠ lastBlock 9 3 1 (p.vertex 2) 4 4 := by
      rcases p.vertex_nine_three.2 with hp | hp <;> rcases q.vertex_nine_three.2 with hq | hq
      · exact absurd (CPath.eq_of_vertex_two (hp.trans hq.symm)) hpq
      · rw [hp, hq]
        exact hne.symm
      · rw [hp, hq]
        exact hne
      · exact absurd (CPath.eq_of_vertex_two (hp.trans hq.symm)) hpq
    by_contra hX
    exact hB (mul_left_cancel₀ hX (by rw [e, mul_comm]))
  refine ⟨X alphaLow alphaLow, ?_⟩
  ext p q
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl, mul_one]
    by_cases hp : p = alphaLow
    · rw [hp]
    · have e := congrFun (congrFun h1 p) alphaLow
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single p (fun s _ hs => by rw [hdiag p s (Ne.symm hs), zero_mul])
          (fun hc => absurd (Finset.mem_univ p) hc),
        Finset.sum_eq_single alphaLow (fun s _ hs => by rw [hdiag s alphaLow hs, mul_zero])
          (fun hc => absurd (Finset.mem_univ alphaLow) hc)] at e
      exact mul_right_cancel₀ (gen_one_apply_ne_zero hp) (by rw [e, mul_comm])
  · rw [if_neg hpq, mul_zero]
    exact hdiag p q hpq

end JonesRep.Cable
