/-
The complex of a triangulation reduced along a spanning tree and a spanning cotree.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Lemmas.Gauge.SplittingTorsion.Elimination
import Canon.Lemmas.Gauge.SplittingTorsion.FourTermDuality
import Canon.Lemmas.Gauge.SplittingTorsion.FourTermExpansion
import Canon.Lemmas.Torsion.ExpansionMatrix

/-!
# Reduction of a local system along trees

A rooted tree is given by its root `v₀`, a map `par` to parents and a rank that decreases along
it.  For a matrix with one row of blocks for each edge `(v, par v)`, supported in the two columns
of blocks of `v` and `par v`, with orthogonal blocks there, the minor at the vertices other than
the root has a determinant of square `1`.

* `Gauge.SplittingTorsion.det_treeMinor_sq`: this fact.
* `Gauge.SplittingTorsion.fourTermTorsion_eq_treeReduction`: the torsion of a complex of four
  terms with such trees in `d₀` and in `d₂`.
* `Gauge.SplittingTorsion.value_eq_fourTermTorsion`: the torsion of a local system on a complex
  of dimension at most three is that of a complex of four terms.
* `Gauge.SplittingTorsion.value_eq_fourTermTorsion_trees`: with a spanning tree of the graph and
  one of the dual graph, it is that of the complex of the edges and triangles outside them, with
  one root vertex and one root tetrahedron.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

/-! ### Rooted trees of blocks -/

section Tree

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] (v₀ : V)
  (par : V → V) (rank : V → ℕ) (M : Matrix ({v // v ≠ v₀} × n) (V × n) ℝ)

/-- The block at the edge of `v` and the vertex `u`. -/
def treeBlock (v : {v // v ≠ v₀}) (u : V) : Matrix n n ℝ :=
  Matrix.of fun i j => M (v, i) (u, j)

omit [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] in
theorem treeBlock_apply (v : {v // v ≠ v₀}) (u : V) (i j : n) :
    treeBlock v₀ M v u i j = M (v, i) (u, j) :=
  rfl

/-- **The minor of a tree** at the vertices other than the root has determinant of square `1`. -/
theorem det_treeMinor_sq (hrank : ∀ v, v ≠ v₀ → rank (par v) < rank v)
    (hsupp : ∀ (v : {v // v ≠ v₀}) u, u ≠ v.1 → u ≠ par v.1 → treeBlock v₀ M v u = 0)
    (horth : ∀ v : {v // v ≠ v₀}, (treeBlock v₀ M v v.1)ᵀ * treeBlock v₀ M v v.1 = 1) :
    (M.submatrix id (Prod.map Subtype.val id : {v // v ≠ v₀} × n → V × n)).det ^ 2 = 1 := by
  classical
  set A := M.submatrix id (Prod.map Subtype.val id : {v // v ≠ v₀} × n → V × n) with hA
  let D : Matrix ({v // v ≠ v₀} × n) ({v // v ≠ v₀} × n) ℝ := Matrix.of fun x y =>
    if x.1 = y.1 then treeBlock v₀ M x.1 x.1.1 y.2 x.2 else 0
  have hmul : ∀ (v w : {v // v ≠ v₀}) i j,
      (A * D) (v, i) (w, j) = (treeBlock v₀ M v w.1 * (treeBlock v₀ M w w.1)ᵀ) i j := by
    intro v w i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp [D, hA, Matrix.mul_apply, treeBlock_apply]
    · intro u _ hu
      simp [D, hu]
    · intro h
      exact absurd (Finset.mem_univ w) h
  have hdiag : ∀ v : {v // v ≠ v₀}, treeBlock v₀ M v v.1 * (treeBlock v₀ M v v.1)ᵀ = 1 :=
    fun v => mul_eq_one_comm.1 (horth v)
  have hAD : (A * D).det * (A * D).det = 1 := by
    refine Torsion.det_mul_self_eq_one_of_rank _ (fun x => rank x.1.1) ?_ ?_
    · rintro ⟨v, i⟩ ⟨w, j⟩ hne h
      rw [hmul] at h
      by_cases hvw : v = w
      · subst hvw
        rw [hdiag, Matrix.one_apply_ne fun e => hne (by rw [e])] at h
        exact absurd rfl h
      · have hp : w.1 = par v.1 := by
          by_contra hp
          rw [hsupp v w.1 (fun e => hvw (Subtype.ext e.symm)) hp] at h
          simp at h
        show rank w.1 < rank v.1
        rw [hp]
        exact hrank v.1 v.2
    · rintro ⟨v, i⟩
      rw [hmul, hdiag]
      simp
  have hD : Dᵀ * D = 1 := by
    ext ⟨v, i⟩ ⟨w, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
    · by_cases hvw : v = w
      · subst hvw
        simp only [D, Matrix.transpose_apply, Matrix.of_apply, if_true]
        refine Eq.trans ?_ ((congrFun (congrFun (hdiag v) i) j).trans ?_)
        · simp [Matrix.mul_apply]
        · simp [Matrix.one_apply]
      · simp [D, hvw,
          Matrix.one_apply_ne (show (v, i) ≠ (w, j) from fun e => hvw (Prod.mk.inj e).1)]
    · intro u _ hu
      simp [D, hu]
    · intro h
      exact absurd (Finset.mem_univ v) h
  have hD2 : D.det * D.det = 1 := by
    have h := congrArg Matrix.det hD
    rwa [det_mul, det_transpose, det_one] at h
  rw [det_mul] at hAD
  calc A.det ^ 2 = A.det ^ 2 * (D.det * D.det) := by rw [hD2, mul_one]
    _ = A.det * D.det * (A.det * D.det) := by ring
    _ = 1 := hAD

end Tree

/-! ### Reduction of a complex of four terms -/

section Reduction

variable {V W ρ₁ ρ₂ ε τ n : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype ρ₁] [DecidableEq ρ₁] [Fintype ρ₂] [DecidableEq ρ₂] [Fintype ε] [DecidableEq ε]
  [Fintype τ] [DecidableEq τ] [Fintype n] [DecidableEq n]

/-- The indices of the blocks at a root and at the other points. -/
def rootEquiv (v₀ : V) : n ⊕ {v // v ≠ v₀} × n ≃ V × n where
  toFun := Sum.elim (fun i => (v₀, i)) fun x => (x.1.1, x.2)
  invFun x := if h : x.1 = v₀ then Sum.inl x.2 else Sum.inr (⟨x.1, h⟩, x.2)
  left_inv := by
    rintro (i | ⟨⟨v, hv⟩, i⟩)
    · simp
    · simp [hv]
  right_inv := by
    rintro ⟨v, i⟩
    by_cases h : v = v₀
    · simp [h]
    · simp [h]

/-- The indices of the blocks at the kept and at the eliminated points. -/
def keptEquiv {P ρ : Type} (e : ε ⊕ P ≃ ρ) : ε × n ⊕ P × n ≃ ρ × n :=
  (Equiv.sumProdDistrib ε P n).symm.trans (e.prodCongr (Equiv.refl n))

/-- **Elimination of two trees.**  The torsion of a complex of four terms with blocks, a tree in
`d₀` rooted at `v₀` and one in `d₂` rooted at `w₀`, whose minors have determinants of square `1`,
is that of the complex of the blocks outside the trees, closed by extensions `X` and `Y` of the
identity at the roots that are killed on the trees. -/
theorem fourTermTorsion_eq_treeReduction (d₀ : Matrix (ρ₁ × n) (V × n) ℝ)
    (d₁ : Matrix (ρ₂ × n) (ρ₁ × n) ℝ) (d₂ : Matrix (W × n) (ρ₂ × n) ℝ) (v₀ : V) (w₀ : W)
    (eE : ε ⊕ {v // v ≠ v₀} ≃ ρ₁) (eT : τ ⊕ {w // w ≠ w₀} ≃ ρ₂)
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (hU : (d₀.submatrix (Prod.map (eE ∘ Sum.inr) id : {v // v ≠ v₀} × n → ρ₁ × n)
      (Prod.map Subtype.val id : {v // v ≠ v₀} × n → V × n)).det ^ 2 = 1)
    (hW : (d₂.submatrix (Prod.map Subtype.val id : {w // w ≠ w₀} × n → W × n)
      (Prod.map (eT ∘ Sum.inr) id : {w // w ≠ w₀} × n → ρ₂ × n)).det ^ 2 = 1)
    (X : Matrix (V × n) n ℝ) (Y : Matrix n (W × n) ℝ)
    (hX₀ : ∀ i j, X (v₀, i) j = (1 : Matrix n n ℝ) i j)
    (hX : ∀ v i j, (d₀ * X) (eE (Sum.inr v), i) j = 0)
    (hY₀ : ∀ i j, Y i (w₀, j) = (1 : Matrix n n ℝ) i j)
    (hY : ∀ w i j, (Y * d₂) i (eT (Sum.inr w), j) = 0) :
    fourTermTorsion d₀ d₁ d₂ =
      fourTermTorsion ((d₀ * X).submatrix (Prod.map (eE ∘ Sum.inl) id : ε × n → ρ₁ × n) id)
        (d₁.submatrix (Prod.map (eT ∘ Sum.inl) id : τ × n → ρ₂ × n)
          (Prod.map (eE ∘ Sum.inl) id : ε × n → ρ₁ × n))
        ((Y * d₂).submatrix id (Prod.map (eT ∘ Sum.inl) id : τ × n → ρ₂ × n)) := by
  classical
  let ea := rootEquiv (n := n) v₀
  let eb := keptEquiv (n := n) eE
  let ec := keptEquiv (n := n) eT
  let ed := rootEquiv (n := n) w₀
  set A := d₀.submatrix eb ea with hA
  set B := d₁.submatrix ec eb with hB
  set C := d₂.submatrix ed ec with hC
  have g₁ : B * A = 0 := by rw [hA, hB, submatrix_mul_equiv, h₁, submatrix_zero]; rfl
  have g₂ : C * B = 0 := by rw [hB, hC, submatrix_mul_equiv, h₂, submatrix_zero]; rfl
  have hXs : (d₀ * X).submatrix eb id =
      A * fromRows 1 (X.submatrix (fun x : {v // v ≠ v₀} × n => (x.1.1, x.2)) id) := by
    have e : X.submatrix ea id =
        fromRows 1 (X.submatrix (fun x : {v // v ≠ v₀} × n => (x.1.1, x.2)) id) := by
      ext (i | x) j
      · exact hX₀ i j
      · rfl
    rw [← e, hA, submatrix_mul_equiv]
  have hYs : (Y * d₂).submatrix id ec =
      fromCols 1 (Y.submatrix id (fun x : {w // w ≠ w₀} × n => (x.1.1, x.2))) * C := by
    have e : Y.submatrix id ed =
        fromCols 1 (Y.submatrix id (fun x : {w // w ≠ w₀} × n => (x.1.1, x.2))) := by
      ext i (j | x)
      · exact hY₀ i j
      · rfl
    rw [← e, hC, submatrix_mul_equiv]
  rw [← fromBlocks_toBlocks A, fromBlocks_mul_fromRows] at hXs
  rw [← fromBlocks_toBlocks C, fromCols_mul_fromBlocks] at hYs
  have hkey := fourTermTorsion_eq_of_elimination A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁
    A.toBlocks₂₂ B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ C.toBlocks₁₁ C.toBlocks₁₂
    C.toBlocks₂₁ C.toBlocks₂₂
    (X.submatrix (fun x : {v // v ≠ v₀} × n => (x.1.1, x.2)) id)
    (Y.submatrix id (fun x : {w // w ≠ w₀} × n => (x.1.1, x.2)))
    (by rw [← sq]; exact hU) (by rw [← sq]; exact hW) ?_ ?_
    (by rw [fromBlocks_toBlocks, fromBlocks_toBlocks]; exact g₁)
    (by rw [fromBlocks_toBlocks, fromBlocks_toBlocks]; exact g₂)
  · rw [fromBlocks_toBlocks, fromBlocks_toBlocks, fromBlocks_toBlocks] at hkey
    rw [hA, hB, hC, fourTermTorsion_submatrix ea eb ec ed h₁ h₂] at hkey
    rw [hkey]
    congr 1
    · ext ⟨e, i⟩ j
      have := congrFun (congrFun hXs (Sum.inl (e, i))) j
      simp only [fromRows_apply_inl, Matrix.mul_one] at this
      exact this.symm
    · ext i ⟨t, j⟩
      have := congrFun (congrFun hYs i) (Sum.inl (t, j))
      simp only [fromCols_apply_inl, Matrix.one_mul] at this
      exact this.symm
  · ext ⟨v, i⟩ j
    have := congrFun (congrFun hXs (Sum.inr (v, i))) j
    simp only [fromRows_apply_inr, Matrix.mul_one] at this
    exact this.symm.trans (hX v i j)
  · ext i ⟨w, j⟩
    have := congrFun (congrFun hYs i) (Sum.inr (w, j))
    simp only [fromCols_apply_inr, Matrix.one_mul] at this
    exact this.symm.trans (hY w i j)

end Reduction

/-! ### Local systems on complexes of dimension three -/

section Faces

open IsReidemeisterTorsion

variable {N r : ℕ} (F : Finset (Finset (Fin N)))
  (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)

/-- The torsion of an acyclic local system on a complex of dimension at most three is that of
its three coboundaries. -/
theorem value_eq_fourTermTorsion (hdim : ∀ s ∈ F, s.card ≤ 4)
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hdet : ∀ q, (laplacian F g q).det ≠ 0) :
    value (k := 0) F g 0 =
      fourTermTorsion (coboundary F g 1 0) (coboundary F g 2 1) (coboundary F g 3 2) := by
  have hempty : ∀ q, N ≤ q ∨ 4 ≤ q → IsEmpty (Face F q) := by
    rintro q (hq | hq)
    · exact isEmpty_face_of_le F hq
    · refine ⟨fun s => ?_⟩
      have h := hdim s.1 s.2.1
      have h' := s.2.2
      omega
  have h4 : coboundary F g 4 3 = 0 := by
    have := hempty 4 (Or.inr le_rfl)
    ext x
    exact isEmptyElim x.1
  have e1 : laplacian F g 1 =
      coboundary F g 1 0 * (coboundary F g 1 0)ᵀ + (coboundary F g 2 1)ᵀ * coboundary F g 2 1 :=
    add_comm _ _
  have e2 : laplacian F g 2 =
      coboundary F g 2 1 * (coboundary F g 2 1)ᵀ + (coboundary F g 3 2)ᵀ * coboundary F g 3 2 :=
    add_comm _ _
  have e3 : laplacian F g 3 = coboundary F g 3 2 * (coboundary F g 3 2)ᵀ := by
    show (coboundary F g 4 3)ᵀ * coboundary F g 4 3 + _ = _
    rw [h4, Matrix.mul_zero, zero_add]
  rw [fourTermTorsion_eq_rpow (hd 0) (hd 1)
    ⟨laplacian_zero F g ▸ hdet 0, e1 ▸ hdet 1, e2 ▸ hdet 2, e3 ▸ hdet 3⟩, ← e1, ← e2, ← e3,
    value_zero]
  have hone : ∀ q, N ≤ q ∨ 4 ≤ q → (laplacian F g q).det ^ ((exponent q : ℝ) / 2) = 1 :=
    fun q hq => by
      have := hempty q hq
      rw [Matrix.det_isEmpty, Real.one_rpow]
  rw [Finset.prod_subset (Finset.range_mono (Nat.le_add_right N 4)) fun q _ hq =>
      hone q (Or.inl (not_lt.1 fun h => hq (Finset.mem_range.2 h))),
    ← Finset.prod_subset (Finset.range_mono (Nat.le_add_left 4 N)) fun q _ hq =>
      hone q (Or.inr (not_lt.1 fun h => hq (Finset.mem_range.2 h)))]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, exponent]
  norm_num

/-- A block of a coboundary is a sign times the transition matrix at a face and its facet, and
zero elsewhere. -/
theorem coboundary_block {q : ℕ} (a : Face F (q + 1)) (b : Face F q) :
    (b.1 ⊆ a.1 → ∃ σ : ℝ, σ * σ = 1 ∧
      ∀ i j, coboundary F g (q + 1) q (a, i) (b, j) = σ * g b.1 a.1 i j) ∧
    (¬ b.1 ⊆ a.1 → ∀ i j, coboundary F g (q + 1) q (a, i) (b, j) = 0) := by
  constructor
  · intro h
    have hc : (a.1 \ b.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset h, a.2.2, b.2.2]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc
    have hva : v ∈ a.1 ∧ v ∉ b.1 := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
    have hb : b.1 = a.1.erase v := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2
        ⟨fun e => hva.2 (e ▸ hx), h hx⟩) ?_
      rw [Finset.card_erase_of_mem hva.1, a.2.2, b.2.2]
      omega
    refine ⟨(-1) ^ (a.1.filter (· < v)).card, by rw [← mul_pow]; norm_num, fun i j => ?_⟩
    show ∑ w ∈ a.1, _ = _
    rw [Finset.sum_eq_single v (fun w hw hwv => if_neg fun e => ?_) fun h' => absurd hva.1 h',
      if_pos hb]
    have : w ∈ b.1 := hb ▸ Finset.mem_erase.2 ⟨hwv, hw⟩
    rw [e] at this
    exact (Finset.mem_erase.1 this).1 rfl
  · intro h i j
    exact Finset.sum_eq_zero fun w _ => if_neg fun e => h (by rw [e]; exact Finset.erase_subset _ _)

/-- A block of a coboundary at a face and its facet is orthogonal when the transition matrix
is. -/
theorem coboundary_block_orthogonal
    (horth : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → (g s s')ᵀ * g s s' = 1)
    {q : ℕ} (a : Face F (q + 1)) (b : Face F q) (h : b.1 ⊆ a.1) :
    (Matrix.of fun i j => coboundary F g (q + 1) q (a, i) (b, j))ᵀ *
      (Matrix.of fun i j => coboundary F g (q + 1) q (a, i) (b, j)) = 1 := by
  obtain ⟨σ, hσ, he⟩ := (coboundary_block F g a b).1 h
  have hB : (Matrix.of fun i j => coboundary F g (q + 1) q (a, i) (b, j)) = σ • g b.1 a.1 :=
    Matrix.ext fun i j => he i j
  rw [hB, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ, one_smul,
    horth _ b.2.1 _ a.2.1 h]

/-- An edge has no block at a vertex other than its two ends. -/
theorem edgeBlock_eq_zero {v₀ : Face F 0} {par : Face F 0 → Face F 0}
    {edge : {v // v ≠ v₀} → Face F 1}
    (hedge : ∀ v : {v // v ≠ v₀}, (edge v).1 = v.1.1 ∪ (par v.1).1) (v : {v // v ≠ v₀})
    (u : Face F 0) (hu : u ≠ v.1) (hu' : u ≠ par v.1) (i j : Fin r) :
    coboundary F g 1 0 (edge v, i) (u, j) = 0 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 u.2.2
  refine (coboundary_block F g (edge v) u).2 (fun h => ?_) i j
  rw [hedge, hx, Finset.singleton_subset_iff, Finset.mem_union] at h
  rcases h with h | h
  · exact hu (Subtype.ext (Finset.eq_of_subset_of_card_le
      (hx ▸ Finset.singleton_subset_iff.2 h) (by rw [u.2.2, v.1.2.2])))
  · exact hu' (Subtype.ext (Finset.eq_of_subset_of_card_le
      (hx ▸ Finset.singleton_subset_iff.2 h) (by rw [u.2.2, (par v.1).2.2])))

/-- **The complex of a triangulation reduced along a tree and a cotree.**  Let the edges be the
kept ones and the edges `{v, par v}` of a tree rooted at `v₀`, and the triangles the kept ones
and those of a cotree rooted at `w₀`, each lying in the tetrahedra `w` and `par' w` alone.  For
orthogonal transition matrices the torsion is that of the complex of the kept edges and
triangles with one root vertex and one root tetrahedron: the ends are the coboundaries composed
with the transports `X` and `Y` to the roots along the trees. -/
theorem value_eq_fourTermTorsion_trees (hdim : ∀ s ∈ F, s.card ≤ 4)
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hdet : ∀ q, (laplacian F g q).det ≠ 0)
    (horth : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → (g s s')ᵀ * g s s' = 1)
    {ε τ : Type} [Fintype ε] [DecidableEq ε] [Fintype τ] [DecidableEq τ]
    (v₀ : Face F 0) (par : Face F 0 → Face F 0) (rank : Face F 0 → ℕ)
    (hrank : ∀ v, v ≠ v₀ → rank (par v) < rank v) (eE : ε ⊕ {v // v ≠ v₀} ≃ Face F 1)
    (hedge : ∀ v : {v // v ≠ v₀}, (eE (Sum.inr v)).1 = v.1.1 ∪ (par v.1).1)
    (w₀ : Face F 3) (par' : Face F 3 → Face F 3) (rank' : Face F 3 → ℕ)
    (hrank' : ∀ w, w ≠ w₀ → rank' (par' w) < rank' w) (eT : τ ⊕ {w // w ≠ w₀} ≃ Face F 2)
    (htri : ∀ w : {w // w ≠ w₀}, (eT (Sum.inr w)).1 ⊆ w.1.1 ∧
      ∀ u : Face F 3, (eT (Sum.inr w)).1 ⊆ u.1 → u = w.1 ∨ u = par' w.1)
    (X : Matrix (Face F 0 × Fin r) (Fin r) ℝ) (Y : Matrix (Fin r) (Face F 3 × Fin r) ℝ)
    (hX₀ : ∀ i j, X (v₀, i) j = (1 : Matrix (Fin r) (Fin r) ℝ) i j)
    (hX : ∀ v i j, (coboundary F g 1 0 * X) (eE (Sum.inr v), i) j = 0)
    (hY₀ : ∀ i j, Y i (w₀, j) = (1 : Matrix (Fin r) (Fin r) ℝ) i j)
    (hY : ∀ w i j, (Y * coboundary F g 3 2) i (eT (Sum.inr w), j) = 0) :
    value (k := 0) F g 0 = fourTermTorsion
      ((coboundary F g 1 0 * X).submatrix
        (Prod.map (eE ∘ Sum.inl) id : ε × Fin r → Face F 1 × Fin r) id)
      ((coboundary F g 2 1).submatrix
        (Prod.map (eT ∘ Sum.inl) id : τ × Fin r → Face F 2 × Fin r)
        (Prod.map (eE ∘ Sum.inl) id : ε × Fin r → Face F 1 × Fin r))
      ((Y * coboundary F g 3 2).submatrix id
        (Prod.map (eT ∘ Sum.inl) id : τ × Fin r → Face F 2 × Fin r)) := by
  classical
  rw [value_eq_fourTermTorsion F g hdim hd hdet]
  refine fourTermTorsion_eq_treeReduction _ _ _ v₀ w₀ eE eT (hd 0) (hd 1) ?_ ?_ X Y hX₀ hX hY₀ hY
  · let M := (coboundary F g 1 0).submatrix
      (Prod.map (eE ∘ Sum.inr) id : {v // v ≠ v₀} × Fin r → Face F 1 × Fin r) id
    refine det_treeMinor_sq v₀ par rank M hrank (fun v u hu hu' => ?_) fun v => ?_
    · exact Matrix.ext fun i j =>
        edgeBlock_eq_zero F g (edge := fun w => eE (Sum.inr w)) hedge v u hu hu' i j
    · exact coboundary_block_orthogonal F g horth (eE (Sum.inr v)) v.1
        (hedge v ▸ Finset.subset_union_left)
  · let M := ((coboundary F g 3 2)ᵀ).submatrix
      (Prod.map (eT ∘ Sum.inr) id : {w // w ≠ w₀} × Fin r → Face F 2 × Fin r) id
    have h := det_treeMinor_sq w₀ par' rank' M hrank' (fun w u hu hu' => ?_) fun w => ?_
    · rw [← Matrix.det_transpose] at h
      exact h
    · refine Matrix.ext fun i j => (coboundary_block F g u (eT (Sum.inr w))).2 (fun h => ?_) j i
      exact ((htri w).2 u h).elim hu hu'
    · have h := coboundary_block_orthogonal F g horth w.1 (eT (Sum.inr w)) (htri w).1
      exact mul_eq_one_comm.1 h

end Faces

end Gauge.SplittingTorsion
