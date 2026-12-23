/-
The label that completes an orthogonal fusion label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Hooks
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Transport

/-!
# The missing label of an orthogonal fusion category

The orthogonal fusion category of `O(N)` at level `M` has one simple object more than
`orthogonalLabels N M` has diagrams: the product of the one of the row `[M]` with the determinant.
Under the one-box rule it is the diagram `[M - 1, 2, 1 ^ (N - 3)]`.

* `TubaWenzl.extraLabel N M`: this diagram.
* `TubaWenzl.completedLabels_eq_insert`: `completedLabels N M` is the set of the diagrams within the
  bounds with `extraLabel N M`.
* `TubaWenzl.completedLabels_eq_union`: the same set with the rows before the columns.
* `TubaWenzl.adjacent_extraLabel_iff`: its only neighbour there is `[M - 1, 1 ^ (N - 2)]`.
* `TubaWenzl.isConnectedBelow_completedLabels`: the completed set is connected below.
-/

namespace TubaWenzl

open YoungDiagram

/-- The diagram `[a + 2, 2, 1 ^ b]`: a hook with the box inside its corner. -/
def hookCorner (a b : ℕ) : YoungDiagram where
  cells := insert (1, 1) (hookShape (a + 1) (b + 1)).cells
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hmem
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_cells, mem_hookShape,
      Prod.mk.injEq] at hmem ⊢
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hle
    omega

/-- The cells of `[a + 2, 2, 1 ^ b]`. -/
theorem mem_hookCorner {a b i j : ℕ} :
    (i, j) ∈ hookCorner a b ↔
      (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j ≤ a + 1) ∨ (j = 0 ∧ i ≤ b + 1) := by
  rw [← mem_cells]
  simp only [hookCorner, Finset.mem_insert, mem_cells, mem_hookShape, Prod.mk.injEq]

/-- A hook is contained in the hook with a filled corner. -/
theorem hookShape_le_hookCorner (a b : ℕ) : hookShape (a + 1) (b + 1) ≤ hookCorner a b :=
  fun ⟨_, _⟩ h => mem_hookCorner.2 (Or.inr (mem_hookShape.1 h))

/-- A hook with a filled corner has `a + b + 4` boxes. -/
theorem card_hookCorner (a b : ℕ) : (hookCorner a b).card = a + b + 4 := by
  have h : ((1, 1) : ℕ × ℕ) ∉ (hookShape (a + 1) (b + 1)).cells := fun h => by
    rw [mem_cells, mem_hookShape] at h
    omega
  show (insert (1, 1) (hookShape (a + 1) (b + 1)).cells).card = _
  rw [Finset.card_insert_of_notMem h]
  have := card_hookShape (a + 1) (b + 1)
  simp only [YoungDiagram.card] at this
  omega

/-- The first two rows and columns of a hook with a filled corner. -/
theorem lengths_hookCorner (a b : ℕ) :
    (hookCorner a b).colLen 0 = b + 2 ∧ (hookCorner a b).colLen 1 = 2 ∧
      (hookCorner a b).rowLen 0 = a + 2 ∧ (hookCorner a b).rowLen 1 = 2 := by
  refine ⟨colLen_eq_succ (mem_hookCorner.2 (by omega)) fun h => ?_,
    colLen_eq_succ (mem_hookCorner.2 (by omega)) fun h => ?_,
    rowLen_eq_succ (mem_hookCorner.2 (by omega)) fun h => ?_,
    rowLen_eq_succ (mem_hookCorner.2 (by omega)) fun h => ?_⟩ <;>
  · have := mem_hookCorner.1 h
    omega

/-- The label `[M - 1, 2, 1 ^ (N - 3)]` missing from `orthogonalLabels N M`. -/
def extraLabel (N M : ℕ) : YoungDiagram :=
  hookCorner (M - 3) (N - 3)

/-- The printed labels are among the completed ones. -/
theorem orthogonalLabels_subset_completedLabels (N M : ℕ) :
    orthogonalLabels N M ⊆ completedLabels N M :=
  Set.subset_union_left

/-- The completed labels at equal rank and level are closed under transposition. -/
theorem transpose_preimage_completedLabels (N : ℕ) :
    transpose ⁻¹' completedLabels N N = completedLabels N N := by
  ext μ
  simp only [completedLabels, orthogonalLabels, Set.mem_preimage, Set.mem_union,
    Set.mem_ofPred_eq, colLen_transpose, rowLen_transpose]
  tauto

variable {N M : ℕ}

/-- The extra label has `N + M - 2` boxes. -/
theorem card_extraLabel (hN : 3 ≤ N) (hM : 3 ≤ M) : (extraLabel N M).card = N + M - 2 := by
  rw [extraLabel, card_hookCorner]
  omega

/-- The missing label is not in the printed set. -/
theorem extraLabel_notMem (hN : 3 ≤ N) : extraLabel N M ∉ orthogonalLabels N M := by
  obtain ⟨h0, h1, -, -⟩ := lengths_hookCorner (M - 3) (N - 3)
  simp only [extraLabel, orthogonalLabels, Set.mem_ofPred_eq, h0, h1]
  omega

/-- The extra label is the only diagram with its first two columns and rows. -/
theorem eq_extraLabel_iff (hN : 3 ≤ N) (hM : 3 ≤ M) {μ : YoungDiagram} :
    μ = extraLabel N M ↔
      μ.colLen 0 = N - 1 ∧ μ.colLen 1 = 2 ∧ μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 2 := by
  obtain ⟨hc₀, hc₁, hr₀, hr₁⟩ := lengths_hookCorner (M - 3) (N - 3)
  refine ⟨?_, fun ⟨c₀, c₁, r₀, r₁⟩ => YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)⟩
  · rintro rfl
    rw [extraLabel, hc₀, hc₁, hr₀, hr₁]
    omega
  · rw [mem_cells, mem_cells, extraLabel, mem_hookCorner]
    rcases i with _ | _ | i
    · rw [mem_iff_lt_rowLen, r₀]; omega
    · rw [mem_iff_lt_rowLen, r₁]; omega
    · rcases j with _ | j
      · rw [mem_iff_lt_colLen, c₀]; omega
      · refine iff_of_false (fun h => ?_) (by omega)
        have h1 : i + 1 + 1 < μ.colLen 1 :=
          mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (by omega) h)
        omega

/-- The completed label set has one diagram more, the missing label. -/
theorem completedLabels_eq_insert (hN : 3 ≤ N) (hM : 3 ≤ M) :
    completedLabels N M = insert (extraLabel N M) (orthogonalLabels N M) := by
  ext μ
  rw [completedLabels, Set.mem_union, Set.mem_insert_iff, or_comm, eq_extraLabel_iff hN hM]
  exact Iff.rfl

/-- The completed orthogonal label set, with the rows of its added diagram before the columns. -/
theorem completedLabels_eq_union (N M : ℕ) :
    completedLabels N M = orthogonalLabels N M ∪ {μ : YoungDiagram | μ.rowLen 0 = M - 1 ∧
      μ.rowLen 1 = 2 ∧ μ.colLen 0 = N - 1 ∧ μ.colLen 1 = 2} :=
  Set.ext fun _ => or_congr_right
    ⟨fun ⟨a, b, c, d⟩ => ⟨c, d, a, b⟩, fun ⟨a, b, c, d⟩ => ⟨c, d, a, b⟩⟩

/-- The neighbour of the extra label is a printed label. -/
theorem neighbour_mem_orthogonalLabels (hN : 3 ≤ N) (hM : 3 ≤ M) :
    hookShape (M - 2) (N - 2) ∈ orthogonalLabels N M := by
  rw [hookShape_mem_orthogonalLabels]
  omega

/-- The neighbour is contained in the extra label and has one box less. -/
theorem hookShape_le_extraLabel (hN : 3 ≤ N) (hM : 3 ≤ M) :
    hookShape (M - 2) (N - 2) ≤ extraLabel N M ∧
      (extraLabel N M).card = (hookShape (M - 2) (N - 2)).card + 1 := by
  constructor
  · have := hookShape_le_hookCorner (M - 3) (N - 3)
    rwa [show M - 3 + 1 = M - 2 by omega, show N - 3 + 1 = N - 2 by omega] at this
  · rw [card_extraLabel hN hM, card_hookShape]
    omega

/-- The only neighbour of the missing label in the completed set is `[M - 1, 1 ^ (N - 2)]`. -/
theorem adjacent_extraLabel_iff (hN : 3 ≤ N) (hM : 3 ≤ M) {ν : YoungDiagram} :
    (ν ∈ completedLabels N M ∧ Adjacent (extraLabel N M) ν) ↔
      ν = hookShape (M - 2) (N - 2) := by
  constructor
  · rintro ⟨hν, hadj⟩
    obtain ⟨h0, h1, h2, h3⟩ := lengths_hookCorner (M - 3) (N - 3)
    rw [completedLabels_eq_insert hN hM] at hν
    have hν' : ν ∈ orthogonalLabels N M := hν.resolve_left fun e => by
      subst e
      rcases hadj with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    obtain ⟨hc, hr⟩ := hν'
    rcases hadj with ⟨hle, hcard⟩ | ⟨hle, hcard⟩
    · exfalso
      have e0 : (extraLabel N M).colLen 0 ≤ ν.colLen 0 := by
        refine not_lt.1 fun h => lt_irrefl _ (mem_iff_lt_colLen.1 (hle (mem_iff_lt_colLen.2 h)))
      have e1 : (extraLabel N M).colLen 1 ≤ ν.colLen 1 := by
        refine not_lt.1 fun h => lt_irrefl _ (mem_iff_lt_colLen.1 (hle (mem_iff_lt_colLen.2 h)))
      simp only [extraLabel, h0, h1] at e0 e1
      omega
    · have hle' : ν ≤ hookShape (M - 2) (N - 2) := by
        have h11 : ((1, 1) : ℕ × ℕ) ∉ ν := fun h => by
          have e1 : 2 ≤ ν.colLen 1 := mem_iff_lt_colLen.1 h
          have e2 : 2 ≤ ν.rowLen 1 := mem_iff_lt_rowLen.1 h
          have key : (M - 2 < ν.rowLen 0) ∨ (N - 2 < ν.colLen 0) := by
            by_contra hno
            push Not at hno
            have hsub : ν.cells ⊆ ((hookCorner (M - 3) (N - 3)).cells.erase
                (0, M - 2)).erase (N - 2, 0) := fun ⟨i, j⟩ hij => by
              refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_erase.2 ⟨fun e => ?_, hle hij⟩⟩
              · rw [Prod.mk.injEq] at e
                rw [mem_cells, e.1, e.2] at hij
                have := mem_iff_lt_colLen.1 hij
                omega
              · rw [Prod.mk.injEq] at e
                rw [mem_cells, e.1, e.2] at hij
                have := mem_iff_lt_rowLen.1 hij
                omega
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem] at this
            · have e := card_hookCorner (M - 3) (N - 3)
              simp only [extraLabel, YoungDiagram.card] at hcard e
              omega
            · rw [mem_cells, mem_hookCorner]; omega
            · refine Finset.mem_erase.2 ⟨fun e => ?_, ?_⟩
              · rw [Prod.mk.injEq] at e; omega
              · rw [mem_cells, mem_hookCorner]; omega
          have c0 : ν.colLen 1 ≤ ν.colLen 0 := ν.colLen_anti 0 1 (by omega)
          rcases key with h | h <;> omega
        intro ⟨i, j⟩ hij
        have := mem_hookCorner.1 (hle hij)
        rw [mem_hookShape]
        rcases this with ⟨rfl, rfl⟩ | h | h
        · exact absurd hij h11
        all_goals omega
      refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le
        (cells_subset_iff.2 hle') ?_)
      have := (hookShape_le_extraLabel hN hM).2
      simp only [YoungDiagram.card] at this hcard ⊢
      omega
  · rintro rfl
    exact ⟨Or.inl (neighbour_mem_orthogonalLabels hN hM),
      Or.inr (hookShape_le_extraLabel hN hM)⟩

/-- The completed label set is connected below. -/
theorem isConnectedBelow_completedLabels (hN : 3 ≤ N) (hM : 3 ≤ M) :
    IsConnectedBelow (completedLabels N M) :=
  completedLabels_eq_insert hN hM ▸
    (IsConnectedBelow.of_le (labelSet_true_true N M ▸ mem_labelSet_of_le)).insert
      (neighbour_mem_orthogonalLabels hN hM) (hookShape_le_extraLabel hN hM).1
      (hookShape_le_extraLabel hN hM).2

end TubaWenzl
