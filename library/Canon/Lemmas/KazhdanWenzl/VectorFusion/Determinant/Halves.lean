/-
The lines of the two halves of the middle exterior power and of the determinant.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Shapes
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Chain
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeD.WalkCount

/-!
# The lines of the longest columns

* `TubaWenzl.IsVectorLabelling.exists_isTangleLine`: in a category of type `D_n` each of the weights
  `(1, …, 1, 1)` and `(1, …, 1, -1)` gives a line in the `n`-th power of the generator that the
  tangles keep.
* `TubaWenzl.IsBoxRuleLabelling.exists_isTangleLine`: so does the column of length `N` in the
  orthogonal fusion category of `O(N)`.

In both cases the value of the first crossing is the one at the column of length two.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TensorCat Module

universe v u

namespace TubaWenzl

variable {n M : ℕ} {s : ℤ}

/-- The sum of the absolute values of the coordinates. -/
def weightLength (x : Fin n → ℤ) : ℕ :=
  ∑ i, (x i).natAbs

/-- A step changes one absolute value by `1`. -/
theorem exists_weightLength_of_isStep {x y : Fin n → ℤ} (h : IsStep x y) :
    ∃ i, (∀ j, j ≠ i → y j = x j) ∧
      ((y i).natAbs = (x i).natAbs + 1 ∧ weightLength y = weightLength x + 1 ∨
        (x i).natAbs = (y i).natAbs + 1 ∧ weightLength x = weightLength y + 1) := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, h, ?_⟩
  have h1 := Finset.add_sum_erase Finset.univ (fun i => (x i).natAbs) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => (y i).natAbs) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (y j).natAbs = ∑ j ∈ Finset.univ.erase i, (x j).natAbs :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]
  simp only [weightLength]
  omega

/-- The column of length `j` among the weights of type `D_n`, with `s` for the last coordinate. -/
def signedColumn (n : ℕ) (s : ℤ) (j : ℕ) (i : Fin n) : ℤ :=
  if i.val < j then if i.val + 1 = n then s else 1 else 0

/-- The length of a column. -/
theorem weightLength_signedColumn (hs : s = 1 ∨ s = -1) {j : ℕ} (hj : j ≤ n) :
    weightLength (signedColumn n s j) = j := by
  have h1 : ∀ i, (signedColumn n s j i).natAbs = if i.val < j then 1 else 0 := fun i => by
    simp only [signedColumn]
    split_ifs <;> omega
  simp only [weightLength, h1, Finset.sum_boole, Fin.card_filter_val_lt, Nat.cast_id]
  omega

/-- The columns are weights of type `D_n`. -/
theorem signedColumn_mem (hn : 3 ≤ n) (hM : 2 ≤ M) (hs : s = 1 ∨ s = -1) (j : ℕ) :
    signedColumn n s j ∈ weightsD n M := by
  refine ⟨fun a b hab => ?_, fun a b ha hb => ?_⟩
  · have := Fin.lt_def.1 hab
    simp only [signedColumn]
    split_ifs <;> first | omega | (rcases hs with rfl | rfl <;> simp)
  · simp only [signedColumn]
    split_ifs <;> omega

/-- A column is one step away from the next one. -/
theorem isStep_signedColumn (hs : s = 1 ∨ s = -1) {j : ℕ} (hj : j < n) :
    IsStep (signedColumn n s (j + 1)) (signedColumn n s j) := by
  refine ⟨⟨j, hj⟩, ?_, fun i hi => ?_⟩
  · simp only [signedColumn]
    split_ifs <;> omega
  · have : i.val ≠ j := fun h => hi (Fin.ext h)
    simp only [signedColumn]
    split_ifs <;> omega

/-- It is the only shorter weight one step away from it. -/
theorem eq_signedColumn_of_isStep (hs : s = 1 ∨ s = -1) {j : ℕ} (hj : j < n) {x : Fin n → ℤ}
    (hx : x ∈ weightsD n M) (h : IsStep (signedColumn n s (j + 1)) x) (hlen : weightLength x ≤ j) :
    x = signedColumn n s j := by
  obtain ⟨i, h1, h2⟩ := exists_weightLength_of_isStep h
  rw [weightLength_signedColumn hs hj] at h2
  have h3 : signedColumn n s (j + 1) i ≠ 0 ∧ x i = 0 := by
    simp only [signedColumn] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega
  have h4 : i.val < j + 1 := by
    by_contra h4
    exact h3.1 (if_neg h4)
  have h5 : i.val = j := by
    by_contra h5
    have h6 := hx.1 i ⟨j, hj⟩ (Fin.lt_def.2 (by simp only; omega))
    rw [h3.2, h1 _ fun h => h5 (by rw [← h]), abs_nonpos_iff] at h6
    simp only [signedColumn] at h6
    split_ifs at h6 <;> omega
  funext k
  by_cases hk : k = i
  · rw [hk, h3.2, signedColumn, if_neg (by omega)]
  · have : k.val ≠ j := fun h => hk (Fin.ext (h.trans h5.symm))
    rw [h1 k hk]
    simp only [signedColumn]
    split_ifs <;> omega

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {L : (Fin n → ℤ) → C} {X : C} {Y : YoungDiagram → C}

/-- The columns form a chain of labels. -/
theorem IsVectorLabelling.isLabelChain (hL : IsVectorLabelling (weightsD n M) ∅ L X) (hn : 3 ≤ n)
    (hM : 2 ≤ M) (hs : s = 1 ∨ s = -1) :
    IsLabelChain ℂ (weightsD n M) L X weightLength n (signedColumn n s) := by
  have hmem := signedColumn_mem hn hM hs
  refine ⟨fun j _ => hmem j, ?_, fun j hj => ?_, fun j hj x hx hne hlen => ?_⟩
  · obtain ⟨e⟩ := hL.unit
    have : signedColumn n s 0 = 0 := funext fun i => by simp [signedColumn]
    exact ⟨e ≪≫ eqToIso (congrArg L this.symm)⟩
  · rw [hL.finrank_hom_step (hmem _) (hmem _), if_pos (isStep_signedColumn hs hj)]
  · rw [hL.finrank_hom_step (hmem _) hx,
      if_neg fun h => hne (eq_signedColumn_of_isStep hs hj hx h hlen)]

/-- A column is a hook. -/
theorem colDiagram_succ_eq_hookShape (j : ℕ) : colDiagram (j + 1) = YoungDiagram.hookShape 0 j :=
  YoungDiagram.ext (Finset.ext fun ⟨x, y⟩ => by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_colDiagram, YoungDiagram.mem_hookShape]
    omega)

variable [IsTensor ℂ C] [IsSemisimple C]

/-- The sum of the absolute values is a length of the weights. -/
theorem IsVectorLabelling.isLabelLength {S : Set (Fin n → ℤ)} (hL : IsVectorLabelling S ∅ L X) :
    IsLabelLength ℂ S L X weightLength where
  simple := hL.simple
  exists_iso T hT := (hL.existsUnique T hT).exists.imp fun _ h => h
  unit x hx e := by
    rw [(hL.existsUnique (𝟙_ C) (simple_unit ℂ)).unique ⟨hx, e⟩ ⟨hL.zero_mem, hL.unit⟩]
    simp [weightLength]
  le_succ x hx y hy h := by
    rw [hL.finrank_hom_step hy hx] at h
    split_ifs at h with h1
    · obtain ⟨i, -, h2⟩ := exists_weightLength_of_isStep h1
      omega
    · exact absurd rfl h

/-- The number of boxes is a length of the diagrams. -/
theorem IsBoxRuleLabelling.isLabelLength {S : Set YoungDiagram} (hY : IsBoxRuleLabelling S Y) :
    IsLabelLength ℂ S Y (Y oneBox) YoungDiagram.card where
  simple := hY.2.2.2.1
  exists_iso T hT := (hY.2.2.2.2.1 T hT).exists.imp fun _ h => h
  unit x hx e := by
    rw [(hY.2.2.2.2.1 (𝟙_ C) (simple_unit ℂ)).unique ⟨hx, e⟩ ⟨hY.1, hY.2.2.1⟩]
    exact YoungDiagram.card_bot
  le_succ x hx y hy h := by
    rw [hY.finrank_hom_box ℂ hy hx] at h
    split_ifs at h with h1
    · rcases h1 with h1 | h1 <;> omega
    · exact absurd rfl h

variable [BraidedCategory C] {P : Param ℂ} {γ b : ℂ}

/-- **The halves of the middle exterior power.**  In a category of type `D_n` the weight
`(1, …, 1, s)` with `s = ± 1` gives a line in the `n`-th power of the generator that the tangles
keep. -/
theorem IsVectorLabelling.exists_isTangleLine {a : ℕ} (hn : 3 ≤ n) (hM : 3 ≤ M) (ha : n = a + 2)
    (hL : IsVectorLabelling (weightsD n M) ∅ L X) {p : ExactPairing X X}
    {T : Tower P fun n => End (lpow X n)} (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hb : rSymbol ℂ X X (L (Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1)) =
      (γ * b) • LinearMap.id) (hs : s = 1 ∨ s = -1) :
    ∃ f : L (fun i => if i.val + 1 = n then s else 1) ⟶ lpow X (a + 2), T.IsTangleLine p f b := by
  subst ha
  have h2 : signedColumn (a + 2) s 2 = Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 := by
    funext i
    simp only [signedColumn, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  rw [← h2] at hb
  rw [← (funext fun i => if_pos i.2 :
    signedColumn (a + 2) s (a + 2) = fun i => if i.val + 1 = a + 2 then s else 1)]
  exact hL.isLabelLength.exists_isTangleLine (hL.isLabelChain hn (by omega) hs)
    (by rw [weightLength_signedColumn hs le_rfl]; omega) hT hγ hb

/-- **The determinant.**  In the orthogonal fusion category of `O(N)` the column of length `N` gives
a line in the `N`-th power of the generator that the tangles keep. -/
theorem IsBoxRuleLabelling.exists_isTangleLine {N l : ℕ} (hM : 3 ≤ M)
    (hl : N = l + 2) (hY : IsBoxRuleLabelling (completedLabels N M) Y)
    {p : ExactPairing (Y oneBox) (Y oneBox)} {T : Tower P fun n => End (lpow (Y oneBox) n)}
    (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hb : rSymbol ℂ (Y oneBox) (Y oneBox) (Y twoCol) = (γ * b) • LinearMap.id) :
    ∃ i : Y (YoungDiagram.hookShape 0 (N - 1)) ⟶ lpow (Y oneBox) (l + 2), T.IsTangleLine p i b := by
  subst hl
  have hmem : ∀ j ≤ l + 2, colDiagram j ∈ completedLabels (l + 2) M := fun j hj => by
    obtain _ | j := j
    · exact colDiagram_zero ▸ hY.1
    · refine orthogonalLabels_subset_completedLabels _ _ ?_
      rw [colDiagram_succ_eq_hookShape, hookShape_mem_orthogonalLabels]
      omega
  rw [← colDiagram_two] at hb
  rw [show l + 2 - 1 = l + 1 by omega, ← colDiagram_succ_eq_hookShape]
  refine hY.isLabelLength.exists_isTangleLine (c := colDiagram)
    ⟨hmem, ?_, fun j hj => ?_, fun j hj x hx hne h => ?_⟩ (by rw [card_colDiagram]; omega) hT hγ hb
  · rw [colDiagram_zero]
    exact hY.2.2.1
  · rw [hY.finrank_hom_box ℂ (hmem _ (by omega)) (hmem _ (by omega)), if_pos]
    exact (adjacent_colDiagram_succ j).symm
  · rw [hY.finrank_hom_box ℂ (hmem _ (by omega)) hx, if_neg]
    rintro (⟨-, h2⟩ | ⟨h2, h3⟩) <;> rw [card_colDiagram] at *
    · omega
    · exact hne (eq_colDiagram_of_le h2 (by omega))

end TubaWenzl
