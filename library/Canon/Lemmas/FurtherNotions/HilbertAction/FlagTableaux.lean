/-
The operators that add boxes one after the other as sums over standard Young tableaux.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.OneBox

/-!
# Chains of diagrams as tableaux

A chain of Young diagrams, each with one box more than the one before, numbers the boxes between the
first and the last diagram.  The operators that add boxes one after the other are therefore sums
over the standard Young tableaux.  The box that is added last has the number `1`.

## Main definitions

* `FurtherNotions.HilbertAction.tableauTerm q t S ν χ`: the contribution of a tableau with the weights
  `χ` of the boxes.

## Main results

* `FurtherNotions.HilbertAction.sum_skewTableau_succ`: a sum over tableaux, by the box with the number
  `1`.
* `FurtherNotions.HilbertAction.chainOperator_single_apply_eq_sum`: the coefficients of the operators.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset YoungDiagram

variable {ν lam μ : YoungDiagram} {N : ℕ}

/-- A numbering of boxes whose numbers decrease is a tableau, if there are not more boxes. -/
theorem exists_skewTableau {f : ℕ → ℕ × ℕ} (hf : ∀ i ∈ Icc 1 N, f i ∈ μ.cells \ ν.cells)
    (hcard : #(μ.cells \ ν.cells) ≤ N)
    (hle : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, f i ≤ f j → j ≤ i) :
    ∃ e : SkewTableau ν μ N, ∀ i, (e.1 i : ℕ × ℕ) = f i := by
  have hinj : Function.Injective fun i : Icc 1 N => (⟨f i, hf i i.2⟩ : ↥(μ.cells \ ν.cells)) :=
    fun i j h => by
      have h : f i = f j := congrArg Subtype.val h
      exact Subtype.ext ((hle j j.2 i i.2 h.ge).antisymm (hle i i.2 j j.2 h.le))
  have hbij := hinj.bijective_of_nat_card_le (by
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe,
      Nat.card_Icc, Nat.add_sub_cancel])
  exact ⟨⟨Equiv.ofBijective _ hbij, fun i j h => hle i i.2 j j.2 h⟩, fun i => rfl⟩

/-- The number of the boxes of a tableau. -/
theorem SkewTableau.card_sdiff (e : SkewTableau ν μ N) : #(μ.cells \ ν.cells) = N := by
  simpa using (Fintype.card_congr e.1).symm

/-- A tableau is continued by a new box with the number `1`. -/
theorem SkewTableau.exists_cons (h : lam ⋖ μ) (hν : ν ≤ lam) (e : SkewTableau ν lam N) :
    ∃ e' : SkewTableau ν μ (N + 1), (∀ h1, (e'.1 ⟨1, h1⟩ : ℕ × ℕ) ∉ lam.cells) ∧
      ∀ i hi hi', (e'.1 ⟨i + 1, hi'⟩ : ℕ × ℕ) = e.1 ⟨i, hi⟩ := by
  obtain ⟨r, hr, hμ, hc, -⟩ := exists_row_of_covBy h
  have hν' := cells_subset_iff.2 hν
  let f : ℕ → ℕ × ℕ := fun i => if hi : i - 1 ∈ Icc 1 N then e.1 ⟨i - 1, hi⟩ else (r, lam.rowLen r)
  have hf1 : f 1 = (r, lam.rowLen r) := dif_neg (by simp)
  have hf2 : ∀ i (hi : i ∈ Icc 1 N), f (i + 1) = e.1 ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hi : ∀ i ∈ Icc 1 (N + 1), i = 1 ∨ ∃ j, j ∈ Icc 1 N ∧ i = j + 1 := fun i hi => by
    have := mem_Icc.1 hi
    by_cases h1 : i = 1
    · exact Or.inl h1
    · exact Or.inr ⟨i - 1, mem_Icc.2 (by omega), by omega⟩
  have hmem : ∀ i (hi : i ∈ Icc 1 N), f (i + 1) ∈ lam.cells ∧ f (i + 1) ∉ ν.cells := fun i hi =>
    hf2 i hi ▸ mem_sdiff.1 (e.1 ⟨i, hi⟩).2
  suffices h : ∃ e' : SkewTableau ν μ (N + 1), ∀ i, (e'.1 i : ℕ × ℕ) = f i by
    obtain ⟨e', he'⟩ := h
    exact ⟨e', fun h1 => by rw [he', hf1]; exact hr, fun i hi hi' => by rw [he', hf2 i hi]⟩
  refine exists_skewTableau ?_ ?_ ?_
  · rintro i hi1
    rw [hμ, mem_sdiff, mem_insert]
    obtain rfl | ⟨j, hj, rfl⟩ := hi i hi1
    · exact ⟨Or.inl hf1, fun h => hr (hν' (hf1 ▸ h))⟩
    · exact ⟨Or.inr (hmem j hj).1, (hmem j hj).2⟩
  · rw [hμ, insert_sdiff_of_notMem _ fun h => hr (hν' h)]
    exact (card_insert_le _ _).trans (by rw [e.card_sdiff])
  · intro i hi1 j hj1 hle
    obtain rfl | ⟨i, hi2, rfl⟩ := hi i hi1
    · obtain rfl | ⟨j, hj2, rfl⟩ := hi j hj1
      · exact le_rfl
      · exact absurd (lam.isLowerSet hle (hmem j hj2).1) (hf1 ▸ hr)
    · obtain rfl | ⟨j, hj2, rfl⟩ := hi j hj1
      · omega
      · rw [hf2 i hi2, hf2 j hj2] at hle
        exact Nat.succ_le_succ (e.2 ⟨i, hi2⟩ ⟨j, hj2⟩ hle)

/-- The box with the number `1` can be removed from a tableau. -/
theorem SkewTableau.exists_tail (hν : ν ≤ μ) (e : SkewTableau ν μ (N + 1)) :
    ∃ lam, lam ⋖ μ ∧ ν ≤ lam ∧ (∀ h1, (e.1 ⟨1, h1⟩ : ℕ × ℕ) ∉ lam.cells) ∧
      ∃ e' : SkewTableau ν lam N,
        ∀ i hi hi', (e'.1 ⟨i, hi⟩ : ℕ × ℕ) = e.1 ⟨i + 1, hi'⟩ := by
  have h1 : 1 ∈ Icc 1 (N + 1) := mem_Icc.2 (by omega)
  have hb := mem_sdiff.1 (e.1 ⟨1, h1⟩).2
  have hmax : ∀ y ∈ μ.cells, (e.1 ⟨1, h1⟩ : ℕ × ℕ) ≤ y → y = e.1 ⟨1, h1⟩ := fun y hy hle => by
    have hy' : y ∈ μ.cells \ ν.cells := mem_sdiff.2 ⟨hy, fun h => hb.2 (ν.isLowerSet hle h)⟩
    have h2 := e.2 ⟨1, h1⟩ (e.1.symm ⟨y, hy'⟩) (by rwa [Equiv.apply_symm_apply])
    have h3 : e.1.symm ⟨y, hy'⟩ = ⟨1, h1⟩ :=
      h2.antisymm (mem_Icc.1 (e.1.symm ⟨y, hy'⟩).2).1
    rw [← h3, Equiv.apply_symm_apply]
  let lam : YoungDiagram :=
    { cells := μ.cells.erase (e.1 ⟨1, h1⟩)
      isLowerSet := fun y x hxy hy => by
        obtain ⟨h2, h3⟩ := mem_erase.1 hy
        refine mem_erase.2 ⟨?_, μ.isLowerSet hxy h3⟩
        rintro rfl
        exact h2 (hmax y h3 hxy) }
  have hlam : lam.cells = μ.cells.erase (e.1 ⟨1, h1⟩) := rfl
  have hνlam : ν ≤ lam := cells_subset_iff.1 (subset_erase.2 ⟨cells_subset_iff.2 hν, hb.2⟩)
  refine ⟨lam, covBy_iff.2 ⟨cells_subset_iff.1 (erase_subset _ _), (card_erase_add_one hb.1).symm⟩,
    hνlam, fun h => notMem_erase _ _, ?_⟩
  let f : ℕ → ℕ × ℕ := fun i => if hi : i + 1 ∈ Icc 1 (N + 1) then e.1 ⟨i + 1, hi⟩ else 0
  have hf : ∀ i hi, f i = e.1 ⟨i + 1, hi⟩ := fun i hi => dif_pos hi
  have hi : ∀ i ∈ Icc 1 N, i + 1 ∈ Icc 1 (N + 1) := fun i hi => by
    have := mem_Icc.1 hi
    exact mem_Icc.2 (by omega)
  suffices h : ∃ e' : SkewTableau ν lam N, ∀ i, (e'.1 i : ℕ × ℕ) = f i by
    obtain ⟨e', he'⟩ := h
    exact ⟨e', fun i hi hi' => by rw [he', hf]⟩
  refine exists_skewTableau (fun i hi1 => ?_) ?_ fun i hi1 j hj1 hle => ?_
  · rw [hf i (hi i hi1), hlam, mem_sdiff, mem_erase]
    have h2 := mem_sdiff.1 (e.1 ⟨i + 1, hi i hi1⟩).2
    refine ⟨⟨fun h3 => ?_, h2.1⟩, h2.2⟩
    have := congrArg Subtype.val (e.1.injective (Subtype.ext h3))
    have := mem_Icc.1 hi1
    simp only at *
    omega
  · rw [hlam, erase_sdiff_comm, card_erase_of_mem (e.1 ⟨1, h1⟩).2, e.card_sdiff, Nat.add_sub_cancel]
  · rw [hf i (hi i hi1), hf j (hi j hj1)] at hle
    exact Nat.le_of_succ_le_succ (e.2 ⟨i + 1, hi i hi1⟩ ⟨j + 1, hi j hj1⟩ hle)

/-- Two tableaux with the same boxes are equal. -/
theorem SkewTableau.ext_box {e e' : SkewTableau ν μ N}
    (h : ∀ i, (e.1 i : ℕ × ℕ) = e'.1 i) : e = e' :=
  Subtype.ext (Equiv.ext fun i => Subtype.ext (h i))

variable {K : Type*} [Field K] (q t : K)

/-- The weights of the boxes of a tableau. -/
theorem SkewTableau.weight_of_mem (e : SkewTableau ν μ N) {i : ℕ} (hi : i ∈ Icc 1 N) :
    e.weight q t i = boxWeight q t (e.1 ⟨i, hi⟩) :=
  dif_pos hi

open Classical in
/-- **The sum over the tableaux by the box with the number `1`**, the last box of the diagram. -/
theorem sum_skewTableau_succ (hν : ν ≤ μ) (F : (ℕ → K) → K) :
    ∑ e : SkewTableau ν μ (N + 1), F (e.weight q t) =
      ∑ lam ∈ μ.lowerCovers with ν ≤ lam, ∑ e : SkewTableau ν lam N,
        F (Function.update (fun i => e.weight q t (i - 1)) 1 (addedWeight q t lam μ)) := by
  have hp : ∀ p ∈ (μ.lowerCovers.filter (ν ≤ ·)).sigma fun lam =>
      (univ : Finset (SkewTableau ν lam N)), p.1 ⋖ μ ∧ ν ≤ p.1 := fun p hp => by
    have := mem_filter.1 (mem_sigma.1 hp).1
    exact ⟨mem_lowerCovers_iff_covBy.1 this.1, this.2⟩
  have h1 : 1 ∈ Icc 1 (N + 1) := mem_Icc.2 (by omega)
  -- the box with the number `1` is the new one
  have hnew : ∀ {lam : YoungDiagram}, lam ⋖ μ → ∀ {b : ℕ × ℕ}, b ∈ μ.cells → b ∉ lam.cells →
      μ.cells \ lam.cells = {b} := fun {lam} h b hb hb' => by
    obtain ⟨r, hr, hμ, -⟩ := exists_row_of_covBy h
    rw [hμ, mem_insert] at hb
    rw [hμ, ← hb.resolve_right hb', insert_sdiff_cancel hb']
  choose f hf1 hf2 using fun p hp' => SkewTableau.exists_cons (hp p hp').1 (hp p hp').2 p.2
  rw [sum_sigma']
  refine (sum_bij f (fun _ _ => mem_univ _) ?_ ?_ ?_).symm
  · rintro ⟨l₁, e₁⟩ h₁ ⟨l₂, e₂⟩ h₂ heq
    have hb := (mem_sdiff.1 ((f ⟨l₁, e₁⟩ h₁).1 ⟨1, h1⟩).2).1
    have hb₁ := hf1 ⟨l₁, e₁⟩ h₁ h1
    have hb₂ := hf1 ⟨l₂, e₂⟩ h₂ h1
    rw [← heq] at hb₂
    obtain rfl : l₁ = l₂ := YoungDiagram.ext (by
      rw [← Finset.sdiff_sdiff_eq_self (cells_subset_iff.2 (hp _ h₁).1.le), hnew (hp _ h₁).1 hb hb₁,
        ← hnew (hp _ h₂).1 hb hb₂, Finset.sdiff_sdiff_eq_self (cells_subset_iff.2 (hp _ h₂).1.le)])
    congr 1
    refine SkewTableau.ext_box fun i => ?_
    have hi : (i : ℕ) + 1 ∈ Icc 1 (N + 1) := mem_Icc.2 (by have := mem_Icc.1 i.2; omega)
    exact (hf2 _ h₁ i i.2 hi).symm.trans ((congrArg (fun e : SkewTableau ν μ (N + 1) =>
      (e.1 ⟨i + 1, hi⟩ : ℕ × ℕ)) heq).trans (hf2 _ h₂ i i.2 hi))
  · intro e _
    obtain ⟨lam, h, hlam, hb, e', he'⟩ := e.exists_tail hν
    have hmem : (⟨lam, e'⟩ : Σ lam, SkewTableau ν lam N) ∈
        (μ.lowerCovers.filter (ν ≤ ·)).sigma fun lam => (univ : Finset (SkewTableau ν lam N)) :=
      mem_sigma.2 ⟨mem_filter.2 ⟨mem_lowerCovers_iff_covBy.2 h, hlam⟩, mem_univ _⟩
    refine ⟨_, hmem, SkewTableau.ext_box fun i => ?_⟩
    obtain ⟨i, hi⟩ := i
    by_cases hi1 : i = 1
    · subst hi1
      have h2 := mem_sdiff.2 ⟨(mem_sdiff.1 ((f _ hmem).1 ⟨1, h1⟩).2).1, hf1 _ hmem h1⟩
      rwa [hnew h (mem_sdiff.1 (e.1 ⟨1, h1⟩).2).1 (hb h1), mem_singleton] at h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := mem_Icc.1 hi; omega⟩
      have hj : j ∈ Icc 1 N := mem_Icc.2 (by have := mem_Icc.1 hi; omega)
      exact (hf2 _ hmem j hj hi).trans (he' j hj hi)
  · intro p hp'
    congr 1
    funext i
    rcases eq_or_ne i 1 with rfl | hi1
    · rw [Function.update_self, SkewTableau.weight_of_mem _ _ _ h1, addedWeight,
        hnew (hp p hp').1 (mem_sdiff.1 ((f p hp').1 ⟨1, h1⟩).2).1 (hf1 p hp' h1), prod_singleton,
        boxWeight]
    · rw [Function.update_of_ne hi1]
      by_cases hi : i ∈ Icc 1 (N + 1)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := mem_Icc.1 hi; omega⟩
        have hj : j ∈ Icc 1 N := mem_Icc.2 (by have := mem_Icc.1 hi; omega)
        rw [Nat.add_sub_cancel, SkewTableau.weight_of_mem _ _ _ hj,
          SkewTableau.weight_of_mem _ _ _ hi, hf2 p hp' j hj hi]
      · rw [SkewTableau.weight, SkewTableau.weight, dif_neg hi, dif_neg fun h => hi ?_]
        have := mem_Icc.1 h
        exact mem_Icc.2 (by omega)

/-- The contribution of a tableau to the matrix coefficients, with the exponents of a list. -/
def tableauTerm (S : List ℤ) (ν : YoungDiagram) (χ : ℕ → K) : K :=
  ((∏ i ∈ Icc 1 S.length, χ i ^ (S.getD (i - 1) 0 - 1) * (q * t * χ i - 1)) /
      ∏ i ∈ Ico 1 S.length, (1 - q * t * (χ (i + 1) / χ i))) *
    (∏ i ∈ Icc 1 S.length, ∏ j ∈ Ioc i S.length, (shuffleFactor q t (χ j / χ i))⁻¹) *
    ∏ i ∈ Icc 1 S.length, ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / χ i))⁻¹

/-- The first factor of a product. -/
theorem prod_Icc_one_succ (f : ℕ → K) (N : ℕ) :
    ∏ i ∈ Icc 1 (N + 1), f i = f 1 * ∏ i ∈ Icc 1 N, f (i + 1) := by
  rw [← mul_prod_Ioc_eq_prod_Icc (Nat.le_add_left 1 N), ← Icc_add_one_left_eq_Ioc,
    ← map_add_right_Icc, prod_map]
  rfl

/-- The contribution of a tableau by the box with the number `1`. -/
theorem tableauTerm_cons (s s' : ℤ) (S : List ℤ) (ν : YoungDiagram) (χ : ℕ → K) (a : K) :
    tableauTerm q t (s :: s' :: S) ν (Function.update (fun i => χ (i - 1)) 1 a) =
      a ^ (s - 1) * (q * t * a - 1) *
        ((∏ j ∈ Icc 1 (S.length + 1), (shuffleFactor q t (χ j / a))⁻¹) *
          ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / a))⁻¹) *
        (tableauTerm q t (s' :: S) ν χ / (1 - q * t * (χ 1 / a))) := by
  have h1 : Function.update (fun i => χ (i - 1)) 1 a 1 = a := Function.update_self ..
  have h2 : ∀ i ∈ Icc 1 (S.length + 1), Function.update (fun i => χ (i - 1)) 1 a (i + 1) = χ i :=
    fun i hi => by
      have := mem_Icc.1 hi
      rw [Function.update_of_ne (by omega), Nat.add_sub_cancel]
  generalize Function.update (fun i => χ (i - 1)) 1 a = χ' at *
  have h3 : ∏ i ∈ Ico 1 (S.length + 1 + 1), (1 - q * t * (χ' (i + 1) / χ' i)) =
      (1 - q * t * (χ 1 / a)) * ∏ i ∈ Ico 1 (S.length + 1), (1 - q * t * (χ (i + 1) / χ i)) := by
    rw [prod_eq_prod_Ico_succ_bot (by omega), h1, h2 1 (mem_Icc.2 (by omega)), ← prod_Ico_add']
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    have := mem_Ico.1 hi
    rw [h2 (i + 1) (mem_Icc.2 (by omega)), h2 i (mem_Icc.2 (by omega))]
  have h4 : ∀ i, ∏ j ∈ Ioc (i + 1) (S.length + 1 + 1), (shuffleFactor q t (χ' j / χ' (i + 1)))⁻¹ =
      ∏ j ∈ Ioc i (S.length + 1), (shuffleFactor q t (χ j / χ' (i + 1)))⁻¹ := fun i => by
    rw [← map_add_right_Ioc, prod_map]
    refine prod_congr rfl fun j hj => ?_
    have := mem_Ioc.1 hj
    rw [addRightEmbedding_apply, h2 j (mem_Icc.2 (by omega))]
  have h5 : ∏ i ∈ Icc 1 (S.length + 1), χ' (i + 1) ^ ((s :: s' :: S).getD (i + 1 - 1) 0 - 1) *
      (q * t * χ' (i + 1) - 1) =
      ∏ i ∈ Icc 1 (S.length + 1), χ i ^ ((s' :: S).getD (i - 1) 0 - 1) * (q * t * χ i - 1) :=
    prod_congr rfl fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := mem_Icc.1 hi; omega⟩
      rw [h2 _ hi, Nat.add_sub_cancel, Nat.add_sub_cancel, List.getD_cons_succ]
  have h6 : ∏ i ∈ Icc 1 (S.length + 1), ∏ j ∈ Ioc (i + 1) (S.length + 1 + 1),
      (shuffleFactor q t (χ' j / χ' (i + 1)))⁻¹ =
      ∏ i ∈ Icc 1 (S.length + 1), ∏ j ∈ Ioc i (S.length + 1), (shuffleFactor q t (χ j / χ i))⁻¹ :=
    prod_congr rfl fun i hi => by rw [h4, h2 i hi]
  have h7 : ∏ i ∈ Icc 1 (S.length + 1), ∏ b ∈ ν.cells,
      (shuffleFactor q t (boxWeight q t b / χ' (i + 1)))⁻¹ =
      ∏ i ∈ Icc 1 (S.length + 1), ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / χ i))⁻¹ :=
    prod_congr rfl fun i hi => by rw [h2 i hi]
  have h8 := h4 0
  rw [zero_add, h1, ← Icc_add_one_left_eq_Ioc 0, zero_add] at h8
  rw [tableauTerm, tableauTerm, List.length_cons, List.length_cons,
    prod_Icc_one_succ _ (S.length + 1), prod_Icc_one_succ _ (S.length + 1),
    prod_Icc_one_succ _ (S.length + 1), h3, h5, h6, h7, h1, h8, Nat.sub_self, List.getD_cons_zero]
  generalize 1 - q * t * (χ 1 / a) = d
  ring

variable {q t}

/-- The boxes of a diagram are those of the smaller one and those of a tableau. -/
theorem SkewTableau.prod_cells (hν : ν ≤ μ) (e : SkewTableau ν μ N) (f : K → K) :
    ∏ b ∈ μ.cells, f (boxWeight q t b) =
      (∏ i ∈ Icc 1 N, f (e.weight q t i)) * ∏ b ∈ ν.cells, f (boxWeight q t b) := by
  rw [← prod_sdiff (cells_subset_iff.2 hν), ← prod_coe_sort (μ.cells \ ν.cells),
    ← prod_coe_sort (Icc 1 N), Fintype.prod_equiv e.1]
  exact fun i => by rw [e.weight_of_mem q t i.2]

variable [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])

include hqt

/-- The weights of the boxes do not vanish. -/
theorem addedWeight_ne_zero (ν μ : YoungDiagram) : addedWeight q t ν μ ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ =>
    mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 0)) (pow_ne_zero _ (hqt.ne_zero 1))

open Classical in
/-- The coefficients of the chains as sums over tableaux, by the last box. -/
theorem chainVector_apply (s : ℤ) (S : List ℤ) {lam μ : YoungDiagram} (h : lam ⋖ μ) :
    chainVector q t ν (s :: S) (lam, μ) = if ν ≤ lam then
      (q * (q * t - 1))⁻¹ ^ (S.length + 1) * (tangentClass q t ν / tangentClass q t μ) *
        ∑ e : SkewTableau ν lam S.length, tableauTerm q t (s :: S) ν
          (Function.update (fun i => e.weight q t (i - 1)) 1 (addedWeight q t lam μ)) else 0 := by
  induction S generalizing s lam μ with
  | nil =>
    rw [chainVector_singleton_apply]
    by_cases hν : lam = ν
    · subst hν
      have hsub : Subsingleton (SkewTableau lam lam ([] : List ℤ).length) :=
        ⟨fun e e' => SkewTableau.ext_box fun i => absurd i.2 (by simp)⟩
      obtain ⟨e, -⟩ := exists_skewTableau (ν := lam) (μ := lam) (N := ([] : List ℤ).length)
        (f := fun _ => 0) (by simp) (by simp) (by simp)
      rw [if_pos ⟨rfl, h⟩, if_pos le_rfl, Fintype.sum_subsingleton _ e, coverFactor_eq hqt h,
        tableauTerm]
      simp only [List.length_cons, List.length_nil, zero_add, Icc_self, Ico_self, Ioc_self,
        prod_singleton, prod_empty, Function.update_self, Nat.sub_self, List.getD_cons_zero,
        div_one, mul_one, pow_one, zpow_sub_one₀ (addedWeight_ne_zero hqt lam μ)]
      ring
    · rw [if_neg fun h => hν h.1]
      split_ifs with h'
      · have : IsEmpty (SkewTableau ν lam ([] : List ℤ).length) := ⟨fun e => hν (le_antisymm
          (cells_subset_iff.1 (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 e.card_sdiff))) h')⟩
        rw [univ_eq_empty, sum_empty, mul_zero]
      · rfl
  | cons s' S ih =>
    have ha := addedWeight_ne_zero hqt lam μ
    rw [chainVector_cons_apply, if_pos h, coverFactor_eq hqt h]
    generalize addedWeight q t lam μ = a at *
    have hsum : ∑ κ ∈ lam.lowerCovers, chainVector q t ν (s' :: S) (κ, lam) /
        (1 - q * t * (addedWeight q t κ lam / a)) =
        (q * (q * t - 1))⁻¹ ^ (S.length + 1) * (tangentClass q t ν / tangentClass q t lam) *
        ∑ κ ∈ lam.lowerCovers with ν ≤ κ, ∑ e : SkewTableau ν κ S.length,
          tableauTerm q t (s' :: S) ν
            (Function.update (fun i => e.weight q t (i - 1)) 1 (addedWeight q t κ lam)) /
            (1 - q * t * (addedWeight q t κ lam / a)) := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun κ hκ => ?_
      rw [ih s' (mem_lowerCovers_iff_covBy.1 hκ)]
      split_ifs
      · rw [mul_div_assoc, sum_div]
      · rw [zero_div, mul_zero]
    rw [hsum]
    split_ifs with hν
    · have h1 : ∀ e : SkewTableau ν lam (S.length + 1),
          tableauTerm q t (s :: s' :: S) ν (Function.update (fun i => e.weight q t (i - 1)) 1 a) =
          a ^ (s - 1) * (q * t * a - 1) *
            (∏ b ∈ lam.cells, (shuffleFactor q t (boxWeight q t b / a))⁻¹) *
            (tableauTerm q t (s' :: S) ν (e.weight q t) /
              (1 - q * t * (e.weight q t 1 / a))) := fun e => by
        rw [tableauTerm_cons, e.prod_cells hν fun x => (shuffleFactor q t (x / a))⁻¹]
      rw [List.length_cons, sum_congr rfl fun e _ => h1 e, ← mul_sum, sum_skewTableau_succ q t hν
        fun χ => tableauTerm q t (s' :: S) ν χ / (1 - q * t * (χ 1 / a))]
      simp only [Function.update_self]
      have hg : tangentClass q t lam ≠ 0 := cotangentFactor_ne_zero hqt lam lam
      have hgg : tangentClass q t ν / tangentClass q t μ =
          tangentClass q t ν / tangentClass q t lam * (tangentClass q t lam / tangentClass q t μ) :=
        (div_mul_div_cancel₀ hg).symm
      rw [zpow_sub_one₀ ha, pow_succ _ (S.length + 1), hgg]
      ring
    · rw [filter_false_of_mem fun κ hκ h' => hν (h'.trans (mem_lowerCovers_iff_covBy.1 hκ).le),
        sum_empty, mul_zero, mul_zero]

open Classical in
/-- **The coefficients of the operator that adds boxes one after the other** are sums over the
standard Young tableaux. -/
theorem chainOperator_single_apply_eq_sum {S : List ℤ} (hS : S ≠ []) (ν μ : YoungDiagram) :
    chainOperator q t S (Finsupp.single ν 1) μ = if ν ≤ μ then
      (q * (q * t - 1))⁻¹ ^ S.length * (tangentClass q t ν / tangentClass q t μ) *
        ∑ e : SkewTableau ν μ S.length, tableauTerm q t S ν (e.weight q t) else 0 := by
  obtain ⟨s, S, rfl⟩ := List.exists_cons_of_ne_nil hS
  have h1 : ∀ lam ∈ μ.lowerCovers, chainVector q t ν (s :: S) (lam, μ) = _ := fun lam h =>
    chainVector_apply hqt s S (mem_lowerCovers_iff_covBy.1 h)
  rw [chainOperator_single_apply, sum_congr rfl h1, ← sum_filter, List.length_cons]
  split_ifs with hν
  · rw [sum_skewTableau_succ q t hν, mul_sum]
  · rw [filter_false_of_mem fun κ hκ h' => hν (h'.trans (mem_lowerCovers_iff_covBy.1 hκ).le),
      sum_empty]

end FurtherNotions.HilbertAction

end
