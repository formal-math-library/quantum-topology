/-
The label sets of the orthogonal fusion categories in terms of the weights of `SO(2n+1)`.
-/
import Canon.Lemmas.BMW.FusionAlcove
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Labelling
import Canon.Lemmas.KazhdanWenzl.VectorFusion.OddWeights

/-!
# Label sets and weights

* `TubaWenzl.IsLabelSetB`: the diagrams of a set are the weights of `SO(2n+1)` in an alcove with a
  parity, and the one-box rule is the rule of the vector representation together with the change of
  the parity.
* `TubaWenzl.exists_isLabelSetB_completedLabels`: the completed label set of `O(2n+1)` is one.
* `TubaWenzl.exists_isLabelSetB`: for each of the two kinds of alcoves there is such a label set.
-/

open BWMAlgebra YoungDiagram

namespace TubaWenzl

variable {n : ℕ} {μ ν : YoungDiagram}

/-- The rows of the restriction are the entries of the weight. -/
theorem restrictedRow_eq_oddWeight (h : μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1) (i : Fin n) :
    (restrictedRow (2 * n + 1) μ i : ℤ) = oddWeight n μ i := by
  have h1 := @rowLen_opposite _ _ h i
  have h2 := μ.rowLen_anti i (2 * n - i) (by omega)
  have h3 : (i : ℕ) < μ.colLen 0 ↔ 0 < μ.rowLen i := by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
  have h4 : 2 * n - i < μ.colLen 0 ↔ 0 < μ.rowLen (2 * n - i) := by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
  rw [restrictedRow, oddWeight]
  split_ifs <;> omega

/-- The diagrams whose weight has its first entry bounded. -/
theorem mem_orthoSymplecticLabels_iff_oddWeight {M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    μ ∈ orthoSymplecticLabels (2 * n + 1) M ↔
      μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1 ∧ oddWeight n μ ∈ weightsB n false M := by
  refine and_congr_right fun h => ?_
  have h1 := rowLen_eq h ⟨0, hn⟩
  have h2 := rowLen_middle_le h
  constructor
  · intro hr
    refine ⟨fun i j hij => ⟨oddWeight_nonneg j, oddWeight_anti hij⟩,
      fun i j hi => ⟨fun h => absurd h (by decide), ?_⟩⟩
    obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi
    simp only [] at h1
    omega
  · intro hx
    have := (hx.2 ⟨0, hn⟩ ⟨0, hn⟩ rfl).2
    simp only [] at h1
    omega

/-- The diagrams in the alcove are those whose weight is. -/
theorem inAlcove_iff_oddWeight {M : ℕ} (hn : 1 ≤ n) :
    IsAlcoveDiagram (.orthogonal (2 * n + 1)) (2 * n - 1 + M) μ ↔
      μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1 ∧ oddWeight n μ ∈ weightsB n true M := by
  refine and_congr_right fun h => ?_
  have h0 : (restrictedRow (2 * n + 1) μ 0 : ℤ) = _ := restrictedRow_eq_oddWeight h ⟨0, hn⟩
  constructor
  · intro hr
    refine ⟨fun i j hij => ⟨oddWeight_nonneg j, oddWeight_anti hij⟩, fun i j hi => ?_⟩
    obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi
    refine ⟨fun _ hj => ?_, by omega⟩
    have h1 := restrictedRow_eq_oddWeight h j
    rw [hj] at h1
    omega
  · intro hx
    have h2 := hx.2 ⟨0, hn⟩
    rcases eq_or_lt_of_le hn with rfl | hn
    · have := (h2 ⟨0, hn⟩ rfl).2
      have h1 : restrictedRow (2 * 1 + 1) μ 1 = 0 := restrictedRow_eq_zero μ (by omega)
      omega
    · have := (h2 ⟨1, hn⟩ rfl).1 rfl rfl
      have h1 : (restrictedRow (2 * n + 1) μ 1 : ℤ) = _ := restrictedRow_eq_oddWeight h ⟨1, hn⟩
      omega

/-- The weights at which tensoring with the vector representation of `SO(2n+1)` has a summand of the
same weight: no entry is zero, and for `SO(3)` the last weight of the first kind of alcove is
excluded. -/
def loopsB (n : ℕ) (two : Bool) (M : ℕ) : Set (Fin n → ℤ) :=
  {x | (∀ i, x i ≠ 0) ∧ (n = 1 → two = true → ∀ i, x i ≠ M)}

/-- The set `S` consists of the diagrams whose images under `σ` are diagrams of `O(2n+1)` with
weights in the alcove, and the one-box rule on `S` is the rule of the vector representation together
with the change of the parity.  Small diagrams are their own images. -/
structure IsLabelSetB (n : ℕ) (two : Bool) (M : ℕ) (S : Set YoungDiagram)
    (σ : Equiv.Perm YoungDiagram) : Prop where
  /-- The diagrams of the set. -/
  mem_iff : ∀ μ, μ ∈ S ↔ (σ μ).colLen 0 + (σ μ).colLen 1 ≤ 2 * n + 1 ∧
    oddWeight n (σ μ) ∈ weightsB n two M
  /-- The one-box rule. -/
  adjacent_iff : ∀ μ ∈ S, ∀ ν ∈ S, Adjacent μ ν ↔ Odd ((σ μ).card + (σ ν).card) ∧
    (oddWeight n (σ ν) = oddWeight n (σ μ) ∧ oddWeight n (σ μ) ∈ loopsB n two M ∨
      ∃ i, oddWeight n (σ ν) = oddWeight n (σ μ) + Pi.single i 1 ∨
        oddWeight n (σ ν) = oddWeight n (σ μ) - Pi.single i 1)
  /-- Small diagrams. -/
  small : ∀ μ, μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1 → μ.rowLen 0 ≤ 2 →
    μ.rowLen 0 + μ.rowLen 1 ≤ 3 → μ ∈ S ∧ σ μ = μ

/-- The completed label set of `O(2n+1)` belongs to the first kind of alcove. -/
theorem exists_isLabelSetB_completedLabels {M : ℕ} (hn : 1 ≤ n) (hM' : 3 ≤ M) :
    ∃ σ : Equiv.Perm YoungDiagram, IsLabelSetB n true M (completedLabels (2 * n + 1) M) σ := by
  have hm : 3 ≤ 2 * n + 1 := by omega
  have hl : 2 * n + 1 < 2 * n - 1 + M := by omega
  have hML : 2 * n - 1 + M + 2 - (2 * n + 1) = M := by omega
  set σ := hookSwap (2 * n + 1) (2 * n - 1 + M) with hσ
  have hσσ : ∀ μ, σ (σ μ) = μ := fun μ => by
    classical exact DFunLike.congr_fun (Equiv.swap_swap _ _) μ
  have hmem : ∀ μ, μ ∈ completedLabels (2 * n + 1) M ↔
      IsAlcoveDiagram (.orthogonal (2 * n + 1)) (2 * n - 1 + M) (σ μ) := fun μ => by
    have := hookSwap_mem_completedLabels_iff (x := σ μ) hm hl
    rwa [← hσ, hσσ, hML] at this
  refine ⟨σ, fun μ => (hmem μ).trans (inAlcove_iff_oddWeight hn), fun μ hμ ν hν => ?_,
    fun μ h h0 h1 => ?_⟩
  · have h1 := (hmem μ).1 hμ
    have h2 := (hmem ν).1 hν
    have h3 := fusionAdj_orthogonal_iff (x := σ μ) (y := σ ν) hm hl
    rw [Supplements.fusionAdj_iff_alcove, ← hσ, hσσ, hσσ, hML] at h3
    have h5 : Adjacent μ ν ↔ Adjacent (σ μ) (σ ν) ∧ ¬(2 * n + 1 = 3 ∧
        restrictedRow 3 (σ μ) 0 = 2 * n - 1 + M - 1 ∧
        restrictedRow 3 (σ ν) 0 = 2 * n - 1 + M - 1) := by
      rw [← ClassicalGroup.orthogonal_inj]
      exact ⟨fun h => (h3.2 ⟨hμ, hν, h⟩).2.2, fun h => (h3.1 ⟨h1, h2, h⟩).2.2⟩
    have top : ∀ μ, μ.colLen 0 + μ.colLen 1 ≤ 2 * n + 1 → n = 1 →
        (restrictedRow 3 μ 0 = 2 * n - 1 + M - 1 ↔ ∀ i, oddWeight n μ i = M) := fun μ h hn1 => by
      subst hn1
      have h6 : (restrictedRow 3 μ 0 : ℤ) = _ := restrictedRow_eq_oddWeight h ⟨0, hn⟩
      rw [Fin.forall_fin_one]
      change _ ↔ oddWeight 1 μ ⟨0, hn⟩ = M
      omega
    rw [h5, adjacent_iff_oddWeight h1.1 h2.1, and_assoc]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨⟨h, h0⟩ | h, ht⟩
      · refine Or.inl ⟨h, h0, fun hn1 _ i hi => ht ⟨by omega, (top _ h1.1 hn1).2 fun j => ?_,
          (top _ h2.1 hn1).2 fun j => ?_⟩⟩
        · subst hn1
          rwa [Subsingleton.elim j i]
        · subst hn1
          rwa [h, Subsingleton.elim j i]
      · exact Or.inr h
    · intro h
      refine ⟨h.imp_left (And.imp_right And.left), fun ht => ?_⟩
      have hn1 : n = 1 := by omega
      have h6 := (top _ h1.1 hn1).1 ht.2.1
      have h7 := (top _ h2.1 hn1).1 ht.2.2
      rcases h with ⟨-, h⟩ | ⟨i, h | h⟩
      · exact h.2 hn1 rfl ⟨0, hn⟩ (h6 _)
      · have := congrFun h i
        rw [Pi.add_apply, Pi.single_eq_same, h6, h7] at this
        omega
      · have := congrFun h i
        rw [Pi.sub_apply, Pi.single_eq_same, h6, h7] at this
        omega
  · have := hookSwap_eq_self (x := μ) (ℓ := 2 * n - 1 + M) hm (hML.symm ▸ ⟨h, by omega⟩)
    exact ⟨(orthogonalLabels_subset_completedLabels _ _ ⟨h, by omega⟩), this⟩

/-- **Label sets and weights.**  Each kind of alcove of `SO(2n+1)` has a label set. -/
theorem exists_isLabelSetB {M : ℕ} (hn : 1 ≤ n) {two : Bool} (hM : (if two then 3 else 2) ≤ M) :
    ∃ (S : Set YoungDiagram) (σ : Equiv.Perm YoungDiagram),
      (3 ≤ M ∧ S = completedLabels (2 * n + 1) M ∨ S = orthoSymplecticLabels (2 * n + 1) M) ∧
        IsLabelSetB n two M S σ := by
  cases two with
  | false =>
    have hM' : 2 ≤ M := hM
    refine ⟨orthoSymplecticLabels (2 * n + 1) M, 1, Or.inr rfl,
      ⟨fun μ => mem_orthoSymplecticLabels_iff_oddWeight hn (by omega), fun μ hμ ν hν => ?_,
        fun μ h h0 _ => ⟨⟨h, h0.trans hM'⟩, rfl⟩⟩⟩
    refine (adjacent_iff_oddWeight hμ.1 hν.1).trans (and_congr_right fun _ => or_congr_left
      (and_congr_right fun _ => ⟨fun h => ⟨h, fun _ h => absurd h (by decide)⟩, And.left⟩))
  | true =>
    obtain ⟨σ, hσ⟩ := exists_isLabelSetB_completedLabels hn hM
    exact ⟨_, σ, Or.inl ⟨hM, rfl⟩, hσ⟩

end TubaWenzl
