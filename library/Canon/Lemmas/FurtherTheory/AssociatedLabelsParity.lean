/-
The parities left out by the equivalences between labels and associated fusion categories.
-/
import Canon.Lemmas.FurtherTheory.AssociatedLabels

/-!
# Associated fusion categories and labels: the remaining parities

The ortho-symplectic set of an even column bound labels no category, and the orthogonal set of an
odd column bound and an even row bound is that of the group of the row bound, its diagrams
transposed. So every set of section 6.2 of Tuba and Wenzl is the ring of an associated category
or of none.

* `FurtherTheory.not_labelling_orthoSymplectic_of_even`
* `FurtherTheory.orthogonal_associated_iff_of_even_second`
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl TubaWenzl
  FurtherTheory.AssociatedFusion

namespace FurtherTheory

universe v u

/-- Transposing exchanges the two bounds of the completed set. -/
theorem preimage_transpose_completedLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    YoungDiagram.transpose ⁻¹' completedLabels N M = completedLabels M N := by
  have h : (extraLabel M N).transpose = extraLabel N M := by
    refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk, extraLabel,
      mem_hookCorner]
    omega
  have hS : YoungDiagram.transpose ⁻¹' orthogonalLabels N M = orthogonalLabels M N := by
    rw [← labelSet_true_true, ← labelSet_true_true, preimage_transpose_labelSet]
  rw [completedLabels_eq_insert hN hM, completedLabels_eq_insert hM hN, ← hS]
  ext μ
  simp only [Set.mem_preimage, Set.mem_insert_iff, ← h, YoungDiagram.transpose_eq_iff]

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
  [IsTensor ℂ C] {N M : ℕ}

/-- For even `N` the ortho-symplectic set labels no braided category. -/
theorem not_labelling_orthoSymplectic_of_even (hN : 3 ≤ N) (hev : Even N) (hM : 2 ≤ M) :
    ¬ ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (orthoSymplecticLabels N M) Y := by
  rintro ⟨Y, hY⟩
  rw [← labelSet_true_false, ← sectionLabels_false] at hY
  obtain ⟨D, _, _, _, _, _, _, _, _, V, q, r, l, hl, hb, hb', -⟩ :=
    hasBoundModel_of_labelling (le_trans (by norm_num) hN) hM (fun _ => hN)
      (fun h => by simp at h) hY
  exact Nat.not_odd_iff_even.2 hev (hb.odd_of_symplectic hl hb')

/-- For even `M` the orthogonal set of `N` and `M` is the ring of a category associated with
`O(M)`, its diagrams transposed. -/
theorem orthogonal_associated_iff_of_even_second (hN : 3 ≤ N) (hM : 3 ≤ M) (hev : Even M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (V : D) (q : ℂ),
      IsAssociatedFusionCategory false M q V ∧
      IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧ IsGrothendieckEquivalent D C) ↔
      ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (completedLabels N M) Y := by
  have h := orthogonal_associated_iff (C := C) hM hN (Or.inl hev)
  rw [show M + N - 2 = N + M - 2 by omega] at h
  refine h.trans ⟨?_, ?_⟩ <;> rintro ⟨Y, hY⟩ <;> refine ⟨fun μ => Y μ.transpose, ?_⟩
  · rw [← preimage_transpose_completedLabels hM hN]
    exact hY.transpose
  · rw [← preimage_transpose_completedLabels hN hM]
    exact hY.transpose

end FurtherTheory
