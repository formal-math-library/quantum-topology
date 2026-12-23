/-
The barycentric subdivision of a complex of polytopes.
-/
import Canon.Lemmas.Links3.Convex.FaceChain
import Canon.Published3.Convex.PolytopalComplex

/-!
# Cells of polytopal complexes

The cells of a complex of polytopes meet in faces, so the points of the complex correspond to the
weights on chains of cells.

## Main results

* `Published3.IsPolytopalComplex.isExposed_cells`: two cells meet in a face.
* `Published3.IsPolytopalComplex.bijOn_chainPoint`: each point has one system of weights.
* `Published3.isCompact_chainWeights`: the weights on chains of a finite set are compact.
-/

open Set

namespace Published3

/-- The weights on chains of a finite partially ordered set. -/
theorem mem_chainWeights_iff {Q : Type*} [PartialOrder Q] [Fintype Q] {w : Q → ℝ} :
    w ∈ chainWeights Q ↔ (∀ x, 0 ≤ w x) ∧ (∀ x y, w x ≠ 0 → w y ≠ 0 → x ≤ y ∨ y ≤ x) ∧
      ∑ x, w x = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun x y hx hy => ?_, h.2.2⟩,
    fun h => ⟨toFinite _, fun x hx y hy _ => h.1 x y hx hy, h.2⟩⟩
  exact h.2.1.total hx hy

/-- The weights on chains of a finite partially ordered set are a compact space. -/
theorem isCompact_chainWeights {Q : Type*} [PartialOrder Q] [Finite Q] :
    IsCompact (chainWeights Q) := by
  have := Fintype.ofFinite Q
  refine (isCompact_stdSimplex ℝ Q).of_isClosed_subset ?_ fun w hw => ?_
  · have : chainWeights Q = (⋂ x, {w | 0 ≤ w x}) ∩
        (⋂ x, ⋂ y, {w | (w x = 0 ∨ w y = 0) ∨ (x ≤ y ∨ y ≤ x)}) ∩ {w | ∑ x, w x = 1} := by
      ext w
      simp only [mem_chainWeights_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
      refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun x y => ?_
      tauto
    rw [this]
    refine ((isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => ?_)).inter
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
    exact ((isClosed_eq (continuous_apply x) continuous_const).union
      (isClosed_eq (continuous_apply y) continuous_const)).union isClosed_const
  · rw [mem_chainWeights_iff] at hw
    exact ⟨hw.1, hw.2.2⟩

/-- The mean of finitely many centres depends continuously on the weights. -/
theorem continuous_chainPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (Set E)} [Finite A] : Continuous (chainPoint : (A → ℝ) → E) := by
  have := Fintype.ofFinite A
  have : (chainPoint : (A → ℝ) → E) = fun w => ∑ F : A, w F • polytopeCentre (F : Set E) :=
    funext fun w => finsum_eq_sum_of_fintype _
  rw [this]
  exact continuous_finsetSum _ fun F _ => (continuous_apply F).smul continuous_const

/-- A sum over a set of which only a finite part counts. -/
theorem sum_ite_mem {α M : Type*} [AddCommMonoid M] [DecidableEq α] {A : Set α} [Fintype A]
    {C : Finset α} (hC : ∀ a ∈ C, a ∈ A) (f : α → M) :
    ∑ a : A, (if (a : α) ∈ C then f a else 0) = ∑ a ∈ C, f a := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_subtype_of_mem f hC]
  congr 1
  ext a
  simp

namespace IsPolytopalComplex

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ι → Set E}
  (hP : IsPolytopalComplex P)
include hP

/-- A cell is a polytope. -/
theorem isPolytope_cell {F : Set E} (hF : F ∈ polytopeCells P) :
    ∃ s : Finset E, s.Nonempty ∧ F = convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨hne, i, hi⟩ := hF
  obtain ⟨s, -, hs⟩ := hP.isPolytope i
  rw [hs] at hi
  have hFs : F = convexHull ℝ (s.filter (· ∈ F) : Set E) := by
    rw [Finset.coe_filter]
    exact Polytope.eq_convexHull_inter hi
  refine ⟨_, ?_, hFs⟩
  rwa [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), ← hFs]

/-- Two cells meet in a face of each. -/
theorem isExposed_cells {F G : Set E} (hF : F ∈ polytopeCells P) (hG : G ∈ polytopeCells P) :
    IsExposed ℝ F (F ∩ G) := by
  obtain ⟨-, i, hi⟩ := hF
  obtain ⟨-, j, hj⟩ := hG
  have hM := hP.isExposed_inter i j
  have hM' := hP.isExposed_inter j i
  rw [inter_comm] at hM'
  have h1 : IsExposed ℝ (P i ∩ P j) (G ∩ (P i ∩ P j)) :=
    (hj.inter hM').mono inter_subset_right inter_subset_right
  have h2 : IsExposed ℝ (P i) (G ∩ (P i ∩ P j)) := by
    obtain ⟨s, -, hs⟩ := hP.isPolytope i
    rw [hs] at hM h1 ⊢
    exact Polytope.isExposed_trans hM h1
  have h3 : F ∩ (G ∩ (P i ∩ P j)) = F ∩ G := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hi.subset h.1, hj.subset h.2⟩⟩
  exact (h3 ▸ hi.inter h2).mono hi.subset inter_subset_left

/-- A finite complex has finitely many cells. -/
theorem finite_cells [Finite ι] : (polytopeCells P).Finite := by
  refine (finite_iUnion fun i => ?_ : (⋃ i, {F | IsExposed ℝ (P i) F}).Finite).subset
    fun F hF => mem_iUnion.2 hF.2
  obtain ⟨s, -, hs⟩ := hP.isPolytope i
  rw [hs]
  exact Polytope.finite_isExposed s

/-- Every point of a cell is a mean of the centres of a chain of cells in this one. -/
theorem exists_chainPoint_eq [Finite ι] [FiniteDimensional ℝ E] {G : Set E}
    (hG : G ∈ polytopeCells P) {x : E} (hx : x ∈ G) : ∃ w ∈ chainWeights (polytopeCells P),
      (∀ F, w F ≠ 0 → (F : Set E) ⊆ G) ∧ chainPoint w = x := by
  classical
  have := hP.finite_cells.fintype
  obtain ⟨s, hs, hGs⟩ := hP.isPolytope_cell hG
  obtain ⟨-, i, hi⟩ := hG
  obtain ⟨C, w, hne, hC, hch, hw, h1, rfl⟩ := Polytope.exists_chain s hs (hGs ▸ hx)
  rw [← hGs] at hC
  have hcell : ∀ F ∈ C, F ∈ polytopeCells P := fun F hF => ⟨hne F hF, i, by
    obtain ⟨t, -, ht⟩ := hP.isPolytope i
    rw [ht] at hi ⊢
    exact Polytope.isExposed_trans hi (hC F hF)⟩
  have hmem : ∀ F : polytopeCells P, (if (F : Set E) ∈ C then w F else 0) ≠ 0 → (F : Set E) ∈ C :=
    fun F h => by_contra fun hF => h (if_neg hF)
  refine ⟨fun F => if (F : Set E) ∈ C then w F else 0, mem_chainWeights_iff.2 ⟨fun F => ?_,
    fun F G hF hG => hch.total (hmem F hF) (hmem G hG), (sum_ite_mem hcell w).trans h1⟩,
    fun F hF => (hC F (hmem F hF)).subset, ?_⟩
  · split_ifs with h
    · exact hw F h
    · exact le_rfl
  · rw [chainPoint, finsum_eq_sum_of_fintype, ← sum_ite_mem hcell]
    exact Finset.sum_congr rfl fun F _ => by split_ifs <;> simp

/-- **The barycentric subdivision.**  Every point of a finite complex is a mean of the centres of a
chain of cells with a unique system of weights. -/
theorem bijOn_chainPoint [Finite ι] [FiniteDimensional ℝ E] :
    BijOn chainPoint (chainWeights (polytopeCells P)) (⋃ i, P i) := by
  classical
  have := hP.finite_cells.fintype
  let K : polytopeCells P → Set E := (↑)
  have hpoly : ∀ F : polytopeCells P, ∃ s : Finset E, s.Nonempty ∧ K F = convexHull ℝ (s : Set E) :=
    fun F => hP.isPolytope_cell F.2
  have hpoint : ∀ w : polytopeCells P → ℝ,
      chainPoint w = ∑ F with w F ≠ 0, w F • polytopeCentre (K F) := fun w => by
    rw [chainPoint, finsum_eq_sum_of_fintype, Finset.sum_filter_of_ne]
    exact fun F _ h h0 => h (by rw [h0, zero_smul])
  have hchain : ∀ w ∈ chainWeights (polytopeCells P), ∀ F ∈ Finset.univ.filter (w · ≠ 0),
      ∀ G ∈ Finset.univ.filter (w · ≠ 0), K F ⊆ K G ∨ K G ⊆ K F := fun w hw F hF G hG =>
    (mem_chainWeights_iff.1 hw).2.1 F G (Finset.mem_filter.1 hF).2 (Finset.mem_filter.1 hG).2
  have hone : ∀ w ∈ chainWeights (polytopeCells P), ∑ F with w F ≠ 0, w F = 1 := fun w hw =>
    (Finset.sum_filter_ne_zero _).trans (mem_chainWeights_iff.1 hw).2.2
  refine ⟨fun w hw => ?_, fun w hw w' hw' h => ?_, fun x hx => ?_⟩
  · have h1 := hone w hw
    obtain ⟨F, -, htop⟩ := Polytope.exists_top (Finset.nonempty_of_sum_ne_zero
      (h1.trans_ne one_ne_zero)) (hchain w hw)
    have := Polytope.mean_mem hpoly (fun G _ => hw.1 G) (h1.symm ▸ one_pos) htop
    rw [h1, inv_one] at this
    simp only [one_mul] at this
    obtain ⟨i, hi⟩ := F.2.2
    rw [hpoint]
    exact mem_iUnion.2 ⟨i, hi.subset this⟩
  · rw [hpoint, hpoint] at h
    obtain ⟨hC, hww⟩ := Polytope.chain_unique hpoly (fun F G => hP.isExposed_cells F.2 G.2)
      Subtype.val_injective (hchain w hw) (hchain w' hw')
      (fun F hF => (hw.1 F).lt_of_ne' (Finset.mem_filter.1 hF).2)
      (fun F hF => (hw'.1 F).lt_of_ne' (Finset.mem_filter.1 hF).2)
      ((hone w hw).trans (hone w' hw').symm) h
    funext F
    by_cases hF : w F = 0
    · have : F ∉ Finset.univ.filter (w' · ≠ 0) := hC ▸ by simp [hF]
      simpa [hF, eq_comm] using this
    · exact hww F (by simp [hF])
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨w, hw, -, h⟩ := hP.exists_chainPoint_eq ⟨⟨x, hi⟩, i, IsExposed.refl _⟩ hi
    exact ⟨w, hw, h⟩

end IsPolytopalComplex

end Published3
