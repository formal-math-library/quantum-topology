/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ExtendClosedImmersion
import Canon.Lemmas.AlgebraicGeometry.SigmaClosedImmersion
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.LanglandsStatement.Satake.WindowModel
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# The inclusion of one lattice ambient in the next

Adding the new top slots is a closed immersion of each Grassmannian, so the inclusion of the
ambient of level `N` in that of level `N + 1` is a closed immersion. The window of a loop of
level `N` in level `N + 1` is its window with the new top slots added, as the loop takes
`bound N` into its lattice and its lattice into `bound (-N)`; so the inclusion takes the point of
such a loop in level `N` to its point in level `N + 1`.

## Main results

* `MatrixRealisation.isClosedImmersion_ambientInclusion`
* `MatrixRealisation.mem_window_succ_iff`
* `MatrixRealisation.ambientInclusion_loopClosedPoint`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : Type u) [CommRing K]

/-- The dimension of a subspace with the new top slots added is one of the next level. -/
theorem add_size_lt (j : Fin ρ.count) (d : Fin (Fintype.card (ρ.Slots j N) + 1)) :
    d.1 + ρ.size j < Fintype.card (ρ.Slots j (N + 1)) + 1 := by
  have h := d.2
  simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin] at h ⊢
  have : ρ.size j * (2 * (N + 1)) = ρ.size j * (2 * N) + 2 * ρ.size j := by ring
  omega

/-- The inclusion on one Grassmannian adds the new top slots. -/
theorem latticeFactorι_factorInclusion (j : Fin ρ.count)
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) :
    latticeFactorι K (ρ.Slots j N) d ≫ (ρ.factorInclusion j N K).left =
      (Grassmannian.extend K (ρ.Slots j N) d.1 (ρ.size j) ≫
        Grassmannian.substitution (d.1 + ρ.size j) (RingHom.id K) (ρ.slotMatrix j N K)
          (ρ.slotMatrix_rightInverse j N K)) ≫
        latticeFactorι K (ρ.Slots j (N + 1)) ⟨d.1 + ρ.size j, ρ.add_size_lt N j d⟩ := by
  rw [Category.assoc]
  exact Sigma.ι_desc _ d

/-- One factor of the inclusion is a closed immersion. -/
theorem isClosedImmersion_factorInclusion (j : Fin ρ.count) :
    IsClosedImmersion (ρ.factorInclusion j N K).left := by
  let e : Fin (Fintype.card (ρ.Slots j N) + 1) → Fin (Fintype.card (ρ.Slots j (N + 1)) + 1) :=
    fun d => ⟨d.1 + ρ.size j, ρ.add_size_lt N j d⟩
  have hc : ∀ d : Fin (Fintype.card (ρ.Slots j N) + 1),
      IsClosedImmersion (Grassmannian.extend K (ρ.Slots j N) d.1 (ρ.size j) ≫
        Grassmannian.substitution (d.1 + ρ.size j) (RingHom.id K) (ρ.slotMatrix j N K)
          (ρ.slotMatrix_rightInverse j N K)) := fun d => by
    have := Grassmannian.isClosedImmersion_extend K (ρ.Slots j N) d.1 (ρ.size j)
    have := Grassmannian.isClosedImmersion_substitution (d.1 + ρ.size j) (RingHom.id K)
      (ρ.slotMatrix j N K) Function.surjective_id (ρ.slotMatrix_rightInverse j N K)
    infer_instance
  have h := isClosedImmersion_sigmaDesc_ι
    (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) => Grassmannian.scheme K (ρ.Slots j N) d.1)
    (fun d : Fin (Fintype.card (ρ.Slots j (N + 1)) + 1) =>
      Grassmannian.scheme K (ρ.Slots j (N + 1)) d.1) e
    (fun a b hab => Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))) _ hc
  have heq : (ρ.factorInclusion j N K).left = Sigma.desc fun d : Fin
      (Fintype.card (ρ.Slots j N) + 1) => (Grassmannian.extend K (ρ.Slots j N) d.1 (ρ.size j) ≫
        Grassmannian.substitution (d.1 + ρ.size j) (RingHom.id K) (ρ.slotMatrix j N K)
          (ρ.slotMatrix_rightInverse j N K)) ≫
        latticeFactorι K (ρ.Slots j (N + 1)) (e d) :=
    latticeFactor_hom_ext fun d => (ρ.latticeFactorι_factorInclusion N K j d).trans
      (Sigma.ι_desc (fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
        (Grassmannian.extend K (ρ.Slots j N) d.1 (ρ.size j) ≫
        Grassmannian.substitution (d.1 + ρ.size j) (RingHom.id K) (ρ.slotMatrix j N K)
          (ρ.slotMatrix_rightInverse j N K)) ≫
        latticeFactorι K (ρ.Slots j (N + 1)) (e d)) d).symm
  rw [heq]
  exact h

/-- **The inclusion of one lattice ambient in the next is a closed immersion.** -/
theorem isClosedImmersion_ambientInclusion :
    IsClosedImmersion (ρ.ambientInclusion N K).left := by
  have : ∀ j, Mono (ρ.factorInclusion j N K) := fun j => by
    have := ρ.isClosedImmersion_factorInclusion N K j
    exact Over.mono_of_mono_left _
  have : Mono (ρ.ambientInclusion N K) := Pi.map_mono _
  have : Mono (ρ.ambientInclusion N K).left := Over.mono_left_of_mono _
  have hprop : IsProper (ρ.ambientInclusion N K).left := by
    have : IsProper ((ρ.ambientInclusion N K).left ≫ (ρ.latticeAmbient (N + 1) K).hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp _ (ρ.latticeAmbient (N + 1) K).hom
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, inferInstance⟩

open scoped Matrix in
/-- **The window of the next level.** A vector is in it exactly when its bottom slots vanish and
the others but the new top ones form a vector in the window. -/
theorem mem_window_succ_iff {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (y : ρ.Slots j (N + 1) → k) :
    y ∈ ρ.window (N + 1) g j ↔ (∀ a, y ⟨a, ⟨0, by omega⟩⟩ = 0) ∧
      (fun p => y (ρ.slotInclusion j N (Sum.inl p))) ∈ ρ.window N g j := by
  have hA : ∀ a b, ρ.matrix g j a b ∈ LaurentSeries.degreeGE (-N : ℤ) ∧
      ρ.matrix g⁻¹ j a b ∈ LaurentSeries.degreeGE (-N : ℤ) := fun a b => by
    refine ⟨fun m hm => (hg j a b m hm).1, fun m hm => ?_⟩
    simpa only [matrix, Matrix.of_apply, inv_apply] using (hg j a b m hm).2
  have hA' : ∀ a b, ρ.matrix g j a b ∈ LaurentSeries.degreeGE (-(N + 1 : ℕ) : ℤ) ∧
      ρ.matrix g⁻¹ j a b ∈ LaurentSeries.degreeGE (-(N + 1 : ℕ) : ℤ) := fun a b =>
    ⟨LaurentSeries.degreeGE_anti (by omega) (hA a b).1,
      LaurentSeries.degreeGE_anti (by omega) (hA a b).2⟩
  have hspan : ∀ (M : ℕ) (w : ρ.Slots j M → k), w ∈ ρ.window M g j ↔
      (fun p => w (ULift.up p)) ∈ Submodule.span k
        (Set.range (LaurentSeries.truncatedColumn M (ρ.matrix g j))) := fun M w => by
    have h : ρ.window M g j = (Submodule.span k (Set.range
        (LaurentSeries.truncatedColumn M (ρ.matrix g j)))).map
          (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h, Submodule.mem_map_equiv]
    rfl
  rw [hspan, hspan, LaurentSeries.mem_span_truncatedColumns_iff
      (ρ.matrix_inv_mul_matrix g j).2 (ρ.matrix_inv_mul_matrix g j).1 (fun a b => (hA' a b).1)
      fun a b => (hA' a b).2,
    LaurentSeries.mem_span_truncatedColumns_iff
      (ρ.matrix_inv_mul_matrix g j).2 (ρ.matrix_inv_mul_matrix g j).1 (fun a b => (hA a b).1)
      fun a b => (hA a b).2]
  set v := LaurentSeries.windowVec (N + 1) fun p => y (ULift.up p)
  set w := LaurentSeries.windowVec N
    fun p => y (ρ.slotInclusion j N (Sum.inl (ULift.up p)))
  have hv : ∀ (a : Fin (ρ.size j)) (s : Fin (2 * (N + 1))),
      (v a).coeff ((s : ℤ) - (N + 1 : ℕ)) = y ⟨a, s⟩ :=
    fun a s => congrFun (LaurentSeries.truncate_windowVec fun p => y (ULift.up p)) (a, s)
  have hdiff : (∀ a, y ⟨a, ⟨0, by omega⟩⟩ = 0) → v - w ∈ LaurentSeries.bound (N : ℤ) := by
    intro h a m hm
    rw [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero]
    rcases lt_trichotomy m (-(N : ℤ) - 1) with h1 | rfl | h1
    · exact (LaurentSeries.coeff_windowVec_of_not_mem _ a (Or.inl (by omega))).trans
        (LaurentSeries.coeff_windowVec_of_not_mem _ a (Or.inl (by omega))).symm
    · refine Eq.trans ?_
        (LaurentSeries.coeff_windowVec_of_not_mem _ a (Or.inl (by omega))).symm
      rw [← h a, ← hv]
      congr 1
      simp
      omega
    · obtain ⟨s, rfl⟩ : ∃ s : Fin (2 * N), m = (s : ℤ) - N :=
        ⟨⟨(m + N).toNat, by omega⟩, by simp only; omega⟩
      refine Eq.trans ?_ (congrFun (LaurentSeries.truncate_windowVec
        fun p => y (ρ.slotInclusion j N (Sum.inl (ULift.up p)))) (a, s)).symm
      refine Eq.trans ?_ (hv a ⟨s.1 + 1, by omega⟩)
      congr 1
      simp
  have htop : (∀ a, y ⟨a, ⟨0, by omega⟩⟩ = 0) →
      ρ.matrix g⁻¹ j *ᵥ (v - w) ∈ LaurentSeries.bound 0 := fun h =>
    LaurentSeries.mulVec_mem_bound (fun a b => (hA a b).2) (by omega) (hdiff h)
  constructor
  · intro h
    have hlow : v ∈ LaurentSeries.bound (-N : ℤ) := by
      have := LaurentSeries.mulVec_mem_bound (fun a b => (hA a b).1) (q := (-N : ℤ)) (by omega) h
      rwa [Matrix.mulVec_mulVec, (ρ.matrix_inv_mul_matrix g j).2, Matrix.one_mulVec] at this
    have h0 : ∀ a, y ⟨a, ⟨0, by omega⟩⟩ = 0 := fun a => by
      rw [← hv]
      exact hlow a _ (by simp)
    exact ⟨h0, by simpa [Matrix.mulVec_sub] using sub_mem h (htop h0)⟩
  · rintro ⟨h0, h⟩
    simpa [Matrix.mulVec_sub] using add_mem h (htop h0)

/-- Multiplying by the matrix of the inclusion of slots moves an entry to its slot. -/
theorem mul_slotMatrix_slotInclusion (j : Fin ρ.count) {m : Type*}
    (B : Matrix m (ρ.Slots j N ⊕ Fin (ρ.size j)) K) (i : m)
    (x : ρ.Slots j N ⊕ Fin (ρ.size j)) :
    (B * ρ.slotMatrix j N K) i (ρ.slotInclusion j N x) = B i x := by
  simp [slotMatrix, Matrix.mul_apply, (ρ.slotInclusion_injective j N).eq_iff]

/-- Multiplying by the matrix of the inclusion of slots leaves the bottom slots zero. -/
theorem mul_slotMatrix_bottom (j : Fin ρ.count) {m : Type*}
    (B : Matrix m (ρ.Slots j N ⊕ Fin (ρ.size j)) K) (i : m) (a : Fin (ρ.size j)) :
    (B * ρ.slotMatrix j N K) i ⟨a, ⟨0, by omega⟩⟩ = 0 := by
  simp [slotMatrix, Matrix.mul_apply, slotInclusion]

/-- A frame of the window with the new top slots added is one of the next window. -/
theorem window_succ_eq_span {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count) {d : ℕ}
    (M : Matrix (Fin d) (ρ.Slots j N) k)
    (hM : ρ.window N g j = Submodule.span k (Set.range M.row)) :
    ρ.window (N + 1) g j = Submodule.span k (Set.range
      (Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k).row) := by
  set B := Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨h0, hy⟩ := (ρ.mem_window_succ_iff N hg j y).1 hy
    rw [hM, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Fin.append c fun a => y (ρ.slotInclusion j N (Sum.inr a)), funext fun q => ?_⟩
    have hq : (∃ x, ρ.slotInclusion j N x = q) ∨ ∃ a, q = ⟨a, ⟨0, by omega⟩⟩ := by
      obtain ⟨a, s, hs⟩ := q
      rcases Nat.eq_zero_or_pos s with rfl | h1
      · exact Or.inr ⟨a, rfl⟩
      rcases Nat.lt_or_ge s (2 * N + 1) with h2 | h2
      · exact Or.inl ⟨Sum.inl ⟨a, ⟨s - 1, by omega⟩⟩, by simp [slotInclusion]; omega⟩
      · exact Or.inl ⟨Sum.inr a, by simp [slotInclusion]; omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, smul_eq_mul, B]
    rcases hq with ⟨x, rfl⟩ | ⟨a, rfl⟩
    · simp only [mul_slotMatrix_slotInclusion, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      rcases x with p | a
      · simpa [Grassmannian.blockMatrix, Matrix.row] using congrFun hc p
      · simp [Grassmannian.blockMatrix, Matrix.one_apply]
    · refine (Finset.sum_eq_zero fun x _ => ?_).trans (h0 a).symm
      rw [mul_slotMatrix_bottom, mul_zero]
  · rintro _ ⟨i, rfl⟩
    refine (ρ.mem_window_succ_iff N hg j _).2 ⟨fun a => ρ.mul_slotMatrix_bottom N k j _ i a, ?_⟩
    have heq : (fun p => B i (ρ.slotInclusion j N (Sum.inl p))) =
        fun p => Grassmannian.blockMatrix M (ρ.size j) i (Sum.inl p) :=
      funext fun p => ρ.mul_slotMatrix_slotInclusion N k j _ i _
    show (fun p => B i (ρ.slotInclusion j N (Sum.inl p))) ∈ ρ.window N g j
    rw [heq, hM]
    induction i using Fin.addCases with
    | left a =>
      refine Submodule.subset_span ⟨a, funext fun p => ?_⟩
      simp [Grassmannian.blockMatrix, Matrix.row]
    | right a =>
      rw [show (fun p => Grassmannian.blockMatrix M (ρ.size j) (Fin.natAdd d a) (Sum.inl p)) =
        (0 : ρ.Slots j N → k) from funext fun p => by simp [Grassmannian.blockMatrix]]
      exact zero_mem _

/-- The inclusion on one factor. -/
theorem ambientInclusion_factor (j : Fin ρ.count) :
    (ρ.ambientInclusion N K).left ≫ ρ.ambientFactor (N + 1) K j =
      ρ.ambientFactor N K j ≫ (ρ.factorInclusion j N K).left :=
  congrArg Over.Hom.left (Pi.map_π (fun j => ρ.factorInclusion j N K) j)

/-- **The inclusion takes the point of a loop to its point in the next level.** -/
theorem loopPoint_ambientInclusion {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ρ.loopPoint N g ≫ ρ.ambientInclusion N k = ρ.loopPoint (N + 1) g := by
  apply Over.OverMorphism.ext
  refine ρ.ambient_hom_ext (N + 1) (by rw [Over.w, Over.w]) fun j => ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg ((ρ.loopPoint N g).left ≫ ·) (ρ.ambientInclusion_factor N k j)).trans ?_)
  rw [← Category.assoc, loopPoint_left_factor, loopPoint_left_factor]
  obtain ⟨M, J, hMJ, hspan⟩ := Grassmannian.exists_frame (ρ.window N g j)
  have hJ' : IsUnit (((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k)).submatrix id
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rw [show ((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k)).submatrix id
        (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) =
        (Grassmannian.blockMatrix M (ρ.size j)).submatrix id
          (Sum.map J id ∘ finSumFinEquiv.symm) from
      Matrix.ext fun i l => ρ.mul_slotMatrix_slotInclusion N k j _ i _,
      Grassmannian.det_blockMatrix_submatrix]
    exact hMJ
  have hblock : IsUnit ((Grassmannian.blockMatrix M (ρ.size j)).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [Grassmannian.det_blockMatrix_submatrix]
  rw [
    subspacePoint_left_eq (d := ⟨_, ρ.finrank_window_lt N g j⟩) hMJ (ρ.window N g j) _ hspan.symm,
    subspacePoint_left_eq (d := ⟨_, ρ.add_size_lt N j ⟨_, ρ.finrank_window_lt N g j⟩⟩) hJ'
      (ρ.window (N + 1) g j) _ (ρ.window_succ_eq_span N hg j M hspan.symm),
    Category.assoc, latticeFactorι_factorInclusion, ← Category.assoc, ← Category.assoc,
    Grassmannian.chartPoint_extend M J hMJ _ hblock]
  have hid : (algebraMap k k).comp (RingHom.id k) = algebraMap k k := RingHom.comp_id _
  have hmap : (ρ.slotMatrix j N k).map (algebraMap k k) = ρ.slotMatrix j N k := by
    simp
  rw [Grassmannian.chartPoint_substitution hid (ρ.slotMatrix j N k)
    (ρ.slotMatrix_rightInverse j N k) _ _ hblock
    (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) (by rwa [hmap])]
  simp only [hmap]

/-- The inclusion takes the closed point of a loop to that in the next level. -/
theorem ambientInclusion_loopClosedPoint {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    (ρ.ambientInclusion N k).left (ρ.loopClosedPoint N g) = ρ.loopClosedPoint (N + 1) g := by
  rw [loopClosedPoint, loopClosedPoint, ← ρ.loopPoint_ambientInclusion N hg]
  rfl

end LanglandsStatement.MatrixRealisation

end
