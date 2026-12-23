/-
The boundary of a dual block.
-/
import Canon.Lemmas.Links2.OrderComplexChains
import Canon.Published2.DualBlock.Chain

/-!
# The boundary of a dual block

## Main results

* `Published2.DualBlock.d_coeff`: the boundary of the block dual to `s` is the sum of the blocks
  dual to the simplices `t` of one dimension more, with the incidence numbers `[t : s]`.
-/

universe u v

namespace Published2.DualBlock

open AbstractSimplicialComplex OrderComplex OrderedSimplex

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {R : Type v} [Ring R]

/-- The block dual to a simplex as a function on the flags. -/
noncomputable def coeff {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) (j : ℕ) :
    (orderedComplex K.faces).OrderedSimplex j →₀ R :=
  chain γ s j

/-- The coefficients of the block dual to a simplex. -/
theorem coeff_apply {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) {j : ℕ}
    (t : (orderedComplex K.faces).OrderedSimplex j) :
    coeff γ s j t = if t.1 0 = s then
      (∏ i : Fin j, incidence (t.1 i.castSucc).1 (t.1 i.succ).1) •
        γ.mapDomain Simplex.vertices (t.1 (Fin.last j)).1 else 0 :=
  rfl

/-- The part of dimension zero of a dual block. -/
theorem coeff_zero {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) :
    coeff γ s 0 = Finsupp.single (vertex s) (γ.mapDomain Simplex.vertices s.1) := by
  classical
  refine Finsupp.ext fun t => ?_
  have h1 : t.1 0 = s ↔ vertex s = t := by
    refine ⟨fun h => Subtype.ext (funext fun i => ?_), fun h => h ▸ rfl⟩
    rw [Subsingleton.elim (α := Fin 1) i 0, h]
    rfl
  rw [coeff_apply, Finsupp.single_apply]
  simp only [h1, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  split_ifs with h
  · rw [← h]
    rfl
  · rfl

/-- The flags of a dual block are maximal. -/
theorem card_of_coeff_ne_zero {n : ℕ} {γ : K.Simplex n →₀ R} {s : K.faces} {j : ℕ}
    {t : (orderedComplex K.faces).OrderedSimplex j} (h : coeff γ s j t ≠ 0) (i : Fin (j + 1)) :
    (t.1 i).1.card = s.1.card + i := by
  rw [coeff_apply, ite_ne_right_iff] at h
  have h1 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_smul h.2)
  induction i using Fin.induction with
  | zero => rw [h.1, Fin.val_zero, add_zero]
  | succ i hi => rw [card_eq_of_incidence_ne_zero (h1 i (Finset.mem_univ i)), hi]; rfl

/-- A dual block is made up of cones over dual blocks. -/
theorem coeff_succ {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) {j : ℕ} {F : Finset K.faces}
    (hF : ∀ w, coeff γ w j ≠ 0 → w ∈ F) :
    coeff γ s (j + 1) = ∑ w ∈ F, incidence s.1 w.1 • cone s j (coeff γ w j) := by
  refine Finsupp.ext fun t => ?_
  rw [coeff_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, cone_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (t.1 1)]
    · rw [coeff_apply, if_pos (show (face t 0).1 0 = t.1 1 from rfl), Fin.prod_univ_succ, mul_smul,
        ← h]
      rfl
    · intro w _ hw
      rw [coeff_apply, if_neg, smul_zero]
      exact fun h => hw h.symm
    · intro h1
      have h2 := not_imp_comm.1 (hF _) h1
      rw [h2, Finsupp.zero_apply, smul_zero]
  · simp

theorem lt_of_incidence_ne_zero {s w : K.faces} (h : incidence s.1 w.1 ≠ 0) : s < w := by
  obtain ⟨v, hv, h⟩ := exists_insert_eq_of_incidence_ne_zero h
  exact Subtype.coe_lt_coe.1 (h ▸ Finset.ssubset_insert hv)

open Classical in
/-- The faces whose vertices lie on simplices of a chain. -/
noncomputable def faces {n : ℕ} (γ : K.Simplex n →₀ R) : Finset K.faces :=
  (γ.support.biUnion Simplex.vertices).powerset.subtype (· ∈ K.faces)

theorem mem_faces {n : ℕ} {γ : K.Simplex n →₀ R} {s : K.faces} :
    s ∈ faces γ ↔ s.1 ⊆ γ.support.biUnion Simplex.vertices := by
  classical
  exact Finset.mem_subtype.trans Finset.mem_powerset

open Classical in
theorem sum_faces {n : ℕ} (γ : K.Simplex n →₀ R) {M : Type*} [AddCommMonoid M]
    (f : Finset V → M) : ∑ w ∈ faces γ, f w.1 =
      ∑ w ∈ (γ.support.biUnion Simplex.vertices).powerset with w ∈ K.faces, f w :=
  Finset.sum_subtype_eq_sum_filter f

theorem mem_faces_of_coeff_ne_zero {n : ℕ} (γ : K.Simplex n →₀ R) {s : K.faces} {j : ℕ}
    (h : coeff γ s j ≠ 0) : s ∈ faces γ := by
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 h
  rw [coeff_apply, Finsupp.zero_apply, ite_ne_right_iff] at ht
  obtain ⟨τ, hτ, h2⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul ht.2)))
  refine mem_faces.2 (Finset.Subset.trans ?_ (Finset.subset_biUnion_of_mem _ hτ))
  rw [h2, ← ht.1]
  exact (strictMono t).monotone (Fin.zero_le _)

theorem sum_faces_incidence {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) {x : K.faces}
    (hx : x ∈ faces γ) : ∑ w ∈ faces γ, incidence s.1 w.1 * incidence w.1 x.1 = 0 := by
  classical
  rw [sum_faces γ fun w => incidence s.1 w * incidence w x.1]
  exact sum_incidence_mul_incidence (K.isRelLowerSet_faces s.2).1 fun u hu hu' =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hu.trans (mem_faces.1 hx)),
      (K.isRelLowerSet_faces x.2).2 hu hu'⟩

theorem sum_faces_cycle {n : ℕ} {γ : K.Simplex (n + 1) →₀ R}
    (hγ : K.simplicialBoundaryMap R n γ = 0) (s : K.faces) :
    ∑ w ∈ faces γ, incidence s.1 w.1 • γ.mapDomain Simplex.vertices w.1 = 0 := by
  classical
  by_cases hs : s.1.card = n + 1
  · rw [sum_faces γ fun w => incidence s.1 w • γ.mapDomain Simplex.vertices w]
    refine (simplicialBoundaryMap_apply γ ⟨s.1, s.2, hs⟩ fun t ht => ?_).symm.trans
      (DFunLike.congr_fun hγ _)
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_biUnion_of_mem _ ht), t.mem⟩
  · refine Finset.sum_eq_zero fun w _ => ?_
    by_contra h
    have h1 := card_eq_of_incidence_ne_zero (left_ne_zero_of_smul h)
    obtain ⟨τ, -, h2⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul h)))
    have h3 := τ.card_eq
    rw [h2] at h3
    omega

/-- **The boundary of a dual block.** -/
theorem d_coeff {n : ℕ} {γ : K.Simplex (n + 1) →₀ R} (hγ : K.simplicialBoundaryMap R n γ = 0)
    (s : K.faces) (j : ℕ) :
    d R K.faces j (coeff γ s (j + 1)) = ∑ w ∈ faces γ, incidence s.1 w.1 • coeff γ w j := by
  induction j generalizing s with
  | zero =>
    have h1 (w : K.faces) : incidence s.1 w.1 • d R K.faces 0 (cone s 0 (coeff γ w 0)) =
        incidence s.1 w.1 • coeff γ w 0 -
          Finsupp.single (vertex s) (incidence s.1 w.1 • γ.mapDomain Simplex.vertices w.1) := by
      by_cases h : incidence s.1 w.1 = 0
      · simp [h]
      · have h2 : coeff γ w 0 =
            γ.mapDomain Simplex.vertices w.1 • Finsupp.single (vertex w) (1 : R) := by
          rw [coeff_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h2, map_smul, map_smul, d_cone_vertex (lt_of_incidence_ne_zero h), smul_sub, smul_sub]
        simp
    rw [coeff_succ γ s fun w => mem_faces_of_coeff_ne_zero γ, map_sum]
    simp only [map_zsmul, h1]
    rw [Finset.sum_sub_distrib, sub_eq_self, ← Finsupp.single_finsetSum, sum_faces_cycle hγ,
      Finsupp.single_zero]
  | succ j hj =>
    have h1 (w : K.faces) : incidence s.1 w.1 • d R K.faces (j + 1) (cone s (j + 1)
        (coeff γ w (j + 1))) = incidence s.1 w.1 • coeff γ w (j + 1) -
          ∑ x ∈ faces γ, (incidence s.1 w.1 * incidence w.1 x.1) • cone s j (coeff γ x j) := by
      by_cases h : incidence s.1 w.1 = 0
      · simp [h]
      · rw [d_cone_succ, hj, map_sum, smul_sub, Finset.smul_sum]
        · simp only [map_zsmul, mul_smul]
        · intro u hu
          rw [Finsupp.mem_support_iff, coeff_apply, ite_ne_right_iff] at hu
          exact hu.1 ▸ lt_of_incidence_ne_zero h
    rw [coeff_succ γ s fun w => mem_faces_of_coeff_ne_zero γ, map_sum]
    simp only [map_zsmul, h1]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, sub_eq_self]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← Finset.sum_smul, sum_faces_incidence γ s hx, zero_smul]

end Published2.DualBlock
