/-
Linear subspaces in orthoscheme complexes.
-/
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.Segments
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Linear subspaces

The leading places of the vectors of a subspace, in a fixed basis, form a set with as many
elements as the dimension. This gives a monotone map from subspaces to subsets that keeps the
rank. In a basis adapted to `U` it separates `U` from `W` as far as their intersection allows.
Two elements with a common lower and upper bound whose ranks obey the modular law are joined
through the middle of the diagonal between the bounds.
-/

open scoped ENNReal

namespace FurtherTheory.Orthoscheme

open Geometry Geometry.OrthoschemeComplex

variable {F : Type*} [Field F] {n : ℕ}

/-- The leading places of the nonzero vectors of a subspace in a basis. -/
noncomputable def pivots (e : Module.Basis (Fin n) F (Fin n → F))
    (U : Submodule F (Fin n → F)) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter fun i => ∃ u ∈ U, e.repr u i ≠ 0 ∧ ∀ j, i < j → e.repr u j = 0

/-- A larger subspace has more leading places. -/
theorem pivots_mono (e : Module.Basis (Fin n) F (Fin n → F)) {U W : Submodule F (Fin n → F)}
    (h : U ≤ W) : pivots e U ⊆ pivots e W := fun i hi => by
  simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨u, hu, hu'⟩ := hi
  exact ⟨u, h hu, hu'⟩

/-- A subspace has as many leading places as its dimension. -/
theorem card_pivots (e : Module.Basis (Fin n) F (Fin n → F)) (U : Submodule F (Fin n → F)) :
    (pivots e U).card = Module.finrank F U := by
  classical
  refine le_antisymm ?_ ?_
  · have hex : ∀ i : pivots e U, ∃ u : U, e.repr (u : Fin n → F) i ≠ 0 ∧
        ∀ j, (i : Fin n) < j → e.repr (u : Fin n → F) j = 0 := fun i => by
      have hi := i.2
      simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨u, hu, hu'⟩ := hi
      exact ⟨⟨u, hu⟩, hu'⟩
    choose u hu hu' using hex
    have hli : LinearIndependent F u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      by_contra hne
      obtain ⟨m, hm, hmax⟩ := (Finset.univ.filter fun j => c j ≠ 0).exists_max_image
        (fun j : pivots e U => (j : Fin n)) ⟨i, by simp [hne]⟩
      have h0 := congrArg (fun v : U => e.repr (v : Fin n → F) (m : Fin n)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single m (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ m) h)] at h0
      · exact mul_ne_zero (Finset.mem_filter.1 hm).2 (hu m) h0
      · rcases eq_or_ne (c j) 0 with h | h
        · rw [h, zero_mul]
        · rw [hu' j _ (lt_of_le_of_ne (hmax j (by simp [h])) fun hj' => hj (Subtype.ext hj')),
            mul_zero]
    simpa using hli.fintype_card_le_finrank
  · let L : U →ₗ[F] (pivots e U → F) :=
      LinearMap.pi fun i => (Finsupp.lapply (i : Fin n)) ∘ₗ e.repr.toLinearMap ∘ₗ U.subtype
    have hL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hne
      have hs : (e.repr (v : Fin n → F)).support.Nonempty :=
        Finsupp.support_nonempty_iff.2 fun h => hne (Subtype.ext (e.repr.map_eq_zero_iff.1 h))
      set m := (e.repr (v : Fin n → F)).support.max' hs
      have hm : m ∈ pivots e U := by
        simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨v, v.2, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), fun j hj => ?_⟩
        by_contra h
        exact hj.not_ge (Finset.le_max' _ j (Finsupp.mem_support_iff.2 h))
      exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs) (congrFun hv ⟨m, hm⟩)
    simpa using LinearMap.finrank_le_finrank_of_injective hL

/-- A basis whose first places span a given subspace. -/
theorem exists_adapted_basis (U : Submodule F (Fin n → F)) :
    ∃ (e : Module.Basis (Fin n) F (Fin n → F)) (k : ℕ),
      ∀ u, u ∈ U ↔ ∀ j : Fin n, k ≤ (j : ℕ) → e.repr u j = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let b := ((Module.finBasis F U).prod (Module.finBasis F C)).map
    (Submodule.prodEquivOfIsCompl U C hC)
  have hn : Module.finrank F U + Module.finrank F C = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hC, Module.finrank_fin_fun]
  refine ⟨b.reindex (finSumFinEquiv.trans (finCongr hn)), Module.finrank F U, fun u => ?_⟩
  have hrepr : ∀ (a : U) (c : C) (j : Fin (Module.finrank F C)),
      b.repr (a + c : Fin n → F) (Sum.inr j) = (Module.finBasis F C).repr c j := fun a c j => by
    have : (Submodule.prodEquivOfIsCompl U C hC).symm (a + c : Fin n → F) = (a, c) := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp [b, this]
  constructor
  · intro hu j hj
    obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr hn)).surjective j
    rcases s with i | i
    · exfalso
      simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd] at hj
      exact absurd i.isLt (not_lt.2 hj)
    · rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      simpa using hrepr ⟨u, hu⟩ 0 i
  · intro h
    obtain ⟨a, c, rfl⟩ : ∃ (a : U) (c : C), (a : Fin n → F) + c = u :=
      ⟨_, _, Submodule.prodEquivOfIsCompl U C hC |>.apply_symm_apply u⟩
    have hc : c = 0 := (Module.finBasis F C).ext_elem fun i => by
      have := h ((finSumFinEquiv.trans (finCongr hn)) (Sum.inr i)) (by simp)
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, hrepr] at this
      simpa using this
    simp [hc]

/-- For every two subspaces some basis gives them at most the dimension of their intersection
many leading places in common. -/
theorem exists_basis_card_inter_pivots_le (U W : Submodule F (Fin n → F)) :
    ∃ e : Module.Basis (Fin n) F (Fin n → F),
      (pivots e U ∩ pivots e W).card ≤ Module.finrank F (U ⊓ W : Submodule F (Fin n → F)) := by
  classical
  obtain ⟨e, k, he⟩ := exists_adapted_basis U
  refine ⟨e, (Finset.card_le_card fun i hi => ?_).trans (card_pivots e (U ⊓ W)).le⟩
  simp only [pivots, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨⟨u, hu, hui, -⟩, w, hw, hwi, hwj⟩ := hi
  have hik : (i : ℕ) < k := by
    by_contra h
    exact hui ((he u).1 hu i (not_lt.1 h))
  exact ⟨w, ⟨(he w).2 fun j hj => hwj j (Fin.lt_def.2 (hik.trans_le hj)), hw⟩, hwi, hwj⟩

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- The distance from an element to the middle of the diagonal between two bounds. -/
theorem edist_vertex_middle_le [DecidableEq V] {lo hi u : V}
    (hK : ({lo, u, hi} : Finset V) ∈ K.faces) (h₁ : rank lo ≤ rank u) (h₂ : rank u ≤ rank hi)
    (m : OrthoschemeComplex K rank)
    (hm : m.weight = Finsupp.single lo (2⁻¹ : ℝ) + Finsupp.single hi 2⁻¹) :
    edist (vertex K rank u) m ≤ ENNReal.ofReal (√((rank hi - rank lo : ℤ) : ℝ) / 2) := by
  classical
  have hs : m.weight.support ⊆ ({lo, u, hi} : Finset V) := by
    rw [hm]
    exact Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (by simp))
      (Finsupp.support_single_subset.trans (by simp)))
  refine (edist_le_coordDist hK (by simp) hs).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  refine (sq_eq_sq₀ (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) zero_le_two)).1 ?_
  rw [div_pow, Real.sq_sqrt (Int.cast_nonneg (by omega)),
    sq_coordDist_eq_sum_min (t := {lo, u, hi}) (by simp) hs]
  have key : ∀ φ : V → ℝ, ∑ v ∈ ({lo, u, hi} : Finset V),
      ((vertex K rank u).weight v - m.weight v) * φ v = φ u - (φ lo + φ hi) / 2 := fun φ => by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← Finsupp.sum_of_support_subset _ (by simp) (fun v x => x * φ v) fun v _ => zero_mul _,
      ← Finsupp.sum_of_support_subset _ hs (fun v x => x * φ v) fun v _ => zero_mul _, hm,
      Finsupp.sum_add_index' (fun v => zero_mul _) (fun v _ _ => add_mul _ _ _)]
    simp [vertex]
    ring
  simp_rw [mul_assoc, ← Finset.mul_sum, key]
  simp only [min_self, min_eq_left h₁, min_eq_right h₁, min_eq_left h₂, min_eq_right h₂,
    min_eq_left (h₁.trans h₂), min_eq_right (h₁.trans h₂), Int.cast_sub]
  ring

/-- Two elements with common bounds are no farther apart than the diagonal between the bounds is
long. -/
theorem edist_vertex_le_diagonal [DecidableEq V] {lo hi u w : V}
    (hu : ({lo, u, hi} : Finset V) ∈ K.faces) (hw : ({lo, w, hi} : Finset V) ∈ K.faces)
    (h₁ : rank lo ≤ rank u) (h₂ : rank u ≤ rank hi) (h₃ : rank lo ≤ rank w)
    (h₄ : rank w ≤ rank hi) :
    edist (vertex K rank u) (vertex K rank w) ≤
      ENNReal.ofReal √((rank hi - rank lo : ℤ) : ℝ) := by
  classical
  have hlh : ({lo, hi} : Finset V) ∈ K.faces :=
    (K.isRelLowerSet_faces hu).2 (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
  let h : ∃ t ∈ K.faces, (vertex K rank lo).weight.support ⊆ t ∧
      (vertex K rank hi).weight.support ⊆ t := ⟨_, hlh, by simp, by simp⟩
  let m := mix (vertex K rank lo) (vertex K rank hi) h ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : m.weight = Finsupp.single lo (2⁻¹ : ℝ) + Finsupp.single hi 2⁻¹ := by
    change (1 - (1 / 2 : ℝ)) • Finsupp.single lo (1 : ℝ) + (1 / 2 : ℝ) • Finsupp.single hi 1 = _
    rw [Finsupp.smul_single, Finsupp.smul_single]
    norm_num
  refine (edist_triangle _ m _).trans ((add_le_add (edist_vertex_middle_le hu h₁ h₂ m hm)
    ((edist_comm _ _).trans_le (edist_vertex_middle_le hw h₃ h₄ m hm))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end FurtherTheory.Orthoscheme
