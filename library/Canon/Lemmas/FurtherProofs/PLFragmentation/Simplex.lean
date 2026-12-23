/-
The piecewise linear contraction of a simplex to a vertex, and piecewise linear bump functions.
-/
import Canon.Lemmas.FurtherProofs.PLFragmentation.Selection
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Contraction of a simplex, and bump functions

* `PLFamily.contraction v`: a piecewise linear contraction of the standard simplex to its vertex
  `v`.
* `PLFamily.exists_bump`: piecewise linear bump functions on a finite-dimensional space.
-/

open Set Filter Topology

namespace PLFamily

section Pi

variable {X V : Type*} [AddCommGroup V] [Module ℝ V] {J : Type*} [Fintype J]

/-- A map to a finite power of `ℝ` is a selection if its coordinates are. -/
theorem IsSelection.pi {ι : X → V} {f : X → J → ℝ} (hf : ∀ j, IsSelection ι fun x => f x j) :
    IsSelection ι f := by
  classical
  choose A hA using hf
  refine ⟨(Fintype.piFinset A).image AffineMap.pi, fun x => ?_⟩
  choose a ha hfa using fun j => hA j x
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext hfa⟩

/-- A finite sum of real selections is a selection. -/
theorem IsSelection.sum {ι : X → V} {f : J → X → ℝ} (hf : ∀ j, IsSelection ι (f j))
    (s : Finset J) : IsSelection ι fun x => ∑ j ∈ s, f j x := by
  refine ((IsSelection.pi hf).affine_comp
    (∑ j ∈ s, LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).toAffineMap).congr fun x => ?_
  simp

end Pi

section Simplex

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The piecewise linear contraction of the standard simplex to its vertex `v`: at time `s` the
coordinates other than `v` are lowered by `1 - s`, but not below `0`. -/
def contraction (v : J) (p : ℝ × stdSimplex ℝ J) : stdSimplex ℝ J :=
  ⟨fun j => if j = v then 1 - ∑ i ∈ Finset.univ.erase v, max 0 (p.2 i - max 0 (1 - p.1))
    else max 0 (p.2 j - max 0 (1 - p.1)), by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · have h1 : ∑ i ∈ Finset.univ.erase v, max 0 (p.2 i - max 0 (1 - p.1)) ≤
            ∑ i ∈ Finset.univ.erase v, p.2 i := Finset.sum_le_sum fun i _ =>
          max_le (stdSimplex.zero_le p.2 i) (sub_le_self _ (le_max_left _ _))
        have h2 := Finset.sum_erase_add Finset.univ (fun i => p.2 i) (Finset.mem_univ v)
        rw [stdSimplex.sum_eq_one] at h2
        linarith [stdSimplex.zero_le p.2 v]
      · exact le_max_left _ _
    · rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v), if_pos rfl,
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)]
      ring⟩

/-- Away from the vertex `v` the contraction lowers the coordinates. -/
theorem contraction_apply_of_ne {v j : J} (h : j ≠ v) (p : ℝ × stdSimplex ℝ J) :
    contraction v p j = max 0 (p.2 j - max 0 (1 - p.1)) :=
  if_neg h

/-- A point of the simplex is determined by the coordinates other than `v`. -/
theorem ext_of_ne (v : J) {p q : stdSimplex ℝ J} (h : ∀ j, j ≠ v → p j = q j) : p = q := by
  refine stdSimplex.ext (funext fun j => ?_)
  by_cases hj : j = v
  · subst hj
    have hp := Finset.sum_erase_add Finset.univ (fun i => p i) (Finset.mem_univ j)
    have hq := Finset.sum_erase_add Finset.univ (fun i => q i) (Finset.mem_univ j)
    rw [stdSimplex.sum_eq_one] at hp hq
    rw [Finset.sum_congr rfl fun i hi => h i (Finset.ne_of_mem_erase hi)] at hp
    exact add_left_cancel (hp.trans hq.symm)
  · exact h j hj

/-- At time `1` the contraction is the identity. -/
theorem contraction_one (v : J) (p : stdSimplex ℝ J) : contraction v (1, p) = p :=
  ext_of_ne v fun j hj => by
    rw [contraction_apply_of_ne hj]
    simp [stdSimplex.zero_le p j]

/-- At time `0` the contraction sends every point to the vertex. -/
theorem contraction_zero (v : J) (p : stdSimplex ℝ J) :
    contraction v (0, p) = stdSimplex.vertex v :=
  ext_of_ne v fun j hj => by
    rw [contraction_apply_of_ne hj]
    simp [stdSimplex.le_one p j, hj]

/-- The contraction keeps the vertex. -/
theorem contraction_vertex (v : J) (s : ℝ) :
    contraction v (s, stdSimplex.vertex v) = stdSimplex.vertex v :=
  ext_of_ne v fun j hj => by
    rw [contraction_apply_of_ne hj]
    simp [hj]

/-- The contraction is continuous. -/
theorem continuous_contraction (v : J) : Continuous (contraction v) := by
  have hc : ∀ i, Continuous fun p : ℝ × stdSimplex ℝ J => p.2 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  split_ifs with h
  · fun_prop
  · fun_prop

/-- The contraction is piecewise linear. -/
theorem isSelection_contraction (v : J) :
    IsSelection (Prod.map (id : ℝ → ℝ) (Subtype.val : stdSimplex ℝ J → J → ℝ))
      fun p => (contraction v p : J → ℝ) := by
  have hc : ∀ i, IsSelection (Prod.map (id : ℝ → ℝ) (Subtype.val : stdSimplex ℝ J → J → ℝ))
      fun p => p.2 i := fun i =>
    isSelection_affine _ ((LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (J → ℝ))).toAffineMap
  have hs : IsSelection (Prod.map (id : ℝ → ℝ) (Subtype.val : stdSimplex ℝ J → J → ℝ))
      fun p => p.1 := isSelection_affine _ (LinearMap.fst ℝ ℝ (J → ℝ)).toAffineMap
  have h1 : ∀ i, IsSelection (Prod.map (id : ℝ → ℝ) (Subtype.val : stdSimplex ℝ J → J → ℝ))
      fun p => max 0 (p.2 i - max 0 (1 - p.1)) := fun i =>
    (isSelection_const _ 0).max
      ((hc i).sub ((isSelection_const _ 0).max ((isSelection_const _ 1).sub hs)))
  refine IsSelection.pi fun j => ?_
  by_cases hj : j = v
  · exact ((isSelection_const _ 1).sub (IsSelection.sum h1 (Finset.univ.erase v))).congr
      fun p => if_pos hj
  · exact (h1 j).congr fun p => if_neg hj

end Simplex

section Bump

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The maximum norm is piecewise linear. -/
theorem isSelection_norm {J : Type*} [Fintype J] :
    IsSelection (id : (J → ℝ) → J → ℝ) fun w => ‖w‖ := by
  classical
  refine ⟨insert 0 (Finset.univ.image (fun j => (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).toAffineMap) ∪
    Finset.univ.image fun j => (-LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).toAffineMap), fun w => ?_⟩
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, Finset.mem_insert_self _ _, by simp [Subsingleton.elim w 0]⟩
  · obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖w j‖
    have hw : ‖w‖ = |w j| :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) (norm_le_pi_norm w j)
    rcases abs_choice (w j) with h | h
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))), hw.trans h⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))), hw.trans h⟩

/-- **Piecewise linear bump functions.**  In a finite-dimensional space every neighbourhood of
a point contains the support of a continuous selection among affine functions that is at most `1`
everywhere and equal to `1` near the point. -/
theorem exists_bump {a : V} {O : Set V} (hO : O ∈ 𝓝 a) :
    ∃ u : V → ℝ, Continuous u ∧ IsSelection id u ∧ (∀ y, u y ≤ 1) ∧ (∀ᶠ y in 𝓝 a, u y = 1) ∧
      ∀ y ∉ O, u y = 0 := by
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hO' : e '' O ∈ 𝓝 (e a) := e.toHomeomorph.isOpenMap.image_mem_nhds hO
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO'
  have hn : IsSelection (id : V → V) fun y => ‖e y - e a‖ :=
    isSelection_norm.comp (f := fun y => e y - e a)
      ((isSelection_affine id (e.toLinearEquiv : V →ₗ[ℝ] Fin (Module.finrank ℝ V) → ℝ).toAffineMap
        ).sub (isSelection_const id (e a)))
  refine ⟨fun y => max 0 (min 1 (2 - (2 / ε) * ‖e y - e a‖)), by fun_prop, ?_, fun y => ?_, ?_,
    fun y hy => ?_⟩
  · refine (isSelection_const id 0).max ((isSelection_const id 1).min ?_)
    exact (isSelection_const id 2).sub (hn.affine_comp ((2 / ε) • AffineMap.id ℝ ℝ))
  · exact max_le zero_le_one (min_le_left _ _)
  · have h : ∀ᶠ y in 𝓝 a, ‖e y - e a‖ < ε / 2 := by
      have hc : Continuous fun y => ‖e y - e a‖ := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    filter_upwards [h] with y hy
    have h1 : 2 / ε * ‖e y - e a‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hε]
      linarith
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have h : ε ≤ ‖e y - e a‖ := by
      by_contra h
      obtain ⟨z, hz, hzy⟩ := hεO (mem_ball_iff_norm.2 (not_le.1 h))
      exact hy (e.injective hzy ▸ hz)
    have h1 : 2 ≤ 2 / ε * ‖e y - e a‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

end Bump

end PLFamily
