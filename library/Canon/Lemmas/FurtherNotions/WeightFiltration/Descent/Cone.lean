/-
The cone of a map from a standard simplex to a normed space.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Cones of maps of simplices

A continuous map `f` from the standard `q`-simplex to a normed space and a point `b` give the cone,
a continuous map from the standard `(q + 1)`-simplex that sends the vertex `0` to `b`, is `f` on the
opposite face and is affine on the segments between them.

## Main definition

* `FurtherNotions.WeightFiltration.coneMap`

## Main results

* `FurtherNotions.WeightFiltration.coneMap_map_succAbove_zero`,
  `FurtherNotions.WeightFiltration.coneMap_map_succAbove_succ`,
  `FurtherNotions.WeightFiltration.coneMap_map_succAbove_one`: the faces of a cone.
* `FurtherNotions.WeightFiltration.coneMap_mem`: the cone lies in every convex set that contains `b` and
  the values of `f`.
-/

open Filter Topology

namespace FurtherNotions.WeightFiltration

variable {q : ℕ}

/-- The coordinates of the image of a point under an injective map of vertices. -/
theorem map_apply_of_injective {m n : ℕ} {g : Fin m → Fin n} (hg : Function.Injective g)
    (s : stdSimplex ℝ (Fin m)) (i : Fin m) : stdSimplex.map g s (g i) = s i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have h : Finset.univ.filter (fun x => g x = g i) = {i} := by
    ext x
    simp [hg.eq_iff]
  rw [h, Finset.sum_singleton]

/-- The image of a point has the coordinate zero at a vertex that is not hit. -/
theorem map_apply_of_forall_ne {m n : ℕ} {g : Fin m → Fin n} (s : stdSimplex ℝ (Fin m)) {k : Fin n}
    (hk : ∀ i, g i ≠ k) : stdSimplex.map g s k = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (hk x)

/-- The sum of the coordinates other than the first. -/
theorem sum_succ (t : stdSimplex ℝ (Fin (q + 2))) : ∑ i : Fin (q + 1), t i.succ = 1 - t 0 := by
  rw [eq_sub_iff_add_eq', ← Fin.sum_univ_succ]
  exact stdSimplex.sum_eq_one t

open Classical in
/-- The point of the face opposite to the vertex `0` on the ray from that vertex through a point. -/
noncomputable def opposite (t : stdSimplex ℝ (Fin (q + 2))) : stdSimplex ℝ (Fin (q + 1)) :=
  if h : t 0 = 1 then stdSimplex.vertex 0
  else ⟨fun i => t i.succ / (1 - t 0),
    fun i => div_nonneg (stdSimplex.zero_le t _) (sub_nonneg.2 (stdSimplex.le_one t 0)), by
      rw [← Finset.sum_div, sum_succ, div_self (sub_ne_zero.2 (Ne.symm h))]⟩

/-- The coordinates of the projection from the first vertex. -/
theorem opposite_apply {t : stdSimplex ℝ (Fin (q + 2))} (h : t 0 ≠ 1) (i : Fin (q + 1)) :
    opposite t i = t i.succ / (1 - t 0) := by
  rw [opposite, dif_neg h]
  rfl

/-- The projection from the first vertex is continuous away from this vertex. -/
theorem continuousAt_opposite {t : stdSimplex ℝ (Fin (q + 2))} (h : t 0 ≠ 1) :
    ContinuousAt opposite t := by
  have hc : ∀ i, Continuous fun s : stdSimplex ℝ (Fin (q + 2)) => s i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff, continuousAt_pi]
  intro i
  refine ContinuousAt.congr (f := fun s => s i.succ / (1 - s 0)) ?_ ?_
  · exact (hc i.succ).continuousAt.div (continuous_const.sub (hc 0)).continuousAt
      (sub_ne_zero.2 (Ne.symm h))
  · filter_upwards [(hc 0).continuousAt.eventually_ne h] with s hs
    exact (opposite_apply hs i).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **cone** of a map of the standard simplex, with the vertex `b`. -/
noncomputable def coneMap (b : E) (f : C(stdSimplex ℝ (Fin (q + 1)), E)) :
    C(stdSimplex ℝ (Fin (q + 2)), E) where
  toFun t := t 0 • b + (1 - t 0) • f (opposite t)
  continuous_toFun := by
    have hc : Continuous fun s : stdSimplex ℝ (Fin (q + 2)) => s 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    refine (hc.smul continuous_const).add (continuous_iff_continuousAt.2 fun t => ?_)
    by_cases h : t 0 = 1
    · obtain ⟨R, hR⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
      have h0 : Tendsto (fun s : stdSimplex ℝ (Fin (q + 2)) => (1 - s 0) • f (opposite s)) (𝓝 t)
          (𝓝 0) := by
        refine NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded ?_
          (isBoundedUnder_of ⟨R, fun s => hR _ ⟨_, rfl⟩⟩)
        have := (continuous_const.sub hc).tendsto (f := fun s : stdSimplex ℝ (Fin (q + 2)) =>
          (1 : ℝ) - s 0) t
        rwa [h, sub_self] at this
      rw [ContinuousAt, h, sub_self, zero_smul]
      exact h0
    · exact (continuous_const.sub hc).continuousAt.smul
        (f.continuous.continuousAt.comp (continuousAt_opposite h))

/-- The cone as a combination of its vertex and a point of its base. -/
theorem coneMap_apply (b : E) (f : C(stdSimplex ℝ (Fin (q + 1)), E))
    (t : stdSimplex ℝ (Fin (q + 2))) : coneMap b f t = t 0 • b + (1 - t 0) • f (opposite t) := rfl

/-- The cone at its vertex. -/
theorem coneMap_of_eq_one (b : E) (f : C(stdSimplex ℝ (Fin (q + 1)), E))
    {t : stdSimplex ℝ (Fin (q + 2))} (h : t 0 = 1) : coneMap b f t = b := by
  rw [coneMap_apply, h, one_smul, sub_self, zero_smul, add_zero]

/-- The face of a cone opposite to the vertex. -/
theorem coneMap_map_succAbove_zero (b : E) (f : C(stdSimplex ℝ (Fin (q + 1)), E))
    (s : stdSimplex ℝ (Fin (q + 1))) : coneMap b f (stdSimplex.map (Fin.succAbove 0) s) = f s := by
  have h0 : stdSimplex.map (Fin.succAbove 0) s (0 : Fin (q + 2)) = 0 :=
    map_apply_of_forall_ne s fun i => Fin.succAbove_ne 0 i
  have hs : opposite (stdSimplex.map (Fin.succAbove (0 : Fin (q + 2))) s) = s := by
    refine stdSimplex.ext (funext fun i => ?_)
    rw [opposite_apply (by rw [h0]; exact zero_ne_one), h0, sub_zero, div_one,
      ← Fin.succAbove_zero_apply, map_apply_of_injective Fin.succAbove_right_injective]
  rw [coneMap_apply, h0, hs, zero_smul, zero_add, sub_zero, one_smul]

/-- The other faces of a cone are cones. -/
theorem coneMap_map_succAbove_succ (b : E) (f : C(stdSimplex ℝ (Fin (q + 2)), E)) (j : Fin (q + 2))
    (s : stdSimplex ℝ (Fin (q + 2))) :
    coneMap b f (stdSimplex.map j.succ.succAbove s) =
      coneMap b (f.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩) s := by
  have h0 : stdSimplex.map j.succ.succAbove s (0 : Fin (q + 3)) = s 0 := by
    rw [← Fin.succ_succAbove_zero j, map_apply_of_injective Fin.succAbove_right_injective]
  by_cases h : s 0 = 1
  · rw [coneMap_of_eq_one b f (h0.trans h), coneMap_of_eq_one b _ h]
  · have hs : opposite (stdSimplex.map j.succ.succAbove s) =
        stdSimplex.map j.succAbove (opposite s) := by
      refine stdSimplex.ext (funext fun i => ?_)
      rw [opposite_apply (by rwa [h0]), h0]
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · rw [map_apply_of_forall_ne _ fun k => Fin.succAbove_ne i k,
          map_apply_of_forall_ne _ fun k => Fin.succAbove_ne i.succ k, zero_div]
      · rw [map_apply_of_injective Fin.succAbove_right_injective, opposite_apply h,
          ← Fin.succ_succAbove_succ, map_apply_of_injective Fin.succAbove_right_injective]
    rw [coneMap_apply, coneMap_apply, h0, hs]
    rfl

/-- The face of a cone of a point opposite to that point. -/
theorem coneMap_map_succAbove_one (b : E) (f : C(stdSimplex ℝ (Fin 1), E))
    (s : stdSimplex ℝ (Fin 1)) : coneMap b f (stdSimplex.map (Fin.succAbove 1) s) = b := by
  refine coneMap_of_eq_one b f ?_
  have h : (0 : Fin 2) = Fin.succAbove 1 (0 : Fin 1) := rfl
  rw [h, map_apply_of_injective Fin.succAbove_right_injective]
  simp

/-- A cone lies in every convex set that contains the vertex and the base. -/
theorem coneMap_mem {b : E} {f : C(stdSimplex ℝ (Fin (q + 1)), E)} {S : Set E} (hS : Convex ℝ S)
    (hb : b ∈ S) (hf : ∀ s, f s ∈ S) (t : stdSimplex ℝ (Fin (q + 2))) : coneMap b f t ∈ S :=
  hS hb (hf _) (stdSimplex.zero_le t 0) (sub_nonneg.2 (stdSimplex.le_one t 0)) (by ring)

end FurtherNotions.WeightFiltration
