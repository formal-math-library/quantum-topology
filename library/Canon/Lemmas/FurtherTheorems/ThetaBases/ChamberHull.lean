/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Cone
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The interior of a cluster chamber

A point whose first coordinates lie inside the convex hull of the non-negative combinations of the
vectors of a seed with principal coefficients lies in the open cone of these vectors.

## Main statements

* `FurtherTheorems.ThetaBases.mem_chamberCone_of_mem_interior`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Finset Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+}
  {v : ι ⊕ ι → ι ⊕ ι → ℤ}

/-- **The interior of the chamber** of a seed is in the open cone of its vectors. -/
theorem mem_chamberCone_of_mem_interior (hv : ∀ i, v (.inr i) = Pi.single (.inr i) 1)
    {S : Set (ι → ℝ)} (hS : ∀ y ∈ S, ∃ (g : ι → ℤ) (a : ι ⊕ ι → ℤ),
      (y = fun i => (dualBasisPoint d g i : ℝ)) ∧ (∀ i ∈ ex, 0 ≤ a (.inl i)) ∧
        ∑ s, a s • v s = Sum.elim g 0)
    {Q : ι ⊕ ι → ℝ} (hQ : Q ∘ Sum.inl ∈ interior (convexHull ℝ S)) :
    Q ∈ chamberCone (ex.map Function.Embedding.inl) (Sum.elim d d) v := by
  set D : ι ⊕ ι → ι ⊕ ι → ℝ := fun s t => (dualBasisPoint (Sum.elim d d) (v s) t : ℝ) with hD
  have hDr : ∀ i t, D (.inr i) t =
      if t = .inr i then ((multiplierLcm d / d i : ℕ) : ℝ) else 0 := fun i t => by
    by_cases h : t = .inr i
    · simp [hD, hv, h, cast_dualBasisPoint, multiplierLcm_sumElim_self]
    · simp [hD, hv, h, cast_dualBasisPoint]
  set C : Set (ι → ℝ) := {y | ∃ c : ι → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
    ∀ b, y b = ∑ i, c i * D (.inl i) (.inl b)} with hC
  have hCconv : Convex ℝ C := by
    rintro y ⟨c, hc, hy⟩ y' ⟨c', hc', hy'⟩ r r' hr hr' -
    refine ⟨fun i => r * c i + r' * c' i, fun i hi =>
      add_nonneg (mul_nonneg hr (hc i hi)) (mul_nonneg hr' (hc' i hi)), fun b => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, hy', Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSC : S ⊆ C := by
    intro y hy
    obtain ⟨g, a, rfl, ha, hg⟩ := hS y hy
    refine ⟨fun i => (a (.inl i) : ℝ), fun i hi => Int.cast_nonneg (ha i hi), fun b => ?_⟩
    have h := congrFun hg (.inl b)
    rw [Finset.sum_apply, Fintype.sum_sum_type] at h
    simp only [hv, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, ne_eq, reduceCtorEq,
      not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Finset.sum_const_zero, add_zero] at h
    simp only [hD, dualBasisPoint, ← h, Sum.elim_inl, multiplierLcm_sumElim_self]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQC := interior_mono (convexHull_min hSC hCconv) hQ
  -- move a little against the sum of the vectors
  set w : ι → ℝ := fun b => ∑ i, D (.inl i) (.inl b) with hw
  have hlim : Filter.Tendsto (fun t : ℝ => Q ∘ Sum.inl - t • w) (𝓝[>] 0) (𝓝 (Q ∘ Sum.inl)) := by
    have hcont : Continuous fun t : ℝ => Q ∘ Sum.inl - t • w := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨c, hc, hct⟩, ht⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hQC)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have hL : ∀ i, ((multiplierLcm d / d i : ℕ) : ℝ) ≠ 0 := fun i => by
    exact_mod_cast multiplierLcm_div_ne_zero d i
  refine ⟨Sum.elim (fun i => c i + t) fun i => (Q (.inr i) -
      ∑ j, (c j + t) * D (.inl j) (.inr i)) / ((multiplierLcm d / d i : ℕ) : ℝ),
    fun s hs => ?_, funext fun s => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hs
    exact add_pos_of_nonneg_of_pos (hc i hi) ht
  · rw [Finset.sum_apply, Fintype.sum_sum_type]
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
    change Q s = ∑ i, (c i + t) * D (.inl i) s + ∑ i, _ * D (.inr i) s
    simp only [hDr]
    rcases s with b | b
    · have h := hct b
      simp only [Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hw] at h
      simp only [reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, add_zero, add_mul,
        Finset.sum_add_distrib, ← h, ← Finset.mul_sum]
      ring
    · simp [div_mul_cancel₀ _ (hL b)]

end FurtherTheorems.ThetaBases
