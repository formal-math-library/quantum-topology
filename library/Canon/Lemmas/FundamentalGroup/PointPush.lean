/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Pushing the base point along a loop

A homotopy that moves the base point along a loop changes the induced map of fundamental groups by
conjugation with this loop.  If a neighbourhood of the base point can be collapsed to it, as in a
manifold, then every loop arises in this way from a homotopy of the identity, and a homotopy that
moves the base point along a trivial loop can be replaced by one that fixes it.

## Main definitions

* `IsCollapsible x`: some neighbourhood of the point `x` can be collapsed to it.

## Main results

* `FundamentalGroup.Concat.map_of_homotopy`: homotopic maps differ by a conjugation.
* `IsCollapsible.exists_map_eq_conj`: every inner automorphism is induced by a self-map.
* `IsCollapsible.homotopicRel`: homotopies that fix the base point.
-/

open Set unitInterval Metric

universe u v

noncomputable section

section Collapse

variable {X : Type u} [TopologicalSpace X]

/-- The identity can be deformed, with `x` fixed, to a map that is `x` where some continuous
function `ρ` with `ρ x = 0` is at most `1`. -/
def IsCollapsible (x : X) : Prop :=
  ∃ (ρ : C(X, ℝ)) (f : C(X, X)), ρ x = 0 ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y, ρ y ≤ 1 → f y = x) ∧
    (ContinuousMap.id X).HomotopicRel f {x}

theorem continuous_ite_mem {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {A B : Set Y}
    [DecidablePred (· ∈ A)] (hA : IsClosed A) (hB : IsOpen B) (hBA : B ⊆ A) {f g : Y → Z}
    (hf : ContinuousOn f A) (hg : ContinuousOn g Bᶜ) (h : ∀ y ∈ A, y ∉ B → f y = g y) :
    Continuous fun y => if y ∈ A then f y else g y :=
  continuous_if (fun y hy => h y (hA.frontier_subset hy) fun hyB =>
      hy.2 (interior_maximal hBA hB hyB)) (hA.closure_eq.symm ▸ hf)
    (hg.mono (closure_minimal (compl_subset_compl.2 hBA) hB.isClosed_compl))

theorem isCollapsible_of_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ e.source) {ε : ℝ} (hε : 0 < ε)
    (hb : closedBall (e x) ε ⊆ e.target) (hc : IsClosed (e.source ∩ e ⁻¹' closedBall (e x) ε)) :
    IsCollapsible x := by
  classical
  set A := e.source ∩ e ⁻¹' closedBall (e x) ε
  let B := e.source ∩ e ⁻¹' ball (e x) ε
  have hB : IsOpen B := e.isOpen_inter_preimage isOpen_ball
  have hBA : B ⊆ A := inter_subset_inter_right _ (preimage_mono ball_subset_closedBall)
  have he : ContinuousOn e A := e.continuousOn.mono inter_subset_left
  have hd : ∀ y ∈ A, y ∉ B → dist (e y) (e x) = ε := fun y hy hyB =>
    le_antisymm hy.2 (not_lt.1 fun h => hyB ⟨hy.1, h⟩)
  let d : C(X, ℝ) := ⟨fun y => if y ∈ A then dist (e y) (e x) / ε else 1,
    continuous_ite_mem hc hB hBA (by fun_prop) continuousOn_const fun y hy hyB => by
      rw [hd y hy hyB, div_self hε.ne']⟩
  have hdA : ∀ y ∈ A, d y = dist (e y) (e x) / ε := fun y hy => if_pos hy
  have hd₀ : ∀ y, 0 ≤ d y := fun y => by
    by_cases hy : y ∈ A
    · rw [hdA y hy]; positivity
    · exact zero_le_one.trans_eq (if_neg hy).symm
  let χ : C(X, ℝ) := ⟨fun y => max 0 (min 1 (2 - 2 * d y)), by fun_prop⟩
  have hχ₀ : ∀ y, 0 ≤ χ y := fun y => le_max_left _ _
  have hχ₁ : ∀ y, χ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hmem : ∀ (t : I), ∀ y ∈ A, e y - (t * χ y : ℝ) • (e y - e x) ∈ closedBall (e x) ε :=
    fun t y hy => by
      rw [mem_closedBall_iff_norm, show e y - (t * χ y : ℝ) • (e y - e x) - e x =
        (1 - t * χ y : ℝ) • (e y - e x) by rw [sub_smul, one_smul]; abel, norm_smul]
      have h₀ := mul_nonneg t.2.1 (hχ₀ y)
      have h₁ := mul_le_one₀ t.2.2 (hχ₀ y) (hχ₁ y)
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans
        (mem_closedBall_iff_norm.1 hy.2)
  let c : C(I × X, X) := ⟨fun q => if q ∈ Prod.snd ⁻¹' A then
      e.symm (e q.2 - (q.1 * χ q.2 : ℝ) • (e q.2 - e x)) else q.2,
    continuous_ite_mem (hc.preimage continuous_snd) (hB.preimage continuous_snd)
      (preimage_mono hBA) (e.symm.continuousOn.comp (by
        have : ContinuousOn (fun q : I × X => e q.2) (Prod.snd ⁻¹' A) :=
          he.comp continuousOn_snd fun _ h => h
        exact this.sub (.smul (by fun_prop) (this.sub continuousOn_const)))
        fun q hq => hb (hmem q.1 q.2 hq)) continuousOn_snd fun q hq hqB => by
          have : χ q.2 = 0 := by
            show max 0 (min 1 (2 - 2 * d q.2)) = 0
            rw [hdA _ hq, hd _ hq hqB, div_self hε.ne']
            norm_num
          rw [this, mul_zero, zero_smul, sub_zero, e.left_inv hq.1]⟩
  have hcx : ∀ t, c (t, x) = x := fun t => (if_pos ⟨hx, mem_closedBall_self hε.le⟩).trans (by
    rw [sub_self, smul_zero, sub_zero, e.left_inv hx])
  refine ⟨⟨fun y => 2 * d y, by fun_prop⟩, ⟨fun y => c (1, y), by fun_prop⟩, ?_,
    fun y => mul_nonneg zero_le_two (hd₀ y), fun y hy => ?_, ⟨⟨⟨c, fun y => ?_, fun y => rfl⟩,
      fun t y hy => ?_⟩⟩⟩
  · show 2 * d x = 0
    rw [hdA x ⟨hx, mem_closedBall_self hε.le⟩, dist_self, zero_div, mul_zero]
  · have hyA : y ∈ A := by
      by_contra h
      have h₁ : d y = 1 := if_neg h
      have h₂ : 2 * d y ≤ 1 := hy
      rw [h₁] at h₂
      norm_num at h₂
    have h₁ : χ y = 1 := by
      have h₂ : 2 * d y ≤ 1 := hy
      show max 0 (min 1 (2 - 2 * d y)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    refine (if_pos hyA).trans ?_
    rw [h₁]
    simp [e.left_inv hx]
  · by_cases hy : y ∈ A
    · refine (if_pos hy).trans ?_
      simp [e.left_inv hy.1]
    · exact if_neg hy
  · obtain rfl : y = x := hy
    exact hcx t

theorem IsOpen.isCollapsible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) (x : U) : IsCollapsible x := by
  have : Nonempty U := ⟨x⟩
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds x.2)
  have h := hU.isOpenEmbedding_subtypeVal
  exact isCollapsible_of_chart (h.toOpenPartialHomeomorph _) trivial hε
    (hb.trans_eq (by simp))
    (isClosed_univ.inter (isClosed_closedBall.preimage continuous_subtype_val))

/-- A point of a manifold is collapsible. -/
theorem isCollapsible_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [ChartedSpace E X] [T2Space X] (x : X) : IsCollapsible x := by
  let e := chartAt E x
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (mem_chart_target E x))
  refine isCollapsible_of_chart e (mem_chart_source E x) hε hb ?_
  rw [← e.symm_image_eq_source_inter_preimage hb]
  exact ((isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hb)).isClosed

end Collapse

namespace FundamentalGroup

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

theorem Concat.map_mk {x : X} {y : Y} {f : C(X, Y)} (hf : f x = y) (p : Path x x) :
    Concat.map f hf (Concat.mk p) = Concat.mk ((p.map f.continuous).cast hf.symm hf.symm) :=
  congrArg MulOpposite.op (mapOfEq_apply _ _ _)

theorem Concat.exists_mk_eq {x : X} (α : Concat X x) : ∃ p, Concat.mk p = α := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath α.unop)
  exact ⟨p, congrArg (fun q => MulOpposite.op (fromPath q)) hp⟩

/-- Homotopic maps differ on the fundamental group by the loop along which the homotopy moves the
base point. -/
theorem Concat.map_of_homotopy {x : X} {y : Y} {f g : C(X, Y)} (hf : f x = y) (hg : g x = y)
    (H : f.Homotopy g) {γ : Path y y} (hγ : ∀ t, H (t, x) = γ t) (α : Concat X x) :
    Concat.map g hg α = (Concat.mk γ)⁻¹ * Concat.map f hf α * Concat.mk γ := by
  obtain ⟨p, rfl⟩ := α.exists_mk_eq
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine (congrArg (Concat.mk γ * ·) (Concat.map_mk hg p)).trans
    (Eq.trans ?_ (congrArg (· * Concat.mk γ) (Concat.map_mk hf p).symm))
  rw [Concat.mk_mul_mk, Concat.mk_mul_mk]
  have h := congrArg (fun q => q.cast hf.symm hg.symm)
    (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p))
  refine congrArg (fun q => MulOpposite.op (fromPath q)) (Eq.trans ?_ (h.symm.trans ?_)) <;>
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)) <;>
    simp [Path.trans_apply, hγ]

theorem Concat.map_of_homotopicRel {x : X} {y : Y} {f g : C(X, Y)} (hf : f x = y) (hg : g x = y)
    (H : f.HomotopicRel g {x}) (α : Concat X x) : Concat.map g hg α = Concat.map f hf α := by
  obtain ⟨H⟩ := H
  refine (Concat.map_of_homotopy hf hg H.toHomotopy (γ := .refl y)
    (fun t => (H.eq_fst t rfl).trans hf) α).trans ?_
  exact (congrArg₂ (· * ·) (congrArg (· * Concat.map f hf α) inv_one) rfl).trans (by
    rw [one_mul]; exact mul_one _)

end FundamentalGroup

namespace IsCollapsible

open FundamentalGroup

variable {X : Type u} [TopologicalSpace X] {x : X}

/-- The fundamental group is conjugated by any of its elements under some self-map: the base point
can be pushed along a loop. -/
theorem exists_map_eq_conj (hx : IsCollapsible x) (κ : Concat X x) :
    ∃ (h : C(X, X)) (hx : h x = x), ∀ α, Concat.map h hx α = κ⁻¹ * α * κ := by
  obtain ⟨γ, rfl⟩ := κ.exists_mk_eq
  obtain ⟨ρ, f, hρx, hρ, hf, H⟩ := hx
  let k : C(I × X, X) := ⟨fun q => if ρ q.2 ≤ 1 then γ.extend (q.1 * (1 - ρ q.2)) else f q.2,
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun q hq => by
      rw [hf _ hq.le, hq, sub_self, mul_zero, γ.extend_zero]⟩
  let h : C(X, X) := ⟨fun y => k (1, y), by fun_prop⟩
  have hx₀ : ρ x ≤ 1 := hρx.trans_le zero_le_one
  have hk : ∀ t, k (t, x) = γ t := fun t => (if_pos hx₀).trans (by simp [hρx])
  have hhx : h x = x := (hk 1).trans γ.target
  let H₂ : f.Homotopy h := ⟨k, fun y => by
    by_cases hy : ρ y ≤ 1
    · exact (if_pos hy).trans (by simp [hf y hy])
    · exact if_neg hy, fun _ => rfl⟩
  refine ⟨h, hhx, fun α => ?_⟩
  have h₀ : Concat.map (.id X) rfl α = α := by
    obtain ⟨p, rfl⟩ := α.exists_mk_eq
    exact Concat.map_mk rfl p
  rw [Concat.map_of_homotopy (hf x hx₀) hhx H₂ hk]
  exact congrArg ((Concat.mk γ)⁻¹ * · * Concat.mk γ)
    ((Concat.map_of_homotopicRel rfl (hf x hx₀) H α).trans h₀)

/-- A homotopy that moves the base point along a trivial loop can be replaced by one that fixes
it. -/
theorem homotopicRel (hx : IsCollapsible x) {Y : Type v} [TopologicalSpace Y] {y : Y}
    {a b : C(X, Y)} (ha : a x = y) (hb : b x = y) (H : a.Homotopy b) {δ : Path y y}
    (hδ : ∀ t, H (t, x) = δ t) (D : (Path.refl y).Homotopic δ) : a.HomotopicRel b {x} := by
  obtain ⟨ρ, f, hρx, hρ, hf, K⟩ := hx
  obtain ⟨D⟩ := D
  have hK : ∀ c : C(X, Y), c.HomotopicRel (c.comp f) {x} := fun c => K.comp_continuousMap c
  refine (hK a).trans (.trans ?_ (hK b).symm)
  let k : C(I × X, Y) := ⟨fun q => if ρ q.2 ≤ 1 then D (projIcc 0 1 zero_le_one (ρ q.2), q.1)
      else H (q.1, f q.2), Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun q hq => by
      rw [hf _ hq.le, hq, projIcc_right, hδ]
      exact D.apply_one q.1⟩
  refine ⟨⟨⟨k, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
  · by_cases hz : ρ z ≤ 1
    · exact (if_pos hz).trans ((D.source _).trans (ha.symm.trans (congrArg a (hf z hz).symm)))
    · exact (if_neg hz).trans (H.apply_zero _)
  · by_cases hz : ρ z ≤ 1
    · exact (if_pos hz).trans ((D.target _).trans (hb.symm.trans (congrArg b (hf z hz).symm)))
    · exact (if_neg hz).trans (H.apply_one _)
  · obtain rfl : z = x := hz
    have hx₀ : ρ z ≤ 1 := hρx.trans_le zero_le_one
    refine (if_pos hx₀).trans ?_
    rw [hρx, projIcc_left]
    exact (D.apply_zero t).trans (ha.symm.trans (congrArg a (hf z hx₀).symm))

end IsCollapsible
