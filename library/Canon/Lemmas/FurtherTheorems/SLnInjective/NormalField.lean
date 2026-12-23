/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth fields on the side of a framing

A vector is on the side of the framing of a framed curve if its product with the part of the
framing that is orthogonal to the velocity is positive.  The framing may then be moved to this
vector along a straight line.  Finitely many framed curves have a common smooth field of such
vectors, which may be prescribed on a closed set.

## Main results

* `FurtherTheorems.SLnInjective.exists_contDiff_inner_pos`: the field.
-/

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A positive multiple of the component of `f` that is orthogonal to `v`. -/
def normalPart (v f : V) : V :=
  ‖v‖ ^ 2 • f - ⟪f, v⟫ • v

theorem inner_normalPart_right (v f : V) : ⟪v, normalPart v f⟫ = 0 := by
  rw [normalPart, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm]
  ring

theorem inner_normalPart_pos {v f : V} (h : LinearIndependent ℝ ![v, f]) :
    0 < ⟪f, normalPart v f⟫ := by
  have h1 : ⟪f, v⟫ ^ 2 < ‖f‖ ^ 2 * ‖v‖ ^ 2 := by
    refine lt_of_le_of_ne (by
      have := abs_real_inner_le_norm f v
      rw [← mul_pow, ← sq_abs]
      gcongr) fun h2 => ?_
    have h3 : ‖(⟪f, v⟫ : ℝ)‖ = ‖f‖ * ‖v‖ := by
      rw [Real.norm_eq_abs, ← abs_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg v))]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [h2, mul_pow])
    obtain ⟨r, hr, h4⟩ := (norm_inner_eq_norm_iff (𝕜 := ℝ) (h.ne_zero 1) (h.ne_zero 0)).1 h3
    have h5 := (LinearIndependent.pair_iff.1 h) (-1) r (by
      rw [show v = r • f from h4, neg_one_smul, neg_add_cancel])
    exact absurd h5.1 (by norm_num)
  rw [normalPart, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith

/-- On one side of the line of `v` the vectors between `f` and `x` are independent of `v`. -/
theorem linearIndependent_of_inner_pos {v f x : V} (h : LinearIndependent ℝ ![v, f])
    (hx : 0 < ⟪x, normalPart v f⟫) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![v, (1 - r) • f + r • x] := by
  have h1 := inner_normalPart_pos h
  have h2 : 0 < ⟪(1 - r) • f + r • x, normalPart v f⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases hr.1.eq_or_lt with rfl | h0
    · simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) h1.le) (mul_pos h0 hx)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h3 : b * ⟪(1 - r) • f + r • x, normalPart v f⟫ = 0 := by
    have h4 := congrArg (fun z => ⟪z, normalPart v f⟫) hab
    rwa [inner_add_left, real_inner_smul_left, inner_normalPart_right, mul_zero, zero_add,
      real_inner_smul_left, inner_zero_left] at h4
  have hb : b = 0 := (mul_eq_zero.1 h3).resolve_right h2.ne'
  rw [hb, zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.1 hab).resolve_right (h.ne_zero 0), hb⟩

/-- **A field of vectors on given sides of curves.**  Let finitely many curves `g i` on compact
sets `T i` of times have continuous vectors `N i` that depend on the point only, and let the vector
`u` have positive products with them near the closed set `D`.  Then there is a smooth field which
is `u` on `D` and has positive products with all these vectors. -/
theorem exists_contDiff_inner_pos [FiniteDimensional ℝ V] {ι : Type*} [Finite ι] {g N : ι → ℝ → V}
    {T : ι → Set ℝ} (hT : ∀ i, IsCompact (T i)) (hg : ∀ i, ContinuousOn (g i) (T i))
    (hN : ∀ i, ContinuousOn (N i) (T i)) (h0 : ∀ i, ∀ t ∈ T i, N i t ≠ 0)
    (hgN : ∀ i j, ∀ t ∈ T i, ∀ t' ∈ T j, g i t = g j t' → N i t = N j t') {D O : Set V} {u : V}
    (hD : IsClosed D) (hO : IsOpen O) (hDO : D ⊆ O)
    (hu : ∀ i, ∀ t ∈ T i, g i t ∈ O → 0 < ⟪u, N i t⟫) :
    ∃ X : V → V, ContDiff ℝ ∞ X ∧ (∀ q ∈ D, X q = u) ∧ ∀ i, ∀ t ∈ T i, 0 < ⟪X (g i t), N i t⟫ := by
  have key : ∀ c q, (∀ i, ∀ t ∈ T i, g i t = q → 0 < ⟪c, N i t⟫) →
      ∀ᶠ y in 𝓝 q, ∀ i, ∀ t ∈ T i, g i t = y → 0 < ⟪c, N i t⟫ := by
    intro c q hc
    refine eventually_all.2 fun i => ?_
    have hcl : IsClosed (g i '' {t ∈ T i | ⟪c, N i t⟫ ≤ 0}) := by
      refine (IsCompact.image_of_continuousOn ?_ ((hg i).mono fun t ht => ht.1)).isClosed
      refine (hT i).of_isClosed_subset ?_ fun t ht => ht.1
      exact (continuousOn_const.inner (𝕜 := ℝ) (hN i)).preimage_isClosed_of_isClosed (hT i).isClosed
        (isClosed_Iic (a := (0 : ℝ)))
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨t, ht, htq⟩ => not_lt.2 ht.2 (hc i t ht.1 htq)]
      with y hy t ht hty
    exact not_le.1 fun h => hy ⟨t, ⟨ht, h⟩, hty⟩
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, V) (F := V)
    (t := fun q => {x | (q ∈ D → x = u) ∧ ∀ i, ∀ t ∈ T i, g i t = q → 0 < ⟪x, N i t⟫})
    (fun q x hx y hy a b ha hb hab => ⟨fun hq => by
      rw [hx.1 hq, hy.1 hq, ← add_smul, hab, one_smul], fun i t ht htq => by
      have h1 := hx.2 i t ht htq
      have h2 := hy.2 i t ht htq
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        subst hab
        simpa using h2
      · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)⟩) fun q => by
    by_cases hq : q ∈ D
    · refine ⟨u, ?_⟩
      filter_upwards [hO.mem_nhds (hDO hq)] with y hy
      exact ⟨fun _ => rfl, fun i t ht hty => hu i t ht (hty ▸ hy)⟩
    · obtain ⟨c, hc⟩ : ∃ c, ∀ i, ∀ t ∈ T i, g i t = q → 0 < ⟪c, N i t⟫ := by
        by_cases h : ∃ i, ∃ t ∈ T i, g i t = q
        · obtain ⟨i, t, ht, htq⟩ := h
          refine ⟨N i t, fun j t' ht' htq' => ?_⟩
          rw [hgN j i t' ht' t ht (htq'.trans htq.symm)]
          exact real_inner_self_pos.2 (h0 i t ht)
        · push Not at h
          exact ⟨0, fun i t ht htq => absurd htq (h i t ht)⟩
      refine ⟨c, ?_⟩
      filter_upwards [hD.isOpen_compl.mem_nhds hq, key c q hc] with y hy hy'
      exact ⟨fun hyD => absurd hyD hy, hy'⟩
  exact ⟨X, X.contMDiff.contDiff, fun q hq => (hX q).1 hq, fun i t ht => (hX _).2 i t ht rfl⟩

end FurtherTheorems.SLnInjective
