/-
The time on some of the ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime

/-!
# The time on ends

Choose some of the ends of an orbifold.  The time on them, started later, extends to the whole
orbifold as a function which is constant outside of these ends.

## Main definition

* `FurtherProofs.Orbifold.lateTimeOn τ Φ S`: the time on the ends `Φ k` for `k` in `S`.

## Main result

* `FurtherProofs.Orbifold.IsEndSystem.isNeckTime_lateTimeOn`: it is smooth, with derivatives
  of norm at most one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} {S : Set κ}

/-- The time on the ends `Φ k` for `k` in `S`, which runs from `3` on and is constant before and on
the other ends. -/
def lateTimeOn (τ : M → ℝ) (Φ : κ → T.End J) (S : Set κ) (x : M) : ℝ :=
  (⋃ k ∈ S, (Φ k).map.target).indicator (fun x => lateTime (τ x - 1) + 1) x - 1

namespace IsEndSystem

variable (h : IsEndSystem τ Φ)
include h

/-- The time on an end in `S`. -/
theorem lateTimeOn_map {k : κ} (hk : k ∈ S) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
    lateTimeOn τ Φ S ((Φ k).map p) = lateTime ((Φ k).sign * p.1 - 1) := by
  rw [lateTimeOn, indicator_of_mem (mem_biUnion hk ((Φ k).map.map_source hp)), h.apply_map k p hp,
    add_sub_cancel_right]

/-- The points after the start of the time. -/
theorem lateTimeOn_pos_iff {x : M} : 0 < lateTimeOn τ Φ S x ↔
    ∃ k ∈ S, ∃ p : ℝ × (Φ k).Slice, 3 < (Φ k).sign * p.1 ∧ (Φ k).map p = x := by
  constructor
  · intro hx
    by_cases hxS : x ∈ ⋃ k ∈ S, (Φ k).map.target
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxS
      refine ⟨k, hk, (Φ k).map.symm x, ?_, (Φ k).map.right_inv hxk⟩
      have hp := (Φ k).map.map_target hxk
      rw [← (Φ k).map.right_inv hxk, h.lateTimeOn_map hk hp, lateTime_pos_iff] at hx
      linarith
    · rw [lateTimeOn, indicator_of_notMem hxS] at hx
      linarith
  · rintro ⟨k, hk, p, hp, rfl⟩
    rw [h.lateTimeOn_map hk (((Φ k).mem_source_map p).2 (by linarith)), lateTime_pos_iff]
    linarith

/-- The exhaustion has a derivative of norm one on the ends. -/
theorem sum_sq_frameDeriv_eq {x : M} (hx : 0 < τ x) : ∑ i, T.frameDeriv i τ x ^ 2 = 1 := by
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
  have h1 : τ ∘ (Φ k).map =ᶠ[𝓝 p] fun q => (Φ k).sign * q.1 := by
    filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq
    exact h.apply_map k q hq
  have h2 : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × (Φ k).Slice => (Φ k).sign * q.1) p :=
    contMDiffAt_const.mul contMDiffAt_fst
  have h3 (i : Fin (n + 1)) : T.frameDeriv i τ ((Φ k).map p) =
      (Φ k).frame.cylinder.frameDeriv i (fun q => (Φ k).sign * q.1) p := by
    rw [← (Φ k).isIdentification.frameDeriv_comp hp i (h.contMDiff.isDiffFunctionAt _),
      MetricFrame.frameDeriv_congr _ _ h1]
  have h4 (i : Fin n) :
      (Φ k).frame.cylinder.frameDeriv i.succ (fun q => (Φ k).sign * q.1) p = 0 :=
    ((Φ k).frame.frameDeriv_cylinder_succ i h2).trans
      ((Φ k).frame.frameDeriv_fun_const i ((Φ k).sign * p.1) p.2)
  rw [Fin.sum_univ_succ]
  simp only [h3, h4, (Φ k).frame.frameDeriv_cylinder_zero h2]
  simpa [sq] using (Φ k).sign_mul_self

/-- **The time on ends** is smooth, with derivatives of norm at most one. -/
theorem isNeckTime_lateTimeOn (S : Set κ) : T.IsNeckTime (lateTimeOn τ Φ S) := by
  classical
  have h1 (x : M) : lateTimeOn τ Φ S =ᶠ[𝓝 x] (fun _ => -1) ∨
      0 < τ x ∧ lateTimeOn τ Φ S =ᶠ[𝓝 x] fun y => lateTime (τ y - 1) := by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · left
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      have h2 : lateTime (τ y - 1) = -1 := lateTime_of_nonpos (sub_nonpos.2 (le_of_lt hy))
      rw [lateTimeOn, indicator_apply, h2]
      simp
    · have hx0 : 0 < τ x := one_pos.trans_le hx
      obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx0
      have h2 := (Φ k).map.open_target.mem_nhds ((Φ k).map.map_source hp)
      by_cases hk : k ∈ S
      · refine Or.inr ⟨hx0, ?_⟩
        filter_upwards [h2] with y hy
        rw [lateTimeOn, indicator_of_mem (mem_biUnion hk hy), add_sub_cancel_right]
      · left
        filter_upwards [h2] with y hy
        rw [lateTimeOn, indicator_of_notMem, zero_sub]
        intro hy'
        obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
        exact disjoint_left.1 (h.disjoint (ne_of_mem_of_not_mem hl hk)) hyl hy
  refine ⟨isSmoothFunction_iff.2 fun x => ?_, fun x => ?_⟩
  · rcases h1 x with h2 | ⟨-, h2⟩
    · exact ((isSmoothFunction_const _).isSmoothFunctionAt x).congr_of_eventuallyEq h2
    · have h3 : IsSmoothFunction I fun y => lateTime (τ y - 1) :=
        contDiff_lateTime.contMDiff.comp (h.contMDiff.sub contMDiff_const)
      exact (h3.isSmoothFunctionAt x).congr_of_eventuallyEq h2
  · rcases h1 x with h2 | ⟨hx, h2⟩
    · have h3 (i : Fin (n + 1)) : T.frameDeriv i (lateTimeOn τ Φ S) x = 0 := by
        rw [T.frameDeriv_congr i h2]
        exact T.frameDeriv_fun_const i (-1 : ℝ) x
      simp [h3]
    · have h4 : HasDerivAt (fun t => lateTime (t - 1))
          (Real.smoothTransition ((τ x - 1) / 2)) (τ x) := by
        simpa using (hasDerivAt_lateTime (τ x - 1)).comp_sub_const (τ x) 1
      have h3 (i : Fin (n + 1)) : T.frameDeriv i (lateTimeOn τ Φ S) x =
          Real.smoothTransition ((τ x - 1) / 2) * T.frameDeriv i τ x := by
        rw [T.frameDeriv_congr i h2, ← h4.deriv]
        exact T.frameDeriv_comp_real i (p := fun t => lateTime (t - 1)) h4.differentiableAt
          (h.contMDiff.isDiffFunctionAt _)
      simp only [h3, mul_pow, ← Finset.mul_sum, h.sum_sq_frameDeriv_eq hx, mul_one]
      exact pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

end IsEndSystem

end FurtherProofs.Orbifold
