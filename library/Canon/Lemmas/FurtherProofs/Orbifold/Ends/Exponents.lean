/-
Exponents of weights over four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weight

/-!
# Exponents of weights over orbifolds with ends

Over a four-orbifold with cylindrical ends the exponent of a weight is a function which depends on
the time alone on each end and vanishes on the rest of the orbifold.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsExponent`: these functions.
-/

open scoped Manifold ContDiff NNReal Topology
open Filter Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- On each end the function `φ` is a function of the time with bounded derivatives, the first of
them at most `r`, and it vanishes before the ends begin. -/
structure IsExponent (W : F.Ends N ε) (r : ℝ) (φ : M → ℝ) : Prop where
  nonneg : 0 ≤ r
  exists_eq_zero : ∃ η > 0, ∀ x, W.time x < η → φ x = 0
  exists_eq (k : κ) : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t, |deriv s t| ≤ r) ∧
    (∀ m, ∃ C : ℝ≥0, ∀ t, |iteratedDeriv (m + 1) s t| ≤ C) ∧
      ∀ t y, 0 < ε k * t → φ ((W.endAt k).map (t, y)) = s t

namespace IsExponent

variable {W : F.Ends N ε} {r : ℝ} {φ : M → ℝ} (h : W.IsExponent r φ)
include h

/-- A weight near a point. -/
private theorem eventuallyEq_or (x : M) : φ =ᶠ[𝓝 x] (fun _ => 0) ∨
    ∃ k, ∃ p ∈ (W.endAt k).map.source, (W.endAt k).map p = x ∧ ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧
      (∀ t, |deriv s t| ≤ r) ∧ φ ∘ (W.endAt k).map =ᶠ[𝓝 p] fun q => s q.1 := by
  obtain ⟨η, hη, h0⟩ := h.exists_eq_zero
  rcases lt_or_ge (W.time x) η with hx | hx
  · exact .inl (((W.isEndSystem.contMDiff.continuous.tendsto x).eventually_lt_const hx).mono h0)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hη.trans_le hx)
    obtain ⟨s, hs, hr, -, h1⟩ := h.exists_eq k
    exact .inr ⟨k, p, hp, rfl, s, hs, hr, Filter.mem_of_superset
      ((W.endAt k).map.open_source.mem_nhds hp) fun q hq =>
        h1 q.1 q.2 (((W.endAt k).mem_source_map q).1 hq)⟩

theorem isSmoothFunction : IsSmoothFunction I φ := isSmoothFunction_iff.2 fun x => by
  rcases h.eventuallyEq_or x with h1 | ⟨k, p, hp, rfl, s, hs, -, h1⟩
  · exact ((isSmoothFunction_const (0 : ℝ)).isSmoothFunctionAt x).congr_of_eventuallyEq h1
  · have h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun q : ℝ × (N k).Slice => s q.1 :=
      hs.contMDiff.comp contMDiff_fst
    exact ((W.endAt k).isIdentification.toIsIdentification.isSmoothFunctionAt_comp_iff hp).1
      ((h2.isSmoothFunctionAt p).congr_of_eventuallyEq h1)

theorem abs_frameDeriv_le (x : M) (i : Fin 4) : |T.frameDeriv i φ x| ≤ r := by
  rcases h.eventuallyEq_or x with h1 | ⟨k, p, hp, rfl, s, hs, h2, h1⟩
  · rw [T.frameDeriv_congr i h1, T.frameDeriv_fun_const, abs_zero]
    exact h.nonneg
  · rw [← (W.endAt k).isIdentification.toIsIdentification.frameDeriv_comp hp i
      (h.isSmoothFunction.isDiffFunctionAt _), (N k).frame.cylinder.frameDeriv_congr i h1]
    exact (N k).frame.abs_frameDeriv_comp_fst_le
      (hs.differentiable (by simp) _).hasDerivAt (h2 _) i

theorem toIsExponent : T.IsExponent φ := ⟨h.isSmoothFunction, r, h.abs_frameDeriv_le⟩

/-- The growth of a weight. -/
theorem exists_le : ∃ c, ∀ x, φ x ≤ c + r * W.time x := by
  obtain ⟨b, hb⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
    W.isEndSystem.contMDiff.continuous.continuousOn
  obtain ⟨η, hη, h0⟩ := h.exists_eq_zero
  refine ⟨r * |b|, fun x => ?_⟩
  rcases lt_or_ge (W.time x) η with hx | hx
  · have h1 : -|b| ≤ W.time x := by
      rcases le_or_gt (W.time x) 0 with hx' | hx'
      · exact (abs_le.1 ((hb x hx').trans (le_abs_self b))).1
      · linarith [abs_nonneg b]
    rw [h0 x hx, ← mul_add]
    exact mul_nonneg h.nonneg (by linarith)
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hη.trans_le hx)
  obtain ⟨s, hs, hr, -, h1⟩ := h.exists_eq k
  have h2 {t : ℝ} (ht : 0 < ε k * t) : W.time ((W.endAt k).map (t, y)) = ε k * t :=
    W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map _).2 ht)
  have ht := ((W.endAt k).mem_source_map _).1 hp
  have hε := W.sign_mul_self k
  have h3 : ε k * (ε k * (η / 2)) = η / 2 := by rw [← mul_assoc, hε, one_mul]
  have h4 := (half_pos hη).trans_eq h3.symm
  have h5 : s (ε k * (η / 2)) = 0 := by
    rw [← h1 _ y h4]
    exact h0 _ (by rw [h2 h4, h3]; linarith)
  have h6 := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hr x)
    (mem_univ (ε k * (η / 2))) (mem_univ t)
  have h7 : |t - ε k * (η / 2)| ≤ ε k * t := by
    have h8 : |ε k| = 1 := (W.toEnd k).toEnd.abs_sign
    have h9 : η ≤ ε k * t := hx.trans_eq (h2 ht)
    rw [← one_mul |_|, ← h8, ← abs_mul, mul_sub, h3, abs_of_nonneg] <;> linarith
  rw [h5, sub_zero] at h6
  have h8 := (le_abs_self _).trans (h6.trans (mul_le_mul_of_nonneg_left h7 h.nonneg))
  exact ((h1 t y ht).trans_le (h8.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg
    (abs_nonneg b))))).trans_eq (congrArg (r * |b| + r * ·) (h2 ht).symm)

end IsExponent

end FurtherProofs.Orbifold.QuaternionBundle.Ends
