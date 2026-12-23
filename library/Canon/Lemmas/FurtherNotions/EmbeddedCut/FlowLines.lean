import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moving points along the lines of a flow

Each point of a space with a flow `A` is moved along its line by the time that a function `τ`
gives. If `τ` changes slowly along the lines, this is a bijection. Across a regular level in the
interior of a compact manifold there is a flow that raises the function at unit speed.

## Main results

* `FurtherNotions.EmbeddedCut.exists_inverse_along_flow`: the inverse.
* `FurtherNotions.EmbeddedCut.exists_flow_across_level`: the flow across a level.
-/

open Set Function Topology Filter Manifold
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherNotions.EmbeddedCut

/-- If the time `τ` changes slowly along the lines of the flow `A`, the points moved along their
lines by the time `τ` can be moved back. -/
theorem exists_inverse_along_flow {P : Type*} {A : ℝ → P → P} (h0 : ∀ x, A 0 x = x)
    (hadd : ∀ s t x, A (s + t) x = A s (A t x)) {τ : P → ℝ}
    (hτ : ∀ x s, |τ (A s x) - τ x| ≤ |s| / 2) :
    ∃ θ : P → P, (∀ y, A (τ (θ y)) (θ y) = y) ∧ ∀ x, θ (A (τ x) x) = x := by
  have hc (y : P) : ContractingWith (1 / 2) fun t => τ (A (-t) y) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    have h := hτ (A (-t) y) (t - s)
    rw [← hadd, show t - s + -t = -s by ring] at h
    rw [Real.dist_eq, dist_comm, Real.dist_eq]
    simpa [div_eq_inv_mul] using h
  refine ⟨fun y => A (-(hc y).fixedPoint) y, fun y => ?_, fun x => ?_⟩
  · have h : τ (A (-(hc y).fixedPoint) y) = (hc y).fixedPoint := (hc y).fixedPoint_isFixedPt
    rw [h, ← hadd, add_neg_cancel, h0]
  · have hx : A (-τ x) (A (τ x) x) = x := by rw [← hadd, neg_add_cancel, h0]
    have h : τ x = (hc (A (τ x) x)).fixedPoint :=
      (hc _).fixedPoint_unique (by rw [IsFixedPt, hx])
    change A (-(hc (A (τ x) x)).fixedPoint) (A (τ x) x) = x
    rw [← h, hx]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Across a regular level in the interior of a compact manifold there is a flow that raises the
function at unit speed near the level and fixes the points far from it. -/
theorem exists_flow_across_level {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {c r : ℝ}
    (hr : 0 < r) (hint : ∀ x, |h x - c| ≤ r → I.IsInteriorPoint x)
    (hc : ∀ x, h x = c → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (δ : ℝ) (A : ℝ → M → M), 0 < δ ∧ δ < r ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => A p.1 p.2) ∧ (∀ x, A 0 x = x) ∧
      (∀ s t x, A (s + t) x = A s (A t x)) ∧
      ∀ x s, |h x - c| ≤ δ → |h x + s - c| ≤ δ → h (A s x) = h x + s := by
  obtain ⟨δ, hδ, hδr, hreg⟩ := exists_pos_forall_abs_sub_le_mfderiv_ne_zero hh hr
    (isClosed_Icc.preimage hh.continuous).isCompact hc
  have hK : IsClosed (h ⁻¹' Icc (c - δ) (c + δ)) := isClosed_Icc.preimage hh.continuous
  have hmem {x : M} : h x ∈ Icc (c - δ) (c + δ) ↔ |h x - c| ≤ δ := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  obtain ⟨Y, hY, hY1⟩ := exists_field_mfderiv_eq_one hh hK fun x hx => hreg x (hmem.1 hx)
  -- the field, cut off outside the band
  let κ : ContDiffBump c := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hκ0 (x : M) (hx : h x ∉ Icc (c - δ) (c + δ)) : κ (h x) = 0 :=
    κ.zero_of_le_dist (not_le.1 fun h' => hx (hmem.2 h')).le
  obtain ⟨A, hA, hA0, hAc, hAadd, -, -, -⟩ := exists_contMDiff_flow (v := fun x => κ (h x) • Y x)
    (ContMDiff.smul_section (κ.contDiff.contMDiff.comp hh) hY) hK.isCompact
    (fun x hx => hint x ((hmem.1 hx).trans hδr.le)) fun x hx => by rw [hκ0 x hx, zero_smul]
  have hu (x : M) (t : ℝ) : HasDerivAt (fun t => h (A t x)) (κ (h (A t x))) t := by
    refine (hasDerivAt_comp_of_hasMFDerivAt (f := h) ((hh _).mdifferentiableAt (by simp))
      (hAc x t)).congr_deriv ?_
    rw [map_smul]
    by_cases hx : h (A t x) ∈ Icc (c - δ) (c + δ)
    · rw [hY1 _ hx]
      exact mul_one _
    · rw [hκ0 _ hx]
      exact zero_smul ℝ _
  refine ⟨δ / 2, A, half_pos hδ, (half_lt_self hδ).trans hδr, hA, hA0, hAadd, fun x s hx hs => ?_⟩
  have hI {u : ℝ} : |u - c| ≤ δ / 2 ↔ u ∈ Icc (c - δ / 2) (c + δ / 2) := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have h1 := eq_add_of_hasDerivAt_comp (hu x) (fun _ => κ.nonneg) (fun _ => κ.le_one)
    (fun u hu => κ.one_of_mem_closedBall (hI.2 hu)) (r := s) (by rw [hA0]; exact hI.1 hx)
    (by rw [hA0]; exact hI.1 hs)
  rwa [hA0] at h1

end FurtherNotions.EmbeddedCut
