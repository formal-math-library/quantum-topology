/-
One-forms along loops from functions that are cut off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FieldOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.PushOrder

/-!
# Functions along loops that are cut off

A function of the time and the parameter of a loop is multiplied by a smooth function with compact
support in a box.  The one-form with these values along the loops is smooth if the function is, and
its size at a point is bounded by that of the function.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.iteratedDeriv_spread`: derivatives in a parameter.
* `FurtherProofs.InstantonKnot.LoopSystem.isSmoothFamily_spread_smul`: smooth families.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_enorm_spread_smul_le`,
  `FurtherProofs.InstantonKnot.LoopSystem.exists_orderSize_spread_smul_le`: the sizes.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) {k : ι} (b : Box T (S.loop k))
  {χ : ℝ × Plane → ℝ}

omit [CompleteSpace E] in
/-- The derivatives of all orders in a parameter. -/
theorem iteratedDeriv_spread {w : ℝ → ℝ × Plane → ℍ[ℝ]} (m : ℕ)
    (hw : ∀ p, ContDiff ℝ m fun s => w s p) (x : N) (s : ℝ) :
    iteratedDeriv m (fun s => S.spread b (w s) x) s =
      S.spread b (fun p => iteratedDeriv m (fun s => w s p) s) x := by
  induction m generalizing s with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun s => S.spread b (w s) x) = _ from
      funext (ih fun p => (hw p).of_le (by norm_cast; omega))]
    refine (S.hasDerivAt_spread b (fun p => ?_) x).deriv
    rw [iteratedDeriv_succ]
    exact ((hw p).differentiable_iteratedDeriv m (by norm_cast; omega) s).hasDerivAt

variable (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχb : tsupport χ ⊆ b.map.source)
include hχ hχc hχb

/-- **The norm** of the one-form. -/
theorem exists_enorm_spread_smul_le : ∃ C : ℝ≥0, ∀ (w : ℝ × Plane → ℍ[ℝ]) (R : ℝ≥0∞) (x : N),
    (∀ p ∈ tsupport χ, S.loop k p = x → ‖w p‖ₑ ≤ R) →
      ‖S.spread b (fun p => χ p • w p) x‖ₑ ≤ C * R := by
  obtain ⟨D, hD⟩ := S.exists_enorm_spread_le b hχc hχb
  obtain ⟨B, hB⟩ := (HasBoundedDerivs.of_hasCompactSupport (n := 0) hχ hχc).exists_enorm_le
  refine ⟨D * B, fun w R x h => (hD _ (fun p hp => ?_) x).trans ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right (indicator_apply_le' (fun hx => ?_) fun _ => zero_le) _
  obtain ⟨p, hp, rfl⟩ := hx
  rw [b.invFun_map (hχb hp), enorm_smul]
  exact mul_le_mul' (hB p) (h p hp rfl)

variable [T2Space N] (hχS : tsupport χ ⊆ S.domain)
include hχS

/-- **Smooth families** of functions. -/
theorem isSmoothFamily_spread_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {w : Z → ℝ × Plane → ℍ[ℝ]} (hw : ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => w z.1 z.2) :
    F.forms.IsSmoothFamily univ fun z => S.spread b fun p => χ p • w z p :=
  S.isSmoothFamily_spread b hχc hχb hχS ((hχ.comp contDiff_snd).smul hw) fun z p hp => by
    rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]

/-- **The covariant derivatives** of the one-form. -/
theorem exists_orderSize_spread_smul_le (m : ℕ) : ∃ C : ℝ≥0, ∀ w : ℝ → ℝ × Plane → ℍ[ℝ],
    (ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => w z.1 z.2) → ∀ (t : ℝ) (x : N) (R B : ℝ≥0), 1 ≤ R →
      (∀ p ∈ tsupport χ, S.loop k p = x → ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (t, p)‖ₑ ≤ B * R ^ i) →
        F.forms.cylinder.orderSize m (fun q => S.spread b (fun p => χ p • w q.1 p) q.2) (t, x) ≤
          C * B * R ^ m := by
  have h0 (w : ℝ × Plane → ℍ[ℝ]) (p : ℝ × Plane) (hp : p ∉ tsupport χ) : χ p • w p = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  obtain ⟨C, hC⟩ := S.exists_orderSize_push_le k b hχc hχb hχS m
  obtain ⟨C', hC'⟩ := exists_sum_enorm_iteratedFDeriv_smul_le (Y := ℍ[ℝ]) (m := m)
    ((HasBoundedDerivs.of_hasCompactSupport hχ hχc).comp_clm (.snd ℝ ℝ (ℝ × Plane)))
  refine ⟨C * C', fun w hw t x R B hR h => ?_⟩
  by_cases hx : x ∈ S.loop k '' tsupport χ
  · obtain ⟨p, hp, rfl⟩ := hx
    refine (hC (fun z => χ z.2 • w z.1 z.2) ((hχ.comp contDiff_snd).smul hw)
      (fun t => h0 (w t)) t p hp).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (C' : ℝ≥0∞)]
    exact mul_le_mul_right (hC' _ (hw.of_le (mod_cast le_top)) (t, p) R B hR (h p hp rfl)) _
  · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' => hx ?_).trans_le zero_le
    have h9 : IsClosed (Prod.snd ⁻¹' (S.loop k '' tsupport χ) : Set (ℝ × N)) :=
      (hχc.isCompact.image (S.contMDiff_loop k).continuous).isClosed.preimage continuous_snd
    refine closure_minimal (fun q hq => ?_) h9 h'
    by_contra hq'
    exact hq (b.push_eq_zero (K := tsupport χ)
      (fun p hp => (congrArg _ (h0 (w q.1) p hp)).trans (map_zero _)) hq')

end FurtherProofs.InstantonKnot.LoopSystem
