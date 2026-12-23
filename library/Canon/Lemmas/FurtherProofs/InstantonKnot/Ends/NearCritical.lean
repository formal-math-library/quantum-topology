/-
Critical points near connections with small gradient.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class

/-!
# Critical connections near almost critical ones

Let all critical points of a perturbed Chern-Simons function be irreducible and non-degenerate.  By
Newton's method a connection with small gradient has a distance from the critical points which is at
most a constant times the gradient, in the supremum norm and up to gauge transformations.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_norm_sub_le_gradient`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- **Connections with small gradient are near critical points**, up to gauge transformations. -/
theorem exists_norm_sub_le_gradient (hS : S.IsRegular) : ∃ δ > 0, ∃ C > 0, ∀ A, F.IsConnection A →
    ∀ m ≤ δ, (∀ x, ‖S.gradient A x‖ ≤ m) → ∃ X, S.IsCritical X ∧ ∃ g ∈ F.gaugeGroup, ∀ x,
      ‖F.gaugeTransform g A x - X x‖ ≤ C * m := by
  obtain ⟨δ, hδ, c, hc, hgap⟩ := S.exists_norm_le_hessian hS
  obtain ⟨C, hC, hstep⟩ := S.exists_gradient_add_le hδ hc
  refine ⟨min δ (1 / (2 * C)), by positivity, 3 * C, by positivity, fun A hA m hm hv => ?_⟩
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := N)
  obtain rfl | hm0 := ((norm_nonneg _).trans (hv x₀)).eq_or_lt
  · refine ⟨A, S.isCritical_iff.2 ⟨hA, fun x => norm_le_zero_iff.1 (hv x)⟩, 1, one_mem _,
      fun x => ?_⟩
    rw [QuaternionBundle.gaugeTransform_one, sub_self, norm_zero, mul_zero]
  -- the successive approximations
  let P (k : ℕ) (B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
    F.IsConnection B ∧ (∀ x, ‖S.gradient B x‖ ≤ m * (1 / 2) ^ k) ∧
      ∀ x, ‖A x - B x‖ ≤ 2 * C * m * (1 - (1 / 2) ^ k)
  have hP (k : ℕ) : ∃ B, P k B := by
    induction k with
    | zero => exact ⟨A, hA, by simpa using hv, by simp⟩
    | succ k ih =>
      obtain ⟨B, hB, hB1, hB2⟩ := ih
      have hk0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmk : m * (1 / 2) ^ k ≤ δ :=
        (mul_le_of_le_one_right hm0.le hk1).trans (hm.trans (min_le_left _ _))
      obtain ⟨a, ha, ha1, ha2⟩ := hstep B hB _ hmk hB1 (hgap B hB fun x => (hB1 x).trans hmk)
      refine ⟨B + a, hB.add ha, fun x => (ha2 x).trans ?_, fun x => ?_⟩
      · have h1 : C * m ≤ 1 / 2 := by
          have h2 := mul_le_mul_of_nonneg_left (hm.trans (min_le_right _ _)) hC.le
          rwa [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at h2
        calc _ = C * m * (1 / 2) ^ k * (m * (1 / 2) ^ k) := by ring
          _ ≤ 1 / 2 * 1 * (m * (1 / 2) ^ k) := by gcongr
          _ = _ := by ring
      · rw [Pi.add_apply, ← sub_sub]
        refine (norm_sub_le _ _).trans ((add_le_add (hB2 x) (ha1 x)).trans_eq ?_)
        ring
  choose B hB hB1 hB2 using hP
  obtain ⟨X, hX, hlim⟩ := S.exists_isCritical (l := hyperfilter ℕ) hB fun ε hε => by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul m
    rw [mul_zero] at h1
    have h2 : ∀ᶠ k : ℕ in hyperfilter ℕ, m * (1 / 2) ^ k < ε :=
      Nat.hyperfilter_le_atTop (h1.eventually (gt_mem_nhds hε))
    exact h2.mono fun k hk x => (hB1 k x).trans hk.le
  obtain ⟨k, g, hg, hk⟩ := (hlim (C * m) (by positivity)).exists
  refine ⟨X, hX, g, hg, fun x => ?_⟩
  have h1 : ‖F.gaugeTransform g A x - F.gaugeTransform g (B k) x‖ ≤ 2 * C * m :=
    (QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hg.2 x) A (B k)).trans_le
      ((hB2 k x).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F.gaugeTransform g (B k) x) _).trans
    ((add_le_add h1 (hk x)).trans_eq ?_)
  ring

end FurtherProofs.InstantonKnot.SliceTerm
