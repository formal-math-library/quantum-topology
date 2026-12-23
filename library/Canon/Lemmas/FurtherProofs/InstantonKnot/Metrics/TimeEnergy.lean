/-
The curvature of a connection in one direction and its self-dual part for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyComparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OtherEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.StretchedCharge

/-!
# The curvature in the direction of the time

An anti-self-dual form is determined by its components in one direction, for any Riemannian metric.
So the curvature of a connection in the direction of the time and the self-dual part of its
curvature for a second metric bound the energy, on compact sets and for all metrics near a given
one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_energyDensity_le_stretch`: the energies for
  two metrics.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_energyDensity_le_sum`: the
  curvature in the direction of the time.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The density of the charge is small if the curvature in the direction of the time is. -/
private theorem two_mul_chargeDensity_le (F : QuaternionBundle T) (A : M → FormSpace) (x : M)
    {c : ℝ} (hc : 0 < c) : 2 * F.chargeDensity A x ≤
      c * ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 + c⁻¹ * F.energyDensity A x := by
  have h1 (i : Fin 3) : -2 * ⟪F.curvature A 0 i.succ x, F.curvature A (i + 1).succ (i + 2).succ x⟫ ≤
      c * ‖F.curvature A 0 i.succ x‖ ^ 2 +
        c⁻¹ * ‖F.curvature A (i + 1).succ (i + 2).succ x‖ ^ 2 := by
    set a := F.curvature A 0 i.succ x
    set b := F.curvature A (i + 1).succ (i + 2).succ x
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm a b)
    have h3 : c * ‖a‖ ^ 2 + c⁻¹ * ‖b‖ ^ 2 - 2 * (‖a‖ * ‖b‖) = c⁻¹ * (c * ‖a‖ - ‖b‖) ^ 2 := by
      field_simp
      ring
    have h4 : 0 ≤ c⁻¹ * (c * ‖a‖ - ‖b‖) ^ 2 := by positivity
    linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  rw [QuaternionBundle.chargeDensity, QuaternionBundle.energyDensity, Finset.sum_add_distrib]
  have h3 : 0 ≤ c⁻¹ * ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 := by positivity
  linarith

/-- **The energies for two metrics** on a compact set. -/
theorem QuaternionBundle.exists_energyDensity_le_stretch (F : QuaternionBundle T) (G : T.Stretch)
    {K : Set M} (hK : IsCompact K) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ A : M → FormSpace,
      F.forms.IsSmoothAt A x →
        F.energyDensity A x ≤ C * (F.stretch G).energyDensity (G.components A) x := by
  obtain ⟨C, hC⟩ := G.inv.exists_abs_le hK
  refine ⟨(∑ _i : Fin 4, ∑ _j : Fin 4, C ^ 2) ^ 2 + 1, by positivity, fun x hx A hA => ?_⟩
  have h1 := F.energyDensity_le_distortion_mul G hA
  have hd := G.det_pos x
  have h2 : (G.toFun x).det⁻¹ * ∑ i, ‖(F.stretch G).selfDualCurvature (G.components A) i x‖ ^ 2 +
      2 * F.chargeDensity A x = (G.toFun x).det⁻¹ *
        (F.stretch G).energyDensity (G.components A) x := by
    rw [(F.stretch G).energyDensity_eq, F.chargeDensity_stretch G hA]
    field_simp
  rw [h2, ← mul_assoc, MetricFrame.Stretch.distortion, mul_inv_cancel_right₀ hd.ne'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ ((F.stretch G).energyDensity_nonneg _ x))
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (le_add_of_nonneg_right zero_le_one)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    sq_le_sq.2 ((hC x hx i j).trans (le_abs_self C))

/-- **The curvature in the direction of the time and the self-dual part** of the curvature for a
metric near a given one bound the energy for the given one. -/
theorem MetricFrame.IsSmoothFamily.exists_energyDensity_le_sum {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (F : QuaternionBundle T) {K : Set M} (hK : IsCompact K) (l₀ : Λ) : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ∀ A : M → FormSpace, F.forms.IsSmoothAt A x →
        (F.stretch (G l₀)).energyDensity ((G l₀).components A) x ≤
          C * (∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 +
            ∑ i, ‖(F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ^ 2) := by
  obtain ⟨C, hC, h1⟩ := F.exists_energyDensity_le_stretch (G l₀) hK
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (G l₀).continuous_det.continuousOn
  have hD0 : 0 < |D| + 1 := by positivity
  have h2 : ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ((G l).toFun x).det < |D| + 1 :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      hG.continuous_det.continuousAt.eventually_lt continuousAt_const
        (((le_abs_self _).trans ((hD x hx).trans (le_abs_self D))).trans_lt (lt_add_one _))
  refine ⟨8 + 64 * (|D| + 1) ^ 2 * C, by positivity, ?_⟩
  filter_upwards [h2, hG.eventually_energyDensity_le F hK l₀] with l h2 h3 x hx A hA
  have hd := (G l).det_pos x
  have h4 := (h3 x hx A hA).2
  have h5 := h1 x hx A hA
  have h6 := two_mul_chargeDensity_le F A x (c := 8 * (|D| + 1) * C) (by positivity)
  rw [(F.stretch (G l)).energyDensity_eq, F.chargeDensity_stretch (G l) hA] at h4
  set a := ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2
  set s := ∑ i, ‖(F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ^ 2
  set e := (F.stretch (G l₀)).energyDensity ((G l₀).components A) x
  have ha : 0 ≤ a := by positivity
  have he : 0 ≤ e := (F.stretch _).energyDensity_nonneg _ x
  have h7 : (8 * (|D| + 1) * C)⁻¹ * F.energyDensity A x ≤ (8 * (|D| + 1))⁻¹ * e := by
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    field_simp
  have h8 : 2 * (((G l).toFun x).det * F.chargeDensity A x) ≤
      8 * (|D| + 1) ^ 2 * C * a + e / 8 := by
    calc _ = ((G l).toFun x).det * (2 * F.chargeDensity A x) := by ring
      _ ≤ ((G l).toFun x).det * (8 * (|D| + 1) * C * a + (8 * (|D| + 1))⁻¹ * e) :=
          mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ ≤ (|D| + 1) * (8 * (|D| + 1) * C * a + (8 * (|D| + 1))⁻¹ * e) :=
          mul_le_mul_of_nonneg_right (h2 x hx).le (by positivity)
      _ = _ := by
          field_simp
  have h9 : 0 ≤ 64 * (|D| + 1) ^ 2 * C * s := by positivity
  linarith

end FurtherProofs.InstantonKnot
