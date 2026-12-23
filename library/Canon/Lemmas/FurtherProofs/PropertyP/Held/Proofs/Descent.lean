/-
The descent of gradient lines whose perturbation is highest at their limit.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AbelianLyapunov
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Linearise
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.MovingTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.NearFlat

/-!
# Gradient lines which are held

A gradient line comes from the infinite past, where it is perturbed by a small multiple `k π` of a
perturbation `π`, and `k` falls.  If the values of `π` tend to its largest value in the infinite
past, then the line gains height: the sum of the Chern-Simons function and of `k` times the distance
from the largest value of `π` changes at least as fast as the energy.

## Main definitions

* `FurtherProofs.PropertyP.IsHighest π q m δ`: the largest value of a perturbation.
* `FurtherProofs.PropertyP.IsHeldLine π q N κ m k b C`: the gradient lines.
* `FurtherProofs.PropertyP.lineHeight π m k C`: the height.

## Main results

* `FurtherProofs.PropertyP.IsHeldLine.hasDerivAt_lineHeight`: its derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner vectorField starCurvature
  chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {P : PerturbationFamily e} (π : P.Element) (q : G → ℍ[ℝ])

/-- The values of the perturbation `π` at the twisted connections are at most `m`, and `δ` times the
distance from this value bounds the square mean of the gradient. -/
structure IsHighest (m δ : ℝ) : Prop where
  eval_le {A : Form M} : IsConnection (𝓡 3) q A → P.eval π A ≤ m
  l2Inner_le {A : Form M} : IsConnection (𝓡 3) q A →
    l2Inner e (P.gradient π A) (P.gradient π A) ≤ δ * (m - P.eval π A)

/-- Before the time `b` the path `C` is a gradient line of finite energy with the perturbation
`k π`, where `k` falls and is at most `κ`.  The values of `π` come near `m` in the infinite past. -/
structure IsHeldLine (N : ℕ → ℝ) (κ m : ℝ) (k : ℝ → ℝ) (b : ℝ) (C : ℝ → Form M) : Prop where
  isConnectionPath : IsConnectionPath (𝓡 3) q C
  contDiff : ContDiff ℝ ∞ k
  antitone : Antitone k
  mem_Icc (t : ℝ) : k t ∈ Icc 0 κ
  abs_iteratedDeriv_le (j : ℕ) (t : ℝ) : |iteratedDeriv j k t| ≤ N j
  formVelocity_eq (t : ℝ) : t < b → formVelocity C t = vectorField P (k t • π) (C t)
  exists_energy_le : ∃ E, ∀ a, ∫ s in Icc a b, l2Inner e (formVelocity C s) (formVelocity C s) ≤ E
  exists_sub_le (η : ℝ) : 0 < η → ∀ a, ∃ t ≤ a, m - P.eval π (C t) ≤ η

/-- The height of a path. -/
def lineHeight (m : ℝ) (k : ℝ → ℝ) (C : ℝ → Form M) (t : ℝ) : ℝ :=
  -(2 * Real.pi ^ 2 * chernSimons e (C t)) - k t * (m - P.eval π (C t))

variable {π q} {N : ℕ → ℝ} {κ m δ : ℝ} {k : ℝ → ℝ} {b : ℝ} {C : ℝ → Form M}

namespace IsHeldLine

variable [CompactSpace M] [T2Space M] (h : IsHeldLine π q N κ m k b C)
include h

/-- **The derivative of the height.** -/
theorem hasDerivAt_lineHeight {t : ℝ} (ht : t < b) : HasDerivAt (lineHeight π m k C)
    (l2Inner e (formVelocity C t) (formVelocity C t) - deriv k t * (m - P.eval π (C t))) t := by
  have hC := h.isConnectionPath.contMDiff
  have hC' := fun t => (h.isConnectionPath.isConnection t).closed
  have h1 := ((hasDerivAt_chernSimons e hC hC' t).const_mul (2 * Real.pi ^ 2)).neg.sub
    ((h.contDiff.differentiable (by simp) t).hasDerivAt.mul
      ((hasDerivAt_eval P π hC hC' t).const_sub m))
  refine h1.congr_deriv ?_
  have h2 : formVelocity C t = (1 : ℝ) • starCurvature e (C t) + k t • P.gradient π (C t) := by
    rw [h.formVelocity_eq t ht, vectorField, gradient_smul_element P _ _ (hC' t), one_smul]
  have h3 := l2Inner_add_smul_left e (InstantonFloer.Closed.continuous_starCurvature e (hC' t))
    (fun i => (P.isConnection_gradient π (hC' t) i).1.continuous)
    (fun i => (isConnection_formVelocity hC hC' t i).1.continuous) 1 (k t)
  rw [← h2] at h3
  rw [h3]
  field_simp
  ring

/-- The velocity is a continuous path. -/
theorem continuous_energy : Continuous fun t => l2Inner e (formVelocity C t) (formVelocity C t) :=
  FarTopology.InstantonClosed.continuous_energy e h.isConnectionPath.contMDiff

/-- The derivative of the height is integrable. -/
private theorem lineHeight_sub_eq {s t : ℝ} (hst : s ≤ t) (ht : t < b) :
    lineHeight π m k C t - lineHeight π m k C s =
      (∫ r in Icc s t, l2Inner e (formVelocity C r) (formVelocity C r)) -
        ∫ r in s..t, deriv k r * (m - P.eval π (C r)) := by
  have hk : Continuous (deriv k) := h.contDiff.continuous_deriv (by simp)
  have he : Continuous fun r => P.eval π (C r) := continuous_iff_continuousAt.2 fun r =>
    (hasDerivAt_eval P π h.isConnectionPath.contMDiff
      (fun t => (h.isConnectionPath.isConnection t).closed) r).continuousAt
  have h1 : IntervalIntegrable (fun r => deriv k r * (m - P.eval π (C r))) volume s t :=
    (hk.mul (continuous_const.sub he)).intervalIntegrable s t
  have h2 := h.continuous_energy.intervalIntegrable (μ := volume) s t
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_sub h2 h1]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) (h2.sub h1)).symm
  rw [uIcc_of_le hst] at hr
  exact h.hasDerivAt_lineHeight (hr.2.trans_lt ht)

/-- **The energy is at most the change of the height.** -/
theorem integral_le_sub (hπ : IsHighest π q m δ) {s t : ℝ} (hst : s ≤ t) (ht : t < b) :
    ∫ r in Icc s t, l2Inner e (formVelocity C r) (formVelocity C r) ≤
      lineHeight π m k C t - lineHeight π m k C s := by
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hst
    (f := fun r => -(deriv k r * (m - P.eval π (C r)))) fun r _ => neg_nonneg.2
      (mul_nonpos_of_nonpos_of_nonneg h.antitone.deriv_nonpos
        (sub_nonneg.2 (hπ.eval_le (h.isConnectionPath.isConnection r))))
  rw [intervalIntegral.integral_neg] at h1
  linarith [h.lineHeight_sub_eq hst ht]

/-- The change of the height is at most the energy and a multiple of `κ`. -/
theorem sub_le_integral {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ A, IsConnection (𝓡 3) q A → m - P.eval π A ≤ W) {s t : ℝ} (hst : s ≤ t) (ht : t < b) :
    lineHeight π m k C t - lineHeight π m k C s ≤
      (∫ r in Icc s t, l2Inner e (formVelocity C r) (formVelocity C r)) + κ * W := by
  rw [h.lineHeight_sub_eq hst ht, sub_eq_add_neg]
  refine add_le_add_right ?_ _
  have hk : Continuous (deriv k) := h.contDiff.continuous_deriv (by simp)
  have he : Continuous fun r => P.eval π (C r) := continuous_iff_continuousAt.2 fun r =>
    (hasDerivAt_eval P π h.isConnectionPath.contMDiff
      (fun t => (h.isConnectionPath.isConnection t).closed) r).continuousAt
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (f := fun r => deriv k r * W)
    (g := fun r => deriv k r * (m - P.eval π (C r))) hst
    ((hk.mul continuous_const).intervalIntegrable s t)
    ((hk.mul (continuous_const.sub he)).intervalIntegrable s t) fun r _ =>
      mul_le_mul_of_nonpos_left (hW _ (h.isConnectionPath.isConnection r)) h.antitone.deriv_nonpos
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub
    (fun r _ => h.contDiff.differentiable (by simp) r) (hk.intervalIntegrable s t)] at h1
  nlinarith [(h.mem_Icc s).2, (h.mem_Icc t).1]

end IsHeldLine

end FurtherProofs.PropertyP
