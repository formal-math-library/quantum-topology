/-
Twisted gradient lines of the perturbed Chern-Simons function at times of little energy.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityMeanValue
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedNear

/-!
# Twisted gradient lines at times of little energy

Where a gradient line of the perturbed Chern-Simons function has little energy, it is slow, in some
gauge all its derivatives are bounded, and in a twisted gauge it is near a critical point.

## Main definitions

* `FurtherProofs.PropertyP.IsRegularSystem P π q x`: the connections `x` represent the twisted
  critical points, and none of them has a twisted kernel.

## Main results

* `FurtherProofs.PropertyP.exists_slow_of_energy`: little energy makes a gradient line slow.
* `FurtherProofs.PropertyP.IsRegularSystem.exists_near_of_energy`: it is near a critical point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField hessian l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M]

/-- The connections `x` represent all critical points among the connections of the twisted bundle,
and the kernels of the Hessians at them contain no twisted form. -/
structure IsRegularSystem {G κ : Type*} [Group G] [MulAction G M] (P : PerturbationFamily e)
    (π : P.Element) (q : G → ℍ[ℝ]) (x : κ → Form M) : Prop where
  isConnection (j : κ) : IsConnection (𝓡 3) q (x j)
  vectorField_eq (j : κ) : vectorField P π (x j) = 0
  eq_zero (j : κ) (b : Form M) : IsConnection (𝓡 3) q b → hessian P π (x j) (0, b) = 0 → b = 0
  exists_gaugeTransform_eq (A : Form M) : IsConnection (𝓡 3) q A → vectorField P π A = 0 →
    ∃ j, ∃ u ∈ gaugeGroup (𝓡 3) q, gaugeTransform e.toFun u A = x j

variable [T2Space M] [CompactSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- **Little energy makes a gradient line slow.** -/
theorem exists_slow_of_energy : ∃ ε > 0, ∃ C > 0, ∀ A : ℝ → Form M, IsSmoothPath A →
    (∀ t, InstantonFloer.Closed.IsConnection (A t)) → ∀ t E,
      (∀ s ∈ Ioo (t - 1) (t + 1), formVelocity A s = vectorField P π (A s)) → E ≤ ε →
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E →
          ∀ s, |s - t| ≤ 1 / 4 → ∀ i y, ‖formVelocity A s i y‖ ^ 2 ≤ C * E := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_velocityDensity_le_of_integral_le P π
  refine ⟨ε, hε, C * 17, by positivity, fun A hA hA' t E hflow hEε hE s hs i y => ?_⟩
  have hl2 : ∀ s, ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun =
      l2Inner e (formVelocity A s) (formVelocity A s) := fun s => by
    simp only [l2Inner, velocityDensity, real_inner_self_eq_norm_sq]
  have h1 : ∫ s in (t - 1 / 2)..(t + 1 / 2),
      ∫ y, velocityDensity (formVelocity A s) y ∂frameVolume e.toFun ≤ E := by
    simp only [hl2]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_mono_set (continuous_energy e hA).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _)
        (Icc_subset_Icc (by linarith) (by linarith)).eventuallyLE).trans hE
  have h2 := h hA hA' t (1 / 2) (by norm_num) (fun s hs => by
    have h3 := abs_le.1 hs
    filter_upwards [Ioo_mem_nhds (show t - 1 < s by linarith [h3.1])
      (show s < t + 1 by linarith [h3.2])] with r hr using hflow r hr) (h1.trans hEε) s y
      (hs.trans_eq (by norm_num))
  have h3 : ‖formVelocity A s i y‖ ^ 2 ≤ velocityDensity (formVelocity A s) y :=
    Finset.single_le_sum (f := fun a => ‖formVelocity A s a y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  refine h3.trans (h2.trans ?_)
  rw [mul_assoc, mul_assoc, show ((1 / 2 : ℝ) ^ 4)⁻¹ + 1 = 17 by norm_num, mul_comm (17 : ℝ) E]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by norm_num)) hC.le

/-- **Where a gradient line has little energy, its derivatives are bounded** in some gauge. -/
theorem exists_jets_of_energy [ConnectedSpace M] : ∃ ε > 0, ∃ B : ℕ → List (Fin 3) → ℝ,
    ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, InstantonFloer.Closed.IsConnection (A t)) → ∀ t,
      (∀ s ∈ Ioo (t - 1) (t + 1), formVelocity A s = vectorField P π (A s)) →
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε →
          ∃ h ∈ InstantonFloer.Closed.gaugeGroup M, ∀ s ∈ Icc (t - 1 / 8) (t + 1 / 8), ∀ k w i y,
            ‖e.iteratedDeriv w (formVelocity^[k]
              (fun r => gaugeTransform e.toFun h (A r)) s i) y‖ ≤ B k w := by
  obtain ⟨ε, hε, C, hC, h⟩ := exists_slow_of_energy P π
  obtain ⟨B, hB⟩ := exists_jet_bound P (P.norm π) 1 (1 / 2) (δ := 1 / 8) (by norm_num)
  refine ⟨min ε (1 / C), by positivity, B, fun A hA hA' t hflow hE => ?_⟩
  have h1 := h A hA hA' t _ hflow (min_le_left ε (1 / C)) hE
  obtain ⟨g, hg, hg'⟩ := hB π le_rfl A hA hA' (t - 1 / 4) (t + 1 / 4) (by linarith) fun s hs =>
    ⟨hflow s ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun i y => by
      have h2 := h1 s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) i y
      have h3 : C * min ε (1 / C) ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans
        (mul_one_div_cancel hC.ne').le
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h2.trans h3)⟩
  exact ⟨g, hg, fun s hs => hg' s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

namespace IsRegularSystem

variable {P π} {G κ : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x : κ → Form M}

/-- **Where a gradient line has little energy, it is near a critical point** in a twisted gauge. -/
theorem exists_near_of_energy [Finite G] [ConnectedSpace M] (h : IsRegularSystem P π q x)
    (ht : IsTwist e.toFun q) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ A, IsConnectionPath (𝓡 3) q A → ∀ t,
      (∀ s ∈ Ioo (t - 1) (t + 1), formVelocity A s = vectorField P π (A s)) →
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε →
          ∃ j, ∃ u ∈ gaugeGroup (𝓡 3) q,
            ∀ i, jetNorm e.toFun k (gaugeTransform e.toFun u (A t) i - x j i) ≤ ρ := by
  obtain ⟨ε₁, hε₁, C, hC, h₁⟩ := exists_slow_of_energy P π
  obtain ⟨ε₂, hε₂, B, h₂⟩ := exists_jets_of_energy P π
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_near_critical ht h.exists_gaugeTransform_eq (B 0) k hρ
  refine ⟨min ε₁ (min ε₂ (ε₃ ^ 2 / C)), by positivity, fun A hA t hflow hE => ?_⟩
  have hA' := fun t => (hA.isConnection t).closed
  obtain ⟨g, hg, hg'⟩ := h₂ A hA.contMDiff hA' t hflow
    (hE.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine h₃ (A t) (hA.isConnection t) ⟨g, hg, fun w i y => hg' t ⟨by linarith, by linarith⟩ 0 w i y⟩
    fun i y => ?_
  have h4 := h₁ A hA.contMDiff hA' t _ hflow (min_le_left _ _) hE t (by norm_num) i y
  rw [← hflow t ⟨by linarith, by linarith⟩]
  refine le_of_sq_le_sq (h4.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    (min_le_right _ _)) hC.le).trans_eq ?_)) hε₃.le
  field_simp

end IsRegularSystem

end FurtherProofs.PropertyP
