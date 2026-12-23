/-
Classes of connections which are trivial far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ClassOfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number

/-!
# Connections which are trivial far out

On a twisted space, the connections which are transforms of the trivial connection far out have
finite energy, and those with the same charge are in one class.

## Main results

* `FurtherProofs.PropertyP.IsTrivialFarOut.exists_energyDensity_eq_zero`: they are flat far out.
* `FurtherProofs.PropertyP.IsTrivialFarOut.integrable_energyDensity`: the energy is finite.
* `FurtherProofs.PropertyP.IsTrivialFarOut.inClass`: the classes are given by the charge.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.IsTrivialFarOut

variable {X : TwistedSpace} {A B : Fin 4 → X → ℍ[ℝ]} (hA : IsTrivialFarOut X A)
include hA

/-- A connection which is trivial far out is flat there. -/
theorem exists_energyDensity_eq_zero :
    ∃ R, ∀ x, R < X.time x → energyDensity X.isLocalFrameOn A x = 0 := by
  obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
  refine ⟨R, fun x hx => ?_⟩
  have hO : IsOpen {x | R < X.time x} :=
    isOpen_lt continuous_const X.isEndSystem.contMDiff.continuous
  rw [← (density_gaugeTransform_of_contMDiffOn X.isLocalFrameOn hO
    (fun y hy => (hu y hy).1.contMDiffWithinAt) (fun y hy => (hu y hy).2.1) hx
      fun i => (hA.isConnection i).1).1, (density_congr X.isLocalFrameOn (B := 0) fun i => by
        filter_upwards [hO.mem_nhds hx] with y hy using (hu y hy).2.2.2 i).1]
  simp [energyDensity, curvature_zero]

/-- The energy of a connection which is trivial far out is finite. -/
theorem integrable_energyDensity :
    Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame) := by
  have := isLocallyFiniteMeasure_frameVolume X.isLocalFrameOn
  obtain ⟨R, hR⟩ := hA.exists_energyDensity_eq_zero
  exact hA.isConnection.continuous_energyDensity.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (X.isEndSystem.isCompact_le R) fun x hx => hR x (lt_of_not_ge hx))

/-- **Connections which are trivial far out and have the same charge are in one class.** -/
theorem inClass (hX : X.IsConnected) (hB : IsTrivialFarOut X B)
    (hc : charge X.isLocalFrameOn A = charge X.isLocalFrameOn B) :
    InClass X.frame pairTwist B A := by
  have := hX.preconnectedSpace_carrier
  obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
  obtain ⟨v, S, hv⟩ := hB.exists_gaugeTransform
  have key : ∀ {u : X → ℍ[ℝ]} {A : Fin 4 → X → ℍ[ℝ]} {i : Fin 4} {x : X}, u x ≠ 0 →
      gaugeTransform X.frame u A i x = 0 → A i x = -(frameDeriv X.frame i u x * (u x)⁻¹) :=
    fun {u A i x} h0 h => by
      have h1 : (u x)⁻¹ * (A i x * u x + frameDeriv X.frame i u x) = 0 := by
        rw [mul_add, ← mul_assoc]
        exact h
      rw [← neg_mul, ← eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h1).resolve_left
        (inv_ne_zero h0)), mul_inv_cancel_right₀ h0]
  set w : X → ℍ[ℝ] := fun y => u y * (v y)⁻¹
  have hw : ∀ x, max R S < X.time x → (ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
      ∀ g : Fin 2 → ℤˣ, w (g • x) * pairTwist g = pairTwist g * w x) ∧
        ∀ i, gaugeTransform X.frame w A i x = B i x := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hu x ((le_max_left R S).trans_lt hx)
    obtain ⟨h1', h2', h3', h4'⟩ := hv x ((le_max_right R S).trans_lt hx)
    have hu0 : u x ≠ 0 := norm_ne_zero_iff.1 (h2.symm ▸ one_ne_zero)
    have hv0 : v x ≠ 0 := norm_ne_zero_iff.1 (h2'.symm ▸ one_ne_zero)
    have hinv : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (v y)⁻¹) x := contMDiffAt_inv h1' hv0
    have hd : ∀ {f : X → ℍ[ℝ]}, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ f x →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) f x := fun h => h.mdifferentiableAt (by simp)
    refine ⟨⟨contDiff_mul.comp_contMDiffAt (h1.prodMk_space hinv), by simp [w, h2, h2'],
      fun g => ?_⟩, fun i => ?_⟩
    · have hg0 : v (g • x) ≠ 0 := fun h => by
        have h5 := h3' g
        rw [h, zero_mul, eq_comm, mul_eq_zero] at h5
        exact h5.elim (X.isTwist.ne_zero g) hv0
      rw [mul_assoc, show (v (g • x))⁻¹ * pairTwist g = pairTwist g * (v x)⁻¹ by
        rw [eq_mul_inv_iff_mul_eq₀ hv0, mul_assoc, ← h3', inv_mul_cancel_left₀ hg0], ← mul_assoc,
        h3, mul_assoc]
    · rw [gaugeTransform, key hu0 (h4 i), key hv0 (h4' i), frameDeriv_fun_mul _ i (hd h1) (hd hinv),
        frameDeriv_inv (hd h1') hv0]
      simp only [w, mul_inv_rev, inv_inv, mul_add, mul_neg, neg_mul, mul_assoc,
        inv_mul_cancel_left₀ hu0, mul_inv_cancel_left₀ hv0]
      abel
  have hO : MeasurableSet {x | max R S < X.time x} :=
    (isOpen_lt continuous_const X.isEndSystem.contMDiff.continuous).measurableSet
  have h0 : ∀ x ∈ {x | max R S < X.time x}, toForm (gaugeTransform X.frame w A - B) x = 0 :=
    fun x hx => by
      ext i : 1
      simp [(hw x hx).2 i]
  exact inClass_of_charge_eq X.isLocalFrameOn X.isTwist (X.isEndSystem.isExhaustion
    X.isLocalFrameOn) X.isEndSystem.smul hA.isConnection hB.isConnection hA.integrable_energyDensity
      hB.integrable_energyDensity (fun x hx => (hw x hx).1)
      ((memLp_congr_ae (ae_restrict_of_forall_mem hO h0)).2 MemLp.zero)
      ⟨0, fun x hx => by rw [h0 x hx, norm_zero]⟩ hc

end FurtherProofs.PropertyP.IsTrivialFarOut
