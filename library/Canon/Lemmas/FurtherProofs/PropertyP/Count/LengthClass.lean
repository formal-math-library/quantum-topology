/-
The numbers of insertions at which a twisted space has solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Zeros
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TrivialIndex

/-!
# The numbers of insertions

The charge of a connection which is trivial far out is a multiple of four.  So the numbers of a
twisted space with different numbers of insertions are zero, unless these are congruent modulo four.

## Main results

* `FurtherProofs.PropertyP.IsTrivialFarOut.exists_charge_eq`: the charge.
* `FurtherProofs.PropertyP.length_modEq_of_number_ne_zero`: the numbers of insertions.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {A : Fin 4 → X → ℍ[ℝ]}

/-- **The charge of a connection which is trivial far out** is a multiple of four. -/
theorem IsTrivialFarOut.exists_charge_eq (hA : IsTrivialFarOut X A) :
    ∃ m : ℤ, charge X.isLocalFrameOn A = 4 * m := by
  obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
  have hτ := X.isEndSystem.contMDiff.continuous
  obtain ⟨v, hv, hvt, hvu⟩ := exists_isTwisted_eq_of_lt (R := R) (u := u) X.isTwist
    X.isEndSystem.contMDiff X.isEndSystem.smul fun x hx => ⟨(hu x hx).1, (hu x hx).2.2.1⟩
  have h1 : ∀ x, R + 2 < X.time x → v =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds hx] with y hy using hvu y hy
  have h2 : ∀ x ∉ {x | X.time x ≤ R + 2}, R + 2 < X.time x := fun x hx => lt_of_not_ge hx
  have h3 : ∀ x, R + 2 < X.time x → ‖v x‖ = 1 := fun x hx => by
    rw [(h1 x hx).eq_of_nhds, (hu x (by linarith)).2.1]
  have h4 : ∀ x ∈ {x | X.time x ≤ R + 2}ᶜ, ∀ i,
      gaugeTransform X.frame (fun y => ‖v y‖⁻¹ • v y) A i x - (0 : Fin 4 → X → ℍ[ℝ]) i x = 0 :=
    fun x hx i => by
      rw [gaugeTransform_congr (u := u) (by
        filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds (h2 x hx),
          (h1 x (h2 x hx)).eventuallyEq_nhds] with y hy hyu
        rw [h3 y hy, inv_one, one_smul, hyu.eq_of_nhds]) i,
        (hu x (by linarith [h2 x hx])).2.2.2 i]
      simp
  have h5 : MeasurableSet {x | X.time x ≤ R + 2}ᶜ :=
    (isClosed_le hτ continuous_const).measurableSet.compl
  have h6 : energyDensity X.isLocalFrameOn 0 = 0 := funext fun x => by
    simp [energyDensity, curvature_zero]
  have h7 : charge X.isLocalFrameOn 0 = 0 := by
    simp [charge, chargeDensity, curvature_zero]
  have h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ]) := isConnection_zero _
  obtain ⟨m, hm⟩ := exists_charge_sub_charge_eq_card_mul X.isLocalFrameOn X.isTwist
    (X.isEndSystem.isExhaustion X.isLocalFrameOn) (fun i => (hA.isConnection i).1)
    (fun i => (hA.isConnection i).2.1) (fun i => (h0 i).1) (fun i => (h0 i).2.1)
    hA.integrable_energyDensity (h6 ▸ integrable_zero _ _ _) hv hvt
    (X.isEndSystem.isCompact_le (R + 2)) (fun x hx => norm_ne_zero_iff.1 <| by
      rw [h3 x (h2 x hx)]
      exact one_ne_zero)
    (fun i => (memLp_congr_ae (ae_restrict_of_forall_mem h5 fun x hx => h4 x hx i)).2 MemLp.zero)
    fun i => (memLp_congr_ae (ae_restrict_of_forall_mem h5 fun x hx => h4 x hx i)).2 MemLp.zero
  refine ⟨-m, ?_⟩
  rw [h7, zero_sub, neg_eq_iff_eq_neg] at hm
  rw [hm]
  simp

/-- **The numbers of insertions** at which there are solutions are congruent modulo four. -/
theorem length_modEq_of_number_ne_zero (hX : X.IsConnected) {l l' : List (Place X.toPiece)}
    (h : number X l ≠ 0) (h' : number X l' ≠ 0) : (l.length : ℤ) ≡ l'.length [ZMOD 4] := by
  obtain ⟨c, hc⟩ := TwistedSpace.exists_index_trivial_eq hX.1
  have h1 : ∀ {l : List (Place X.toPiece)}, number X l ≠ 0 →
      ∃ m : ℤ, 2 * (l.length : ℝ) = c + 2 * (4 * m) := fun {l} hl => by
    obtain ⟨_, _, _, _, _, A, hA, -⟩ : ∃ N, IsCount X l N := by
      by_contra h1
      exact hl (dif_neg h1)
    obtain ⟨D, hD, hi⟩ := hA.exists_index_eq
    obtain ⟨m, hm⟩ := hA.isTrivialFarOut.exists_charge_eq
    refine ⟨m, ?_⟩
    rw [← hm, ← hc hA.isTrivialFarOut hD, hi]
    push_cast
    ring
  obtain ⟨m, hm⟩ := h1 h
  obtain ⟨m', hm'⟩ := h1 h'
  refine Int.modEq_iff_dvd.2 ⟨m' - m, ?_⟩
  have h2 : ((l'.length : ℤ) - l.length : ℝ) = 4 * ((m' - m : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

end FurtherProofs.PropertyP
