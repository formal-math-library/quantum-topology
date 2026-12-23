/-
The signs of a critical point on the neck of genus two are determined by its class.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel

/-!
# The classes of the critical points

Gauge equivalent connections with parallel frames on the neck of genus two have the same signs: the
functions of the two families of loops see the first two signs, and the Chern-Simons function sees
the third one.

## Main results

* `FurtherProofs.PropertyP.IsNeckFrame.eq_of_isGaugeEquivalent`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame chernSimons chernSimons_gaugeTransform)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [CommGroup G] [Finite G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {q : G → ℍ[ℝ]} {A B : Fin 3 → N → ℍ[ℝ]}
  {s s' : Fin 3 → ℤˣ} {g g' k k' : ℝ × ℂ → ℍ[ℝ]}

/-- **The signs are determined by the class** of the connection. -/
theorem IsNeckFrame.eq_of_isGaugeEquivalent (hN : IsFramedNeck (𝓡 3) f.toFun q d d' up low)
    (hA : IsConnection (𝓡 3) q A) (h : IsNeckFrame f.isFrame q d d' up low A s g g')
    (hB : IsConnection (𝓡 3) q B) (h' : IsNeckFrame f.isFrame q d d' up low B s' k k')
    (hAB : IsGaugeEquivalent f.toFun q A B) : s = s' := by
  obtain ⟨u, hu, rfl⟩ := hAB
  obtain ⟨κ, hκ, hκ', hκ0⟩ := exists_isLoopProfile
  have h0 : ∀ k t r, 0 ≤ (-1 : Fin 2 → ℝ) k * κ k t r := fun k t r => by
    simpa using (hκ0 k t r).2
  have h1 : ∀ k, s (![1, 0] k) = s' (![1, 0] k) := fun k => by
    have h2 := SliceTerm.function_gaugeTransform hN.isTwist (fun A hA =>
      hN.abs_function_layer_le (he := f.isFrame) (hκ := hκ.const_mul (-1)) hA k) hA hu
    rw [hN.function_layer hA h, hN.function_layer hB h'] at h2
    have h3 := mul_right_cancel₀
      (hN.integral_weight_pos h0 (hκ'.const_mul fun k => by simp) k).ne' h2
    have h4 : ((s' (![1, 0] k) : ℤ) : ℝ) = (s (![1, 0] k) : ℤ) := sub_left_injective h3
    exact Units.ext (by exact_mod_cast h4.symm)
  have h2 : s 2 = s' 2 := by
    obtain ⟨m, hm, hm'⟩ := h.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist
      hN.toIsNeckTwist hA
    obtain ⟨l, hl, hl'⟩ := h'.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist
      hN.toIsNeckTwist hB
    obtain ⟨n, hn⟩ := exists_gaugeDegree_eq_card_mul hN.isTwist hu
    have h2 : chernSimons f (gaugeTransform f.toFun u A) = chernSimons f A + Nat.card G * n := by
      rw [← hn]
      exact chernSimons_gaugeTransform f hA.closed (mem_closed_gaugeGroup hu)
    have h3 : (Nat.card G : ℝ) * (m + 2 * n) = Nat.card G * l := by
      linear_combination hl - hm - 2 * h2
    have h3 : m + 2 * n = l := by
      exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') h3
    have h4 : s 2 = -1 ↔ s' 2 = -1 := by
      rw [← hm', ← hl', ← h3, Int.odd_add]
      simp
    rcases Int.units_eq_one_or (s 2) with h5 | h5 <;>
      rcases Int.units_eq_one_or (s' 2) with h6 | h6 <;> simp_all
  funext i
  fin_cases i
  exacts [h1 1, h1 0, h2]

end FurtherProofs.PropertyP
