/-
A map to the circle times a power of another has a given pairing.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Pairing

/-!
# Pairings of powers

The pairing of a power is the multiple of the pairing, and the conjugate map has the opposite one.
So a map with a whole pairing becomes dual to the second map when it is multiplied by a power of a
map that is dual to it.

## Main results

* `FurtherProofs.PropertyP.circlePairing_pow`, `FurtherProofs.PropertyP.circlePairing_conj`
* `FurtherProofs.PropertyP.exists_circlePairing_mul_eq_one`
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)
  {f c b : S → ℂ} (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ c) (hc1 : ∀ s, ‖c s‖ = 1)
  (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)

include hb hb1

/-- The pairing of a constant map. -/
theorem circlePairing_one : circlePairing o (fun _ => 1) b = 0 := by
  simpa using circlePairing_exp_left o (η := fun _ => 0) contMDiff_const hb hb1

include hc hc1

/-- The pairing of a power. -/
theorem circlePairing_pow (n : ℕ) :
    circlePairing o (fun s => c s ^ n) b = n * circlePairing o c b := by
  induction n with
  | zero => simpa using circlePairing_one o hb hb1
  | succ n ih =>
    have h : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => c s ^ n :=
      (contDiff_id.pow n : ContDiff ℝ ∞ fun z : ℂ => id z ^ n).comp_contMDiff hc
    have h2 := circlePairing_mul_left o h (fun s => by rw [norm_pow, hc1, one_pow]) hc hc1 hb hb1
    simp only [pow_succ]
    rw [h2, ih]
    push_cast
    ring

/-- The pairing of the conjugate map. -/
theorem circlePairing_conj :
    circlePairing o (fun s => conj (c s)) b = -circlePairing o c b := by
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => conj (c s) := conjCLE.contDiff.comp_contMDiff hc
  have h2 := circlePairing_mul_left o hc hc1 h1 (fun s => by rw [norm_conj, hc1]) hb hb1
  have h3 : (fun s => c s * conj (c s)) = fun _ => 1 := funext fun s => by
    rw [mul_conj, normSq_eq_norm_sq, hc1]
    simp
  rw [h3, circlePairing_one o hb hb1] at h2
  linarith

/-- A power with any whole exponent, as a smooth map of the plane. -/
theorem exists_circlePairing_comp_eq (n : ℤ) :
    ∃ q : ℂ → ℂ, ContDiff ℝ ∞ q ∧ (∀ z, ‖z‖ = 1 → ‖q z‖ = 1) ∧ q 1 = 1 ∧
      circlePairing o (fun s => q (c s)) b = n * circlePairing o c b := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact ⟨fun z => z ^ k, (contDiff_id.pow k : ContDiff ℝ ∞ fun z : ℂ => id z ^ k),
      fun z hz => by rw [norm_pow, hz, one_pow], one_pow k,
      by simpa using circlePairing_pow o hc hc1 hb hb1 k⟩
  · refine ⟨fun z => conj z ^ k, conjCLE.contDiff.pow k,
      fun z hz => by rw [norm_pow, norm_conj, hz, one_pow], by simp, ?_⟩
    have h : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => conj (c s) := conjCLE.contDiff.comp_contMDiff hc
    have h2 := circlePairing_pow o h (fun s => by rw [norm_conj, hc1]) hb hb1 k
    rw [circlePairing_conj o hc hc1 hb hb1] at h2
    rw [h2]
    push_cast
    ring

/-- **A power that makes a map dual.** -/
theorem exists_circlePairing_mul_eq_one (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    {m : ℤ} (hm : circlePairing o f b = m) (h1 : |circlePairing o c b| = 1) :
    ∃ q : ℂ → ℂ, ContDiff ℝ ∞ q ∧ (∀ z, ‖z‖ = 1 → ‖q z‖ = 1) ∧ q 1 = 1 ∧
      circlePairing o (fun s => f s * q (c s)) b = 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n * circlePairing o c b = 1 - m := by
    rcases (abs_eq zero_le_one).mp h1 with h | h
    · exact ⟨1 - m, by rw [h]; push_cast; ring⟩
    · exact ⟨m - 1, by rw [h]; push_cast; ring⟩
  obtain ⟨q, hq, hq1, hq0, h⟩ := exists_circlePairing_comp_eq o hc hc1 hb hb1 n
  refine ⟨q, hq, hq1, hq0, ?_⟩
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => q (c s) := hq.comp_contMDiff hc
  rw [circlePairing_mul_left o hf hf1 h2 (fun s => hq1 _ (hc1 s)) hb hb1, hm, h, hn]
  ring

end FurtherProofs.PropertyP

end
