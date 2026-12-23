import Canon.Lemmas.Links2.Proofs.KZ.BanachAssociator
import Canon.Lemmas.Links2.Proofs.KZ.CrossingSeries

/-!
# Crossings with the associator in a Banach algebra

The proofs on the monodromy of the KZ equations use elements `T a b` of a complex Banach algebra,
one for each pair of strands, and an element `e` that exchanges two neighbours.  For a complex
number `z` they have the value `Canon.NilpotentODE.crossingAt T e i z` of the crossing of the
strands `i` and `i + 1`.  The official value `Published2.KZ.crossingSeries` is a series in a formal
parameter.  The two agree: for the chords `2πi T a b` the series has the sum `crossingAt T e i z`
for small `z`, and `crossingAt T e i z` is its analytic continuation.

## Main results

* `Published2.Links.KZ.hasSum_crossingAt`: the sum of the series.
* `Published2.Links.KZ.exists_forall_hasSum_crossingAt`: the series always converges near zero.
* `Published2.Links.KZ.eqOn_crossingAt_iff`: the analytic continuation.
-/

open Canon Canon.SimplePole Canon.NilpotentODE Metric Set Topology
open Complex (I)

namespace Published2.Links.KZ

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {n : ℕ}
  {T : Fin (n + 1) → Fin (n + 1) → 𝔸} {e : 𝔸} {i : Fin n}

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
private theorem leftBlock_eq (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (i : Fin n) :
    leftBlock T i = ∑ j ∈ Finset.Iio i.castSucc, T j i.castSucc := by
  rw [leftBlock, Finset.filter_gt_eq_Iio]

/-- The terms of the official series are the Taylor coefficients of the value of the crossing. -/
private theorem coeff_crossingSeries (he : Commute e (T i.castSucc i.succ)) (k : ℕ) :
    PowerSeries.coeff k
      (Published2.KZ.crossingSeries (fun a b => (2 * Real.pi * I : ℂ) • T a b) e i) =
        Jet.taylor (crossingAt T e i) k := by
  have h (x : 𝔸) : (2 * Real.pi * I : ℂ)⁻¹ • (2 * Real.pi * I : ℂ) • x = x :=
    inv_smul_smul₀ Complex.two_pi_I_ne_zero x
  rw [crossingSeries_eq (a := leftBlock T i) (b := T i.castSucc i.succ) _ i (he.smul_right _)
    (by rw [← Finset.smul_sum, h, leftBlock_eq]) (h _), PowerSeries.coeff_mk]
  congr 1
  funext z
  rw [crossingAt, smul_smul (2 : ℂ)⁻¹, show (2 : ℂ)⁻¹ * (2 * Real.pi * I) = Real.pi * I by ring]

private theorem differentiableOn_crossingAt {U : Set ℂ} (hU : IsOpen U)
    (h₁ : ∀ w ∈ U, IsNonResonant (w • leftBlock T i))
    (h₂ : ∀ w ∈ U, IsNonResonant (w • T i.castSucc i.succ)) :
    DifferentiableOn ℂ (crossingAt T e i) U :=
  ((differentiableOn_complexPhi hU (differentiableOn_id.smul_const _)
      (differentiableOn_id.smul_const _) h₂ h₁).mul
    ((differentiable_exp_smul _).differentiableOn.const_mul e)).mul
      (differentiableOn_complexPhi hU (differentiableOn_id.smul_const _)
        (differentiableOn_id.smul_const _) h₁ h₂)

/-- **Crossings in a Banach algebra agree.**  Let `e` commute with the chord of the strands `i` and
`i + 1`, and let the multiples of this chord, and of the sum of the chords from the strands before
`i` to `i`, by the complex numbers of absolute value less than `R` be non-resonant.  For these
numbers `z` the official series for the chords `2πi T a b` has the sum `crossingAt T e i z`. -/
theorem hasSum_crossingAt (he : Commute e (T i.castSucc i.succ)) {R : ℝ}
    (h₁ : ∀ w ∈ ball (0 : ℂ) R, IsNonResonant (w • leftBlock T i))
    (h₂ : ∀ w ∈ ball (0 : ℂ) R, IsNonResonant (w • T i.castSucc i.succ)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun k => z ^ k • PowerSeries.coeff k
      (Published2.KZ.crossingSeries (fun a b => (2 * Real.pi * I : ℂ) • T a b) e i))
        (crossingAt T e i z) := by
  refine (Complex.hasSum_taylorSeries_on_ball
    (differentiableOn_crossingAt isOpen_ball h₁ h₂) hz).congr_fun fun k => ?_
  rw [coeff_crossingSeries he, Jet.taylor, sub_zero, smul_comm]

/-- The series converges to the value of the crossing for all `z` near zero. -/
theorem exists_forall_hasSum_crossingAt (he : Commute e (T i.castSucc i.succ)) :
    ∃ R > 0, ∀ z ∈ ball (0 : ℂ) R, HasSum (fun k => z ^ k • PowerSeries.coeff k
      (Published2.KZ.crossingSeries (fun a b => (2 * Real.pi * I : ℂ) • T a b) e i))
        (crossingAt T e i z) := by
  obtain ⟨R, _, hR, -, hA⟩ := exists_ball_isNonResonant (leftBlock T i)
  obtain ⟨R', _, hR', -, hB⟩ := exists_ball_isNonResonant (T i.castSucc i.succ)
  exact ⟨min R R', lt_min hR hR', fun z => hasSum_crossingAt he
    (fun w hw => (hA w (ball_subset_ball (min_le_left _ _) hw)).1)
    fun w hw => (hB w (ball_subset_ball (min_le_right _ _) hw)).1⟩

/-- **The value of a crossing is the analytic continuation of the official series.**  Let `U` be a
connected open set of complex numbers that contains zero, for which the multiples of the two sums of
chords are non-resonant; if these are nilpotent, this may be the whole plane.  A function is equal
to `crossingAt T e i` on `U` exactly if it is holomorphic there and near zero the sum of the
official series for the chords `2πi T a b`. -/
theorem eqOn_crossingAt_iff (he : Commute e (T i.castSucc i.succ)) {U : Set ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U) (h0 : (0 : ℂ) ∈ U) (h₁ : ∀ w ∈ U, IsNonResonant (w • leftBlock T i))
    (h₂ : ∀ w ∈ U, IsNonResonant (w • T i.castSucc i.succ)) (F : ℂ → 𝔸) :
    EqOn F (crossingAt T e i) U ↔ DifferentiableOn ℂ F U ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => z ^ k • PowerSeries.coeff k
        (Published2.KZ.crossingSeries (fun a b => (2 * Real.pi * I : ℂ) • T a b) e i)) (F z) := by
  have hd : DifferentiableOn ℂ (crossingAt T e i) U := differentiableOn_crossingAt hU h₁ h₂
  obtain ⟨R, hR, hs⟩ := exists_forall_hasSum_crossingAt he
  constructor
  · intro h
    refine ⟨hd.congr h, ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) hR, hU.mem_nhds h0] with z hz hzU
    rw [h hzU]
    exact hs z hz
  · rintro ⟨hF, hF'⟩
    refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hU) hU' h0
      ?_
    filter_upwards [hF', ball_mem_nhds (0 : ℂ) hR] with z hz hzR
    exact hz.unique (hs z hzR)

end Published2.Links.KZ
