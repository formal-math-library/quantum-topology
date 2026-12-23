import Canon.Lemmas.Links2.Proofs.KZ.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Complex
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The associator of the KZ equation in a Banach algebra

`Canon.SimplePole.complexPhi A B` is the ratio of the normalised solutions of the KZ equation with
the coefficients `A` and `B` in a complex Banach algebra.  The official Drinfeld associator
`KZ.drinfeldAssociator` is a series in two noncommuting variables, and `complexPhi` is its value:
the parts of the series at `A` and `B` are the Taylor coefficients of `complexPhi (z A) (z B)` at
`z = 0`, and `complexPhi (z A) (z B)` is the analytic continuation of their sum.  They add up to
`complexPhi A B` when all multiples of `A` and of `B` by complex numbers in a disc of radius greater
than one are non-resonant, or when `A` and `B` lie in a nilpotent space.

## Main results

* `Published2.Links.BanachAssociator.hasSum_complexPhi`: the values along the multiples of `A`, `B`.
* `Published2.Links.BanachAssociator.exists_forall_hasSum_complexPhi`: they are always the sum of
  the series near zero.
* `Published2.Links.BanachAssociator.eqOn_complexPhi_iff`: the analytic continuation.
* `Published2.Links.BanachAssociator.complexPhi_eq_sum`: the value at nilpotent arguments.
-/

open Canon Canon.SimplePole Metric Finset Topology

namespace Published2.Links.BanachAssociator

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {A B : 𝔸}

/-- The part of degree `k` of the Drinfeld associator at `A` and `B` is the Taylor coefficient of
degree `k` at zero of `z ↦ complexPhi (z A) (z B)`, for all elements `A` and `B` of a Banach
algebra. -/
theorem taylor_complexPhi_eq (A B : 𝔸) (k : ℕ) :
    Jet.taylor (fun z : ℂ => complexPhi (z • A) (z • B)) k =
      PowerSeries.coeff k (Associator.eval _root_.KZ.drinfeldAssociator A B) :=
  (taylor_complexPhi A B k).trans (Bridge.KZ.coeff_eval_phi A B k).symm

/-- If the multiples of `A` and of `B` by the complex numbers of absolute value less than `R` are
non-resonant, then for these numbers `z` the series with the parts of the Drinfeld associator at `A`
and `B` as coefficients converges to `complexPhi (z A) (z B)`. -/
theorem hasSum_complexPhi {R : ℝ} (hA : ∀ w ∈ ball (0 : ℂ) R, IsNonResonant (w • A))
    (hB : ∀ w ∈ ball (0 : ℂ) R, IsNonResonant (w • B)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun k => z ^ k • PowerSeries.coeff k
      (Associator.eval _root_.KZ.drinfeldAssociator A B)) (complexPhi (z • A) (z • B)) := by
  have h := Complex.hasSum_taylorSeries_on_ball (f := fun z : ℂ => complexPhi (z • A) (z • B))
    (differentiableOn_complexPhi isOpen_ball (differentiableOn_id.smul_const A)
      (differentiableOn_id.smul_const B) hA hB) hz
  refine h.congr_fun fun k => ?_
  rw [← taylor_complexPhi_eq, Jet.taylor, sub_zero, smul_comm]

/-- For all elements `A` and `B` of a Banach algebra the series converges to
`complexPhi (z A) (z B)` for all `z` near zero. -/
theorem exists_forall_hasSum_complexPhi (A B : 𝔸) : ∃ R > 0, ∀ z ∈ ball (0 : ℂ) R,
    HasSum (fun k => z ^ k • PowerSeries.coeff k
      (Associator.eval _root_.KZ.drinfeldAssociator A B)) (complexPhi (z • A) (z • B)) := by
  obtain ⟨R, _, hR, -, hA⟩ := exists_ball_isNonResonant A
  obtain ⟨R', _, hR', -, hB⟩ := exists_ball_isNonResonant B
  exact ⟨min R R', lt_min hR hR', fun z => hasSum_complexPhi
    (fun w hw => (hA w (ball_subset_ball (min_le_left _ _) hw)).1)
    fun w hw => (hB w (ball_subset_ball (min_le_right _ _) hw)).1⟩

/-- **The values are the analytic continuation of the Drinfeld associator.**  Let `U` be a connected
open set of complex numbers that contains zero, for which the multiples of `A` and of `B` are
non-resonant.  A function is equal to `complexPhi (z A) (z B)` on `U` exactly if it is holomorphic
there and near zero the sum of the series with the parts of the Drinfeld associator at `A` and `B`
as coefficients. -/
theorem eqOn_complexPhi_iff {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hA : ∀ w ∈ U, IsNonResonant (w • A)) (hB : ∀ w ∈ U, IsNonResonant (w • B)) (F : ℂ → 𝔸) :
    Set.EqOn F (fun z => complexPhi (z • A) (z • B)) U ↔ DifferentiableOn ℂ F U ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k => z ^ k • PowerSeries.coeff k
        (Associator.eval _root_.KZ.drinfeldAssociator A B)) (F z) := by
  have hd : DifferentiableOn ℂ (fun z => complexPhi (z • A) (z • B)) U :=
    differentiableOn_complexPhi hU (differentiableOn_id.smul_const A)
      (differentiableOn_id.smul_const B) hA hB
  obtain ⟨R, hR, hs⟩ := exists_forall_hasSum_complexPhi A B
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

/-- If the multiples of `A` and of `B` by the complex numbers in a disc of radius greater than one
are non-resonant, then `complexPhi A B` is the value of the Drinfeld associator at `A` and `B`. -/
theorem hasSum_complexPhi_one {R : ℝ} (hR : 1 < R)
    (hA : ∀ w ∈ ball (0 : ℂ) R, IsNonResonant (w • A))
    (hB : ∀ w ∈ ball (0 : ℂ) R, IsNonResonant (w • B)) :
    HasSum (fun k => PowerSeries.coeff k (Associator.eval _root_.KZ.drinfeldAssociator A B))
      (complexPhi A B) := by
  simpa using hasSum_complexPhi hA hB (z := 1) (by simpa using hR)

/-- For two elements of a space whose `n`-fold products are zero `complexPhi A B` is the sum of the
parts of degree less than `n` of the Drinfeld associator at `A` and `B`. -/
theorem complexPhi_eq_sum {I : Submodule ℂ 𝔸} {n : ℕ} (h : NilpotentODE.IsNilpotentSpace I n)
    (hA : A ∈ I) (hB : B ∈ I) : complexPhi A B = ∑ d ∈ range n,
      PowerSeries.coeff d (Associator.eval _root_.KZ.drinfeldAssociator A B) :=
  (complexPhi_eq_phi h hA hB).trans (KZ.phi_eq_sum_coeff_eval h hA hB)

end Published2.Links.BanachAssociator
