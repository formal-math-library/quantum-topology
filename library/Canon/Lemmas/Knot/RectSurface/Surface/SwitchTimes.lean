/-
Lemmas only: the zeros of a periodic function with simple zeros, in order.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# The zeros of a periodic function in order

If a differentiable `2π`-periodic function has simple zeros only and has one where it increases,
its zeros are the terms of a strictly increasing sequence advancing by `2π` every `2 p` terms; the
function increases at the even ones and decreases at the odd ones, and has these signs between.

* `Knot.SpineModel.exists_switch_times`: the sequence.
-/

open Set Filter
open scoped Real Topology

namespace Knot.SpineModel

/-- A strictly increasing periodic sequence through the points of a periodic set. -/
theorem exists_periodic_sequence {Z : Set ℝ}
    (hZ : ∀ θ, ∀ n : ℤ, θ + n * (2 * π) ∈ Z ↔ θ ∈ Z) {t₀ : ℝ} (ht₀ : t₀ ∈ Z)
    (hfin : (Z ∩ Ico t₀ (t₀ + 2 * π)).Finite) :
    ∃ (N : ℕ) (τ : ℤ → ℝ), 0 < N ∧ StrictMono τ ∧ (∀ k, τ (k + N) = τ k + 2 * π) ∧
      τ 0 = t₀ ∧ range τ = Z := by
  classical
  have hpi := Real.two_pi_pos
  set S := hfin.toFinset with hS
  have hmem : ∀ {x}, x ∈ S ↔ x ∈ Z ∧ t₀ ≤ x ∧ x < t₀ + 2 * π := fun {x} => by
    simp [hS]
  have hne : 0 < S.card :=
    Finset.card_pos.2 ⟨t₀, hmem.2 ⟨ht₀, le_rfl, by linarith⟩⟩
  set N := S.card with hN
  let e := S.orderEmbOfFin hN.symm
  have he : ∀ i, e i ∈ Z ∧ t₀ ≤ e i ∧ e i < t₀ + 2 * π := fun i =>
    hmem.1 (Finset.orderEmbOfFin_mem _ _ i)
  have hNz : (0 : ℤ) < N := by exact_mod_cast hne
  let idx : ℤ → Fin N := fun k => ⟨(k % N).toNat, by
    have := Int.emod_lt_of_pos k hNz
    have := Int.emod_nonneg k hNz.ne'
    omega⟩
  let τ : ℤ → ℝ := fun k => e (idx k) + (k / N : ℤ) * (2 * π)
  have e0 : e ⟨0, hne⟩ = t₀ := by
    obtain ⟨i, hi⟩ : ∃ i, e i = t₀ := by
      have : t₀ ∈ range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem.2 ⟨ht₀, le_rfl, by linarith⟩
      exact this
    have h1 : e ⟨0, hne⟩ ≤ e i := e.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
    exact le_antisymm (h1.trans hi.le) (he _).2.1
  refine ⟨N, τ, hne, ?_, fun k => ?_, ?_, ?_⟩
  · refine strictMono_int_of_lt_succ fun k => ?_
    have h1 := Int.emod_lt_of_pos k hNz
    have h2 := Int.emod_nonneg k hNz.ne'
    have h3 := Int.emod_add_ediv_mul k N
    rcases lt_or_ge (k % N + 1) N with hlt | hge
    · have hd : (k + 1) / (N : ℤ) = k / N := by
        rw [show k + 1 = k % N + 1 + k / N * N by omega,
          Int.add_mul_ediv_right _ _ hNz.ne', Int.ediv_eq_zero_of_lt (by omega) hlt, zero_add]
      have hm : (k + 1) % (N : ℤ) = k % N + 1 := by
        rw [show k + 1 = k % N + 1 + k / N * N by omega, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) hlt]
      show e (idx k) + _ < e (idx (k + 1)) + _
      rw [hd]
      have hlt' : idx k < idx (k + 1) := by
        show (k % N).toNat < ((k + 1) % N).toNat
        omega
      linarith [e.strictMono hlt']
    · have hd : (k + 1) / (N : ℤ) = k / N + 1 := by
        rw [show k + 1 = 0 + (k / N + 1) * N by rw [add_mul]; omega,
          Int.add_mul_ediv_right _ _ hNz.ne', Int.zero_ediv, zero_add]
      show e (idx k) + _ < e (idx (k + 1)) + _
      rw [hd]
      push_cast
      linarith [(he (idx k)).2.2, (he (idx (k + 1))).2.1]
  · have hd : (k + N) / (N : ℤ) = k / N + 1 := by
      rw [show k + (N : ℤ) = k + 1 * N by ring, Int.add_mul_ediv_right _ _ hNz.ne']
    have hm : idx (k + N) = idx k := by
      simp only [idx, Int.add_emod_right]
    show e (idx (k + N)) + _ = e (idx k) + _ + _
    rw [hd, hm]
    push_cast
    ring
  · show e (idx 0) + _ = t₀
    simp only [idx, Int.zero_emod, Int.toNat_zero, Int.zero_ediv, Int.cast_zero, zero_mul,
      add_zero]
    exact e0
  · ext θ
    constructor
    · rintro ⟨k, rfl⟩
      exact (hZ _ _).2 (he _).1
    · intro hθ
      set n := ⌊(θ - t₀) / (2 * π)⌋
      have h1 := Int.floor_le ((θ - t₀) / (2 * π))
      have h2 := Int.lt_floor_add_one ((θ - t₀) / (2 * π))
      rw [le_div_iff₀ hpi] at h1
      rw [div_lt_iff₀ hpi] at h2
      have hx : θ + (-n : ℤ) * (2 * π) ∈ range e := by
        rw [Finset.range_orderEmbOfFin]
        refine hmem.2 ⟨(hZ _ _).2 hθ, ?_, ?_⟩ <;> push_cast <;> linarith
      obtain ⟨i, hi⟩ := hx
      refine ⟨(i : ℕ) + n * N, ?_⟩
      have hi' : ((i : ℕ) : ℤ) < N := by exact_mod_cast i.isLt
      have hd : (((i : ℕ) : ℤ) + n * N) / N = n := by
        rw [Int.add_mul_ediv_right _ _ hNz.ne', Int.ediv_eq_zero_of_lt (by omega) hi', zero_add]
      have hm : idx (((i : ℕ) : ℤ) + n * N) = i := by
        apply Fin.ext
        show ((((i : ℕ) : ℤ) + n * N) % N).toNat = i
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hi', Int.toNat_natCast]
      show e (idx _) + _ = θ
      rw [hd, hm, hi]
      push_cast
      ring

/-- Between neighbouring simple zeros the function has the sign of its slope at the first, and
its slope at the second is opposite. -/
theorem sign_between_zeros {z : ℝ → ℝ} (hz : Differentiable ℝ z) {u v : ℝ} (huv : u < v)
    (hu : z u = 0) (hv : z v = 0) (hne : ∀ s ∈ Ioo u v, z s ≠ 0) (hd : 0 < deriv z u)
    (hd' : deriv z v ≠ 0) : (∀ s ∈ Ioo u v, 0 < z s) ∧ deriv z v < 0 := by
  have h1 : ∀ᶠ s in 𝓝[>] u, 0 < z s := by
    filter_upwards [((hz u).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono u fun s hs => ne_of_gt hs)).eventually (eventually_gt_nhds hd),
      self_mem_nhdsWithin] with s hs hlt
    rw [slope_def_field, hu, sub_zero] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.2 (show u < s from hlt))).1 hs
  obtain ⟨s₀, hs₀, hs₀'⟩ := (h1.and (Ioo_mem_nhdsGT huv)).exists
  have hpos : ∀ s ∈ Ioo u v, 0 < z s := fun s hs => by
    by_contra hle
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hz.continuous.continuousOn
      (show (0 : ℝ) ∈ uIcc (z s) (z s₀) from mem_uIcc_of_le (not_lt.1 hle) hs₀.le)
    exact hne t ((ordConnected_Ioo.uIcc_subset hs hs₀') ht) ht0
  refine ⟨hpos, lt_of_le_of_ne ?_ hd'⟩
  refine le_of_tendsto ((hz v).hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono v fun s hs => ne_of_lt hs) : Tendsto (slope z v) (𝓝[<] v) _) ?_
  filter_upwards [Ioo_mem_nhdsLT huv] with s hs
  rw [slope_def_field, hv, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos s hs).le (sub_nonpos.2 hs.2.le)

/-- **The zeros of a periodic function with simple zeros in order.** -/
theorem exists_switch_times {z : ℝ → ℝ} (hz : Differentiable ℝ z)
    (hper : Function.Periodic z (2 * π)) (hne : ∀ θ, z θ = 0 → deriv z θ ≠ 0)
    (hex : ∃ θ, z θ = 0 ∧ 0 < deriv z θ) :
    ∃ (p : ℕ) (τ : ℤ → ℝ), 0 < p ∧ StrictMono τ ∧ (∀ k, τ (k + 2 * p) = τ k + 2 * π) ∧
      range τ = {θ | z θ = 0} ∧
      (∀ q, 0 < deriv z (τ (2 * q)) ∧ deriv z (τ (2 * q + 1)) < 0) ∧
      (∀ q, ∀ s ∈ Ioo (τ (2 * q)) (τ (2 * q + 1)), 0 < z s) ∧
      ∀ q, ∀ s ∈ Ioo (τ (2 * q + 1)) (τ (2 * q + 2)), z s < 0 := by
  obtain ⟨t₀, ht₀, hd₀⟩ := hex
  have hfin : ({θ | z θ = 0} ∩ Ico t₀ (t₀ + 2 * π)).Finite := by
    have hK : IsCompact ({θ | z θ = 0} ∩ Icc t₀ (t₀ + 2 * π)) :=
      isCompact_Icc.inter_left (isClosed_eq hz.continuous continuous_const)
    obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun x => {y | y = x ∨ z y ≠ 0}) fun x hx => by
      filter_upwards [eventually_nhdsWithin_iff.1
        ((hz x).hasDerivAt.eventually_ne (c := (0 : ℝ)) (hne x hx.1))] with y hy
      exact or_iff_not_imp_left.2 fun hxy => hy hxy
    refine T.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxT, hx⟩ := mem_iUnion₂.1 (hT ⟨hy.1, hy.2.1, hy.2.2.le⟩)
    rcases hx with rfl | hx
    exacts [hxT, absurd hy.1 hx]
  obtain ⟨N, τ, hN, hmono, hτN, hτ0, hrange⟩ := exists_periodic_sequence
    (Z := {θ | z θ = 0}) (fun θ n => by
      show z (θ + n * (2 * π)) = 0 ↔ z θ = 0
      rw [show z (θ + n * (2 * π)) = z θ from hper.int_mul n θ]) ht₀ hfin
  have hzero : ∀ k, z (τ k) = 0 := fun k => hrange.subset (mem_range_self k)
  have hgap : ∀ k, ∀ s ∈ Ioo (τ k) (τ (k + 1)), z s ≠ 0 := fun k s hs h0 => by
    obtain ⟨j, rfl⟩ := hrange.superset h0
    have := hmono.lt_iff_lt.1 hs.1
    have := hmono.lt_iff_lt.1 hs.2
    omega
  have hstep : ∀ k, (0 < deriv z (τ k) ↔ ¬ 0 < deriv z (τ (k + 1))) := fun k => by
    rcases (hne _ (hzero k)).lt_or_gt with hd | hd
    · obtain ⟨-, h1⟩ := sign_between_zeros (z := fun s => -z s) hz.neg
        (hmono (lt_add_one k)) (by simp [hzero]) (by simp [hzero])
        (fun s hs => neg_ne_zero.2 (hgap k s hs))
        (by rw [deriv.fun_neg]; linarith) (by rw [deriv.fun_neg]; simpa using hne _ (hzero _))
      rw [deriv.fun_neg] at h1
      exact iff_of_false hd.not_gt (not_not.2 (by linarith))
    · obtain ⟨-, h1⟩ := sign_between_zeros hz (hmono (lt_add_one k)) (hzero k) (hzero _)
        (hgap k) hd (hne _ (hzero _))
      exact iff_of_true hd h1.not_gt
  have hpar : ∀ k : ℤ, (0 < deriv z (τ k) ↔ Even k) := fun k => by
    induction k using Int.induction_on with
    | zero => simp [hτ0, hd₀]
    | succ k ih =>
      have := hstep k
      rw [ih] at this
      rw [Int.even_add_one]
      tauto
    | pred k ih =>
      have := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      rw [this]
      simp [parity_simps]
  have hdper : deriv z (τ N) = deriv z (τ 0) := by
    have h := hτN 0
    rw [zero_add] at h
    rw [h, ← deriv_comp_add_const, show (fun x => z (x + 2 * π)) = z from funext hper]
  obtain ⟨p, hp⟩ := (Int.even_coe_nat N).1 ((hpar N).1 (by rw [hdper, hτ0]; exact hd₀))
  refine ⟨p, τ, by omega, hmono, fun k => ?_, hrange, fun q => ?_, fun q s hs => ?_,
    fun q s hs => ?_⟩
  · rw [← hτN, hp]
    push_cast
    ring_nf
  · refine ⟨(hpar _).2 (even_two_mul q), lt_of_le_of_ne (not_lt.1 fun h => ?_)
      (hne _ (hzero _))⟩
    exact Int.not_even_two_mul_add_one q ((hpar _).1 h)
  · exact (sign_between_zeros hz (hmono (lt_add_one _)) (hzero _) (hzero _) (hgap _)
      ((hpar _).2 (even_two_mul q)) (hne _ (hzero _))).1 s hs
  · have hd : deriv z (τ (2 * q + 1)) < 0 := lt_of_le_of_ne
      (not_lt.1 fun h => Int.not_even_two_mul_add_one q ((hpar _).1 h)) (hne _ (hzero _))
    rw [show 2 * q + 2 = 2 * q + 1 + 1 by ring] at hs
    have := (sign_between_zeros (z := fun s => -z s) hz.neg (hmono (lt_add_one _))
      (by simp [hzero]) (by simp [hzero]) (fun s hs => neg_ne_zero.2 (hgap _ s hs))
      (by rw [deriv.fun_neg]; linarith) (by rw [deriv.fun_neg]; simpa using hne _ (hzero _))).1 s hs
    linarith

end Knot.SpineModel
