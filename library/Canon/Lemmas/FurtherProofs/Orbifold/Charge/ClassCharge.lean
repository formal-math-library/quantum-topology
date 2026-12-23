/-
The charges of connections over orbifolds with the same limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.NearlyDoubleFlow

/-!
# The charges of connections with the same limits

Over a four-orbifold with cylindrical ends the charges of two connections whose limits at the ends
are in the same classes differ by an integer, or by half an integer if the slices have vertices.
For both of them may be replaced by connections which are constant far out, and there the slices are
gauge equivalent.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.hasBoundedEnergy`: connections which are constant far out
  have bounded energy.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_int_charge_eq_of_mem_withLimits`: the
  charges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (pathForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]

/-- Connections which are constant far out have bounded energy. -/
theorem IsEndSystem.hasBoundedEnergy {τ : M → ℝ} {Φ : κ → F.End J}
    (h : IsEndSystem τ fun k => (Φ k).toEnd) (hA : F.IsConnection A)
    {a : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : ∀ k, (Φ k).bundle.IsConnection (a k)) {R : ℝ}
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y)) :
    F.HasBoundedEnergy τ A := by
  obtain ⟨C, hC⟩ := h.exists_volume_Icc_le
  choose K hK0 hK using fun k => (ha k).exists_energyDensity_pathForm_le
  obtain ⟨K', hK'⟩ := (finite_range K).bddAbove
  refine ⟨K' ^ 2 * C, (eventually_gt_atTop ⌈max R 0⌉₊).mono fun n hn => ?_⟩
  have hn' : max R 0 < n := (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hn)
  have h2 : T.volume {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ C := by
    refine (measure_mono fun x hx => ?_).trans ((hC n (n + 1)).trans_eq (by simp))
    exact ⟨((le_max_right _ _).trans_lt hn').trans_le hx.1, hx⟩
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := K' ^ 2)
    (h2.trans_lt ENNReal.coe_lt_top) fun x hx => ?_).trans ?_)
  · have hx' := max_lt_iff.1 (hn'.trans_le hx.1)
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx'.2
    rw [h.apply_map k p hp] at hx'
    rw [Real.norm_of_nonneg (F.energyDensity_nonneg A _),
      ← QuaternionBundle.energyDensity_comp (F' := (Φ k).bundle.cylinder) (Φ k).isIdentification hp
      (hA.1.isDiffAt _)]
    have h3 : (Φ k).bundle.cylinder.energyDensity (A ∘ (Φ k).toEnd.map) p =
        (Φ k).bundle.cylinder.energyDensity (pathForm fun _ => a k) p := by
      simp only [QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr
        ((Φ k).comp_map_eventuallyEq (hAa k) hx'.1)]
    rw [h3]
    exact (Real.sqrt_le_left ((hK0 k).trans (hK' ⟨k, rfl⟩))).1
      ((hK k p).2.trans (hK' ⟨k, rfl⟩))
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.coe_ne_top h2) (sq_nonneg _)

variable [T2Space M] {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {x : ∀ k, (N k).CriticalClass} {ν : ℕ}

/-- A connection with given limits has the charge of one which is constant far out. -/
private theorem exists_charge_eq (hA : F.IsConnection A) (hAx : A ∈ W.withLimits x)
    (hEA : F.HasBoundedEnergy W.time A) (hiA : Integrable (F.chargeDensity A) T.volume) :
    ∃ (B : M → FormSpace) (R : ℝ), F.IsConnection B ∧ F.charge B = F.charge A ∧
      ∀ k, (W.toEnd k).IsConstantAfter B (x k) R := by
  obtain ⟨B, R, hB, ⟨u, hu, hn⟩, hBx⟩ := hAx
  refine ⟨B, R, hB, ?_, hBx⟩
  choose b hb hBb using hBx
  have h : IsEndSystem W.time fun k => (W.toEnd k).toEnd := W.isEndSystem
  have hi : Integrable (F.chargeDensity (F.gaugeTransform u A)) T.volume := by
    have h1 : F.chargeDensity (F.gaugeTransform u A) = F.chargeDensity A := funext fun x =>
      QuaternionBundle.chargeDensity_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x)
    rwa [h1]
  rw [← QuaternionBundle.charge_gaugeTransform hA hu]
  exact (QuaternionBundle.charge_eq_of_isNear h.isExhaustion (hA.gaugeTransform hu) hB hn
    (hEA.gaugeTransform hA hu) (h.hasBoundedEnergy hB (fun k => (b k).2.1) hBb) hi
    (h.integrable_chargeDensity hB (fun k => (b k).2.1) hBb)).symm

/-- **The charges of connections with the same limits** differ by integral multiples of `ν / 4`. -/
theorem QuaternionBundle.Ends.exists_int_charge_eq_of_mem_withLimits
    (hN : ∀ k, HasIndexStep ν J (N k).Slice) (hν : ν ∣ 4) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAx : A ∈ W.withLimits x) (hBx : B ∈ W.withLimits x)
    (hEA : F.HasBoundedEnergy W.time A) (hEB : F.HasBoundedEnergy W.time B)
    (hiA : Integrable (F.chargeDensity A) T.volume)
    (hiB : Integrable (F.chargeDensity B) T.volume) :
    ∃ k : ℤ, 4 * F.charge B = 4 * F.charge A + ν * k := by
  have := Fintype.ofFinite κ
  obtain ⟨A', R, hA', hAA, hAx⟩ := exists_charge_eq W hA hAx hEA hiA
  obtain ⟨B', R', hB', hBB, hBx⟩ := exists_charge_eq W hB hBx hEB hiB
  choose a ha hAa using hAx
  choose b hb hBb using hBx
  have h : IsEndSystem W.time fun k => (W.toEnd k).toEnd := W.isEndSystem
  have h1 (k : κ) : ∃ m : ℤ, 4 * ((W.toEnd k).toEnd.sign *
      (W.toEnd k).bundle.chernSimonsDifference (a k).1 (b k).1) = ν * m := by
    obtain ⟨u, hu, hub⟩ := Quotient.exact ((ha k).trans (hb k).symm)
    have h2 : IsNearlyDouble J (W.toEnd k).toEnd.Slice :=
      inferInstanceAs (IsNearlyDouble J (N k).Slice)
    have h3 : HasIndexStep ν J (W.toEnd k).toEnd.Slice := hN k
    obtain ⟨m, hm⟩ := h3.exists_int_chernSimonsDifference hν (a k).2.1 hu
    rw [hub] at hm
    rcases mul_self_eq_one_iff.1 (W.toEnd k).toEnd.sign_mul_self with h4 | h4
    · exact ⟨m, by rw [h4, one_mul, hm]⟩
    · exact ⟨-m, by rw [h4, neg_one_mul, mul_neg, hm, Int.cast_neg, mul_neg]⟩
  choose m hm using h1
  have h2 := h.charge_sub_charge_eq_sum (R := max R R') hA' hB' (fun k => (a k).2.1)
    (fun k => (b k).2.1) (fun k t y ht => hAa k t y ((le_max_left _ _).trans_lt ht))
    fun k t y ht => hBb k t y ((le_max_right _ _).trans_lt ht)
  refine ⟨∑ k, m k, ?_⟩
  rw [← hAA, ← hBB, ← sub_eq_iff_eq_add', ← mul_sub, h2, Int.cast_sum, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hm k

end FurtherProofs.Orbifold
