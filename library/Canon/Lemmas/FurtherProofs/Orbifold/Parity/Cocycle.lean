/-
The indices of the linearised equation on a cylinder over an orbifold, modulo four or two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.EndCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Indices on a cylinder modulo four or two

The charges of connections on a four-orbifold which are constant far out differ by an integer if
their limits are gauge equivalent, or by half an integer if the slices have vertices.  So the index
of the linearised equation on a cylinder modulo four or two is a difference of degrees of the
limits.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_int_charge_eq`: the charges.
* `FurtherProofs.Orbifold.SliceDatum.exists_degree`: the degrees.
-/

open scoped Manifold NNReal
open MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {ν : ℕ}

/-- **Connections which are constant far out with the same limits** have the same charge up to an
integral multiple of `ν / 4`. -/
theorem QuaternionBundle.Ends.exists_int_charge_eq (W : F.Ends N ε)
    (hN : ∀ k, HasIndexStep ν J (N k).Slice) (hν : ν ∣ 4) {x : ∀ k, (N k).CriticalClass}
    {A B : M → FormSpace} {R R' : ℝ} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R)
    (hBx : ∀ k, (W.toEnd k).IsConstantAfter B (x k) R') :
    ∃ n : ℤ, 4 * F.charge B = 4 * F.charge A + ν * n := by
  have h : IsEndSystem W.time fun k => (W.toEnd k).toEnd := W.isEndSystem
  have h1 {A : M → FormSpace} {R : ℝ} (hA : F.IsConnection A)
      (hAx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) :
      F.HasBoundedEnergy W.time A ∧ Integrable (F.chargeDensity A) T.volume := by
    choose b _ hb using hAx
    exact ⟨h.hasBoundedEnergy hA (fun k => (b k).2.1) hb,
      h.integrable_chargeDensity hA (fun k => (b k).2.1) hb⟩
  exact W.exists_int_charge_eq_of_mem_withLimits hN hν hA hB
    ⟨A, R, hA, .of_isNear (.refl T A), hAx⟩ ⟨B, R', hB, .of_isNear (.refl T B), hBx⟩ (h1 hA hAx).1
    (h1 hB hBx).1 (h1 hA hAx).2 (h1 hB hBx).2

end Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ν : ℕ} (hN : HasIndexStep ν J N.Slice) (hν : ν ∣ 4)
include hN hν

/-- **The charges of connections on a cylinder** which are constant far out. -/
theorem SliceDatum.exists_charge_eq :
    ∃ q : N.CriticalClass → ℝ, ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄,
      N.bundle.cylinder.IsConnection A →
        (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
          ∃ n : ℤ, 4 * N.bundle.cylinder.charge A = 4 * (q t - q s) + ν * n := by
  refine ⟨fun s => N.bundle.chernSimonsDifference 0 s.out.1, fun s t B R hB hBst => ?_⟩
  obtain ⟨A, hA, h1, h2⟩ := N.exists_isConnection_cylinder s.out.2.1 t.out.2.1
  have h3 : ∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) 1 := by
    rintro (k | k)
    · exact ⟨s.out, s.out_eq, fun r y hr => h1 (r + -1) y (by linarith [show 1 < -1 * r from hr])⟩
    · exact ⟨t.out, t.out_eq, fun r y hr => h2 (r + 1) y (by linarith [show 1 < 1 * r from hr])⟩
  obtain ⟨n, hn⟩ := N.cylinder.exists_int_charge_eq (fun k => by rcases k with k | k <;> exact hN)
    hν hA hB h3 hBst
  exact ⟨n, by rw [hn, N.charge_eq s.out.2.1 t.out.2.1 hA h1 h2]⟩

/-- **The index on a cylinder modulo `ν`** is a difference of degrees of the limits. -/
theorem SliceDatum.exists_degree {Q : Perturbation N.bundle.cylinder}
    {c : N.CriticalClass → N.CriticalClass → ℝ} (hc : ∀ s t u, c s t + c t u = c s u)
    (h : ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄
      (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index : ℝ) =
            4 * N.bundle.cylinder.charge A + c s t) :
    ∃ δ : N.CriticalClass → ZMod ν, ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄
      ⦃C : ℝ≥0⦄ (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod ν) = δ s - δ t := by
  obtain ⟨q, hq⟩ := exists_charge_eq hN hν
  rcases isEmpty_or_nonempty N.CriticalClass with h0 | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ => 0, fun s => h0.elim s⟩
  refine ⟨fun t => -⌊4 * q t + c s₀ t⌋, fun s t A R C hA hb hC hst => ?_⟩
  obtain ⟨n, hn⟩ := hq hA hst
  set i := (Q.sliceDeriv hA hb hC 0).toLinearMap.index
  have h1 : (i : ℝ) = 4 * N.bundle.cylinder.charge A + c s t := h hA hb hC hst
  have h2 : 4 * q t + c s₀ t = 4 * q s + c s₀ s + (i - ν * n : ℤ) := by
    push_cast
    linarith [hc s₀ s t]
  have h3 : ((ν * n : ℤ) : ZMod ν) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  beta_reduce
  rw [h2, Int.floor_add_intCast, Int.cast_add, Int.cast_sub, h3]
  ring

end FurtherProofs.Orbifold
