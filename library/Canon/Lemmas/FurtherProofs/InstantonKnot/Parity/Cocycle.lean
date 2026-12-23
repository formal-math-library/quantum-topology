/-
The indices of the linearised equation on a cylinder modulo eight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.EndCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Indices on a cylinder modulo eight

The charges of connections on a four-manifold which are constant far out differ by an integer if
their limits are gauge equivalent.  So the index of the linearised equation on a cylinder modulo
eight is a difference of degrees of the limits.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_int_charge_eq`: the charges.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_degree`: the degrees.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **Connections which are constant far out with the same limits** have the same charge up to an
integer. -/
theorem QuaternionBundle.Ends.exists_int_charge_eq (hE : finrank ℝ E = 4) (W : F.Ends N ε)
    {x : ∀ k, (N k).CriticalClass} {A B : M → FormSpace} {R R' : ℝ} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R)
    (hBx : ∀ k, (W.toEnd k).IsConstantAfter B (x k) R') :
    ∃ n : ℤ, F.charge B = F.charge A + n := by
  have h : IsEndSystem W.time fun k => (W.toEnd k).toEnd := W.isEndSystem
  have h1 {A : M → FormSpace} {R : ℝ} (hA : F.IsConnection A)
      (hAx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) :
      F.HasBoundedEnergy W.time A ∧ Integrable (F.chargeDensity A) T.volume := by
    choose b _ hb using hAx
    exact ⟨h.hasBoundedEnergy hA (fun k => (b k).2.1) hb,
      h.integrable_chargeDensity hA (fun k => (b k).2.1) hb⟩
  exact exists_int_charge_eq_of_mem_withLimits (Φ := W.toEnd) hE h hA hB
    ⟨A, R, hA, .of_isNear (.refl T A), hAx⟩ ⟨B, R', hB, .of_isNear (.refl T B), hBx⟩ (h1 hA hAx).1
    (h1 hB hBx).1 (h1 hA hAx).2 (h1 hB hBx).2

end Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless]

/-- **The charges of connections on a cylinder** which are constant far out. -/
theorem SliceDatum.exists_charge_eq (hE : finrank ℝ E = 3) (N : SliceDatum J) :
    ∃ q : N.CriticalClass → ℝ, ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄,
      N.bundle.cylinder.IsConnection A →
        (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
          ∃ n : ℤ, N.bundle.cylinder.charge A = q t - q s + n := by
  refine ⟨fun s => N.bundle.chernSimonsDifference 0 s.out.1, fun s t B R hB hBst => ?_⟩
  obtain ⟨A, hA, h1, h2⟩ := N.exists_isConnection_cylinder s.out.2.1 t.out.2.1
  have h3 : ∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) 1 := by
    rintro (k | k)
    · exact ⟨s.out, s.out_eq, fun r y hr => h1 (r + -1) y (by linarith [show 1 < -1 * r from hr])⟩
    · exact ⟨t.out, t.out_eq, fun r y hr => h2 (r + 1) y (by linarith [show 1 < 1 * r from hr])⟩
  obtain ⟨n, hn⟩ := N.cylinder.exists_int_charge_eq (by rw [finrank_prod, finrank_self, hE]) hA hB
    h3 hBst
  exact ⟨n, by rw [hn, N.charge_eq s.out.2.1 t.out.2.1 hA h1 h2]⟩

/-- **The index on a cylinder modulo eight** is a difference of degrees of the limits. -/
theorem SliceDatum.exists_degree (hE : finrank ℝ E = 3) (N : SliceDatum J)
    {Q : Perturbation N.bundle.cylinder} {c : N.CriticalClass → N.CriticalClass → ℝ}
    (hc : ∀ s t u, c s t + c t u = c s u)
    (h : ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄
      (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index : ℝ) =
            8 * N.bundle.cylinder.charge A + c s t) :
    ∃ δ : N.CriticalClass → ZMod 8, ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄
      ⦃C : ℝ≥0⦄ (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 8) = δ s - δ t := by
  obtain ⟨q, hq⟩ := N.exists_charge_eq hE
  rcases isEmpty_or_nonempty N.CriticalClass with h0 | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ => 0, fun s => h0.elim s⟩
  refine ⟨fun t => -⌊8 * q t + c s₀ t⌋, fun s t A R C hA hb hC hst => ?_⟩
  obtain ⟨n, hn⟩ := hq hA hst
  set i := (Q.sliceDeriv hA hb hC 0).toLinearMap.index
  have h1 : (i : ℝ) = 8 * N.bundle.cylinder.charge A + c s t := h hA hb hC hst
  have h2 : 8 * q t + c s₀ t = 8 * q s + c s₀ s + (i - 8 * n : ℤ) := by
    push_cast
    linarith [hc s₀ s t]
  have h3 : ((8 * n : ℤ) : ZMod 8) = 0 := by
    push_cast
    exact (congrArg (· * (n : ZMod 8)) (ZMod.natCast_self 8)).trans (zero_mul _)
  beta_reduce
  rw [h2, Int.floor_add_intCast, Int.cast_add, Int.cast_sub, h3]
  ring

end FurtherProofs.InstantonKnot
