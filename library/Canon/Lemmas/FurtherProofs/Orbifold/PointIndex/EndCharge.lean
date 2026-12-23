/-
The index of the linearised equation and the charge, over orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.HessianFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.NearlyDoubleFlow

/-!
# Index and charge over orbifolds

Over a four-orbifold with cylindrical ends let two connections be constant far out, with the same
non-degenerate limits.  The difference of the indices of the linearised equation at them is four
times the difference of their charges.  For both are sums over the ends: of the spectral flows of
the perturbed Hessians between the slices, and of the differences of the values of the Chern-Simons
function.  The slices are gauge equivalent, and there the flow is four times the difference.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.hessianFlow_eq`: flows between gauge equivalent connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.index_sliceDeriv_sub`: index and charge.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [IsNearlyDouble I N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The spectral flow of the perturbed Hessians between gauge equivalent connections** is four
times the difference of the values of the Chern-Simons function. -/
theorem SliceTerm.hessianFlow_eq (S : SliceTerm F) (ha : F.IsConnection a) (hb : F.IsConnection b)
    (h : F.IsGaugeEquivalent a b) :
    (S.hessianFlow ha hb : ℝ) = 4 * F.chernSimonsDifference a b := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨m, hm, h1⟩ := S.exists_isSliceFlow_gaugeTransform ha hu
  have h2 : S.hessianFlow ha hb = 2 * m := IsSliceFlow.unique
    ⟨_, _, (S.exists_isExtension_hessian ha).choose_spec,
      (S.exists_isExtension_hessian hb).choose_spec, rfl⟩ h1
  rw [h2, Int.cast_mul, Int.cast_ofNat, ← hm]
  ring

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → FormSpace} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {R : ℝ}

/-- **The indices at connections which are constant far out and have the same limits** differ by
four times the difference of the charges. -/
theorem QuaternionBundle.Ends.index_sliceDeriv_sub {P : Perturbation F} {C : ℝ≥0}
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hBb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {x : ∀ k, (N k).CriticalClass}
    (hAx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R)
    (hBx : ∀ k, (W.toEnd k).IsConstantAfter B (x k) R) :
    ((P.sliceDeriv hB hBb hC 0).toLinearMap.index : ℝ) -
      (P.sliceDeriv hA hAb hC 0).toLinearMap.index = 4 * (F.charge B - F.charge A) := by
  have := Fintype.ofFinite κ
  have h : IsEndSystem W.time fun k => (W.toEnd k).toEnd := W.isEndSystem
  obtain ⟨R', hR'⟩ := hP
  choose a ha hAa using hAx
  choose b hb hBb' using hBx
  set r := max 1 (max R R')
  have hr : R ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hr' : R' ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hPr (k : κ) : (W.toEnd k).IsSliceTermAfter P.toFun r := fun A hA t y ht =>
    hR' k A hA t y (hr'.trans_lt ht)
  have hAr (k : κ) (t : ℝ) (y : (W.toEnd k).toEnd.Slice) (ht : r < (W.toEnd k).toEnd.sign * t) :=
    hAa k t y (hr.trans_lt ht)
  have hBr (k : κ) (t : ℝ) (y : (W.toEnd k).toEnd.Slice) (ht : r < (W.toEnd k).toEnd.sign * t) :=
    hBb' k t y (hr.trans_lt ht)
  rw [h.index_sliceDeriv_sub_eq_sum (lt_max_of_lt_left one_pos) hPr hPr hA hB hAb hBb hC hC
    (fun k => (a k).2.1) (fun k => (b k).2.1) hAr hBr (fun k v hv => hN k _ (a k).2 v hv)
    fun k v hv => hN k _ (b k).2 v hv, h.charge_sub_charge_eq_sum hA hB (fun k => (a k).2.1)
    (fun k => (b k).2.1) hAr hBr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : IsNearlyDouble J (W.toEnd k).toEnd.Slice := inferInstanceAs (IsNearlyDouble J (N k).Slice)
  rw [(W.toEnd k).term.hessianFlow_eq _ _ (Quotient.exact ((ha k).trans (hb k).symm)),
    mul_left_comm]

end FurtherProofs.Orbifold
