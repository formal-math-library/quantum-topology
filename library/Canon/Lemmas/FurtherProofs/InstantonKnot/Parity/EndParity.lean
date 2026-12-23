/-
The parity of the linearised equation is the sum of the degrees of the limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.UnitIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.LimitParity

/-!
# Parities and degrees

If the spectral flow between the critical connections of each slice is the difference of their
degrees, then the parity of the linearised equation is the sum of the degrees of the limits and of a
constant.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_index_eq_add_sum`: indices.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_hasParity_sum`: parities.
-/

open scoped ContDiff NNReal
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
  {d : ∀ k, (N k).CriticalClass → ZMod 2}
  (hd : ∀ k (b b' : {b // (N k).term.IsCritical b}),
    ((N k).term.hessianFlow b.2.1 b'.2.1 : ZMod 2) = d k ⟦b'⟧ - d k ⟦b⟧)
include hN hd

/-- **The indices modulo two** are the sums of the degrees of the limits and of a constant. -/
theorem exists_index_eq_add_sum {P : Perturbation F}
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) :
    ∃ c : ZMod 2, ∀ (x : ∀ k, (N k).CriticalClass) ⦃A : M → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄
      (hA : F.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C),
        (∀ k, (W.toEnd k).IsConstantAfter A (x k) R) →
          ((P.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 2) = c + ∑ k, d k (x k) := by
  obtain ⟨R₀, hP⟩ := hP
  by_cases hx : Nonempty (∀ k, (N k).CriticalClass)
  · obtain ⟨x₀⟩ := hx
    obtain ⟨A₀, hA₀, hx₀⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
      fun e => (Quotient.out (x₀ e)).2.1
    have hb₀ := W.exists_norm_le hA₀ (x := x₀) fun e =>
      ⟨Quotient.out (x₀ e), Quotient.out_eq (x₀ e), hx₀ e⟩
    obtain ⟨C₀, hC₀⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    have hC₀ := F.imaginaryForms.isEmbedded hC₀
    refine ⟨(P.sliceDeriv hA₀ hb₀ hC₀ 0).toLinearMap.index - ∑ e, d e (x₀ e),
      fun x A R C hA hb hC hx => ?_⟩
    choose b hbx hAb using hx
    have hR : 1 ≤ max 1 (max R R₀) := le_max_left _ _
    have hR' : max R R₀ ≤ max 1 (max R R₀) := le_max_right _ _
    have h1 := W.isEndSystem.index_sliceDeriv_sub_eq_sum (Φ := W.toEnd)
      (one_pos.trans_le hR)
      (fun e A hA t y ht => hP e A hA t y (((le_max_right _ _).trans hR').trans_lt ht))
      (fun e A hA t y ht => hP e A hA t y (((le_max_right _ _).trans hR').trans_lt ht))
      hA₀ hA hb₀ hb hC₀ hC (fun e => (Quotient.out (x₀ e)).2.1) (fun e => (b e).2.1)
      (fun e t y ht => hx₀ e t y (hR.trans_lt ht))
      (fun e t y ht => hAb e t y (((le_max_left _ _).trans hR').trans_lt ht))
      (fun e => hN e _ (Quotient.out (x₀ e)).2) fun e => hN e _ (b e).2
    have h2 (e) := (hd e (Quotient.out (x₀ e)) (b e)).trans
      (congrArg₂ (fun u v => d e u - d e v) (hbx e) (Quotient.out_eq (x₀ e)))
    have h3 := intCast_eq_add_sum (fun e => (W.toEnd e).toEnd.sign_mul_self)
      ((Int.cast_sub _ _).trans h1) (i := (P.sliceDeriv hA₀ hb₀ hC₀ 0).toLinearMap.index)
      (by simp) h2
    rw [h3, Finset.sum_sub_distrib]
    ring
  · exact ⟨0, fun x => (hx ⟨x⟩).elim⟩

/-- **The parity of the linearised equation** is the sum of the degrees of the limits and of a
constant. -/
theorem exists_hasParity_sum {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsAdapted W)
    (hp : ∀ l x, ((P.metric l).toFun x).PosDef) :
    ∃ c : ZMod 2, W.HasParity P fun x => c + ∑ k, d k (x k) := by
  obtain ⟨c, h⟩ := W.exists_index_eq_add_sum hN hd hP
  exact ⟨c, W.hasParity_of_index hN hP hp h⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
