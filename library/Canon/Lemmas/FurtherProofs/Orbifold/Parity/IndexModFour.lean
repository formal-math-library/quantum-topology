/-
The indices over orbifolds with ends, modulo four.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Degree
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting

/-!
# Indices modulo four

The classes of critical connections of a closed three-orbifold have degrees modulo four.  Over a
four-orbifold with such ends the index of the linearised equation at connections which are constant
far out is the sum of the degrees of the limits and of a constant, modulo four.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndexModFour`: the index as a function of the
  limits.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsIndexDegree.hessianFlow_eq`: spectral flows.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_hasIndexModFour`: **the index**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndexModFour.eq_of_number_ne_zero`: counted
  solutions.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Module
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **The spectral flow** between critical connections is the difference of their degrees. -/
theorem SliceDatum.IsIndexDegree.hessianFlow_eq {N : SliceDatum J} {δ : N.CriticalClass → ZMod 4}
    (hδ : N.IsIndexDegree δ) (hN : N.term.IsRegular) (a b : {A // N.term.IsCritical A}) :
    (N.term.hessianFlow a.2.1 b.2.1 : ZMod 4) = δ ⟦a⟧ - δ ⟦b⟧ := by
  obtain ⟨A, hA, hA1, hA2⟩ := N.exists_isConnection_cylinder a.2.1 a.2.1
  obtain ⟨C, hC⟩ := N.cylinder.exists_isEmbedded
  obtain ⟨B, hB, hB1, hB2⟩ := N.exists_isConnection_cylinder a.2.1 b.2.1
  have h1 {A : ℝ × N.Slice → FormSpace} {b : {A // N.term.IsCritical A}}
      (h1 : ∀ t y, t < -2 → A (t, y) = liftForm (a.1 y))
      (h2 : ∀ t y, 2 < t → A (t, y) = liftForm (b.1 y)) :
      ∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits ⟦a⟧ ⟦b⟧ k) 3 := by
    rintro (k | k)
    · exact ⟨a, rfl, fun t z ht => h1 (t + -1) z (by linarith [show 3 < -1 * t from ht])⟩
    · exact ⟨b, rfl, fun t z ht => h2 (t + 1) z (by linarith [show 3 < 1 * t from ht])⟩
  have h3 := h1 hA1 hA2
  have h4 := h1 hB1 hB2
  have hAb := N.cylinder.exists_norm_le hA h3
  have hBb := N.cylinder.exists_norm_le hB h4
  have hP (k : Fin 1 ⊕ Fin 1) : (N.cylinder.toEnd k).IsSliceTermAfter N.perturbation.toFun 3 :=
    fun A _ t y _ => by rcases k with k | k <;> exact one_smul ℝ _
  have h5 := N.cylinder.isEndSystem.index_sliceDeriv_sub_eq_sum (Φ := N.cylinder.toEnd) (R := 3)
    (by norm_num) hP hP hA hB hAb hBb hC hC (a := Sum.rec (fun _ => a.1) fun _ => a.1)
    (b := Sum.rec (fun _ => a.1) fun _ => b.1) (Sum.rec (fun _ => a.2.1) fun _ => a.2.1)
    (Sum.rec (fun _ => a.2.1) fun _ => b.2.1)
    (Sum.rec (fun _ t z ht => hA1 (t + -1) z (by linarith [show 3 < -1 * t from ht]))
      fun _ t z ht => hA2 (t + 1) z (by linarith [show 3 < 1 * t from ht]))
    (Sum.rec (fun _ t z ht => hB1 (t + -1) z (by linarith [show 3 < -1 * t from ht]))
      fun _ t z ht => hB2 (t + 1) z (by linarith [show 3 < 1 * t from ht]))
    (Sum.rec (fun _ => hN _ a.2) fun _ => hN _ a.2) (Sum.rec (fun _ => hN _ a.2) fun _ => hN _ b.2)
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h5
  have h6 : (N.term.hessianFlow a.2.1 a.2.1 : ℝ) = 0 := by
    rw [N.term.hessianFlow_eq _ _ (Quotient.exact (rfl : (⟦a⟧ : N.CriticalClass) = ⟦a⟧)),
      QuaternionBundle.chernSimonsDifference_self, mul_zero]
  replace h5 : ((N.perturbation.sliceDeriv hB hBb hC 0).toLinearMap.index : ℝ) -
      (N.perturbation.sliceDeriv hA hAb hC 0).toLinearMap.index =
        -1 * N.term.hessianFlow a.2.1 a.2.1 + 1 * N.term.hessianFlow a.2.1 b.2.1 := h5
  rw [h6, mul_zero, zero_add, one_mul] at h5
  rw [← Int.cast_injective (α := ℝ) ((Int.cast_sub _ _).trans h5), Int.cast_sub, hδ hB hBb hC h4,
    hδ hA hAb hC h3, sub_self, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {P : Perturbation F}

namespace QuaternionBundle.Ends

/-- The function `e` of the limits gives the indices of the linearised equation at connections which
are constant far out, modulo four. -/
def HasIndexModFour (W : F.Ends N ε) (P : Perturbation F)
    (e : (∀ k, (N k).CriticalClass) → ZMod 4) : Prop :=
  ∀ ⦃x : ∀ k, (N k).CriticalClass⦄ ⦃A : M → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄ (hA : F.IsConnection A)
    (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C),
      (∀ k, (W.toEnd k).IsConstantAfter A (x k) R) →
        ((P.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 4) = e x

/-- **The index modulo four** is the sum of the degrees of the limits and of a constant. -/
theorem exists_hasIndexModFour [Fintype κ] (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    {δ : ∀ k, (N k).CriticalClass → ZMod 4} (hδ : ∀ k, (N k).IsIndexDegree (δ k)) :
    ∃ s, W.HasIndexModFour P fun x => s + ∑ k, if 0 < ε k then -δ k (x k) else δ k (x k) := by
  by_cases h0 : Nonempty (∀ k, (N k).CriticalClass)
  · obtain ⟨x₀⟩ := h0
    obtain ⟨A₀, hA₀, hA₀x⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
      fun k => (x₀ k).out.2.1
    have h1 (k : κ) : (W.toEnd k).IsConstantAfter A₀ (x₀ k) 1 :=
      ⟨(x₀ k).out, Quotient.out_eq _, hA₀x k⟩
    have hb₀ := W.exists_norm_le hA₀ h1
    obtain ⟨C₀, hC₀⟩ := W.exists_isEmbedded
    obtain ⟨R₀, hR₀⟩ := hP
    refine ⟨(P.sliceDeriv hA₀ hb₀ hC₀ 0).toLinearMap.index -
      ∑ k, if 0 < ε k then -δ k (x₀ k) else δ k (x₀ k), fun x A R C hA hb hC hAx => ?_⟩
    choose a ha hAa using fun k => show ∃ a : {A // (N k).term.IsCritical A}, ⟦a⟧ = x k ∧
      ∀ t y, R < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (a.1 y) from hAx k
    set r := max 1 (max R₀ R)
    have hr : R₀ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hr' : R ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have h2 := W.isEndSystem.index_sliceDeriv_sub_eq_sum (Φ := W.toEnd) (P := P) (Q := P) (R := r)
      (lt_max_of_lt_left one_pos) (fun k A hA t y ht => hR₀ k A hA t y (hr.trans_lt ht))
      (fun k A hA t y ht => hR₀ k A hA t y (hr.trans_lt ht)) hA₀ hA hb₀ hb hC₀ hC
      (a := fun k => (x₀ k).out.1) (b := fun k => (a k).1) (fun k => (x₀ k).out.2.1)
      (fun k => (a k).2.1) (fun k t y ht => hA₀x k t y ((le_max_left _ _).trans_lt ht))
      (fun k t y ht => hAa k t y (hr'.trans_lt ht)) (fun k => hN k _ (x₀ k).out.2)
      fun k => hN k _ (a k).2
    have h3 : (P.sliceDeriv hA hb hC 0).toLinearMap.index -
        (P.sliceDeriv hA₀ hb₀ hC₀ 0).toLinearMap.index = ∑ k, (if 0 < ε k then 1 else -1) *
          (N k).term.hessianFlow (x₀ k).out.2.1 (a k).2.1 := by
      refine Int.cast_injective (α := ℝ) ((Int.cast_sub _ _).trans (h2.trans ?_))
      push_cast
      refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      show ε k = _
      rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h4 | h4
      · rw [h4, if_pos one_pos]
      · rw [h4, if_neg (by norm_num)]
    have h4 (k : κ) : ((N k).term.hessianFlow (x₀ k).out.2.1 (a k).2.1 : ZMod 4) =
        δ k (x₀ k) - δ k (x k) :=
      ((hδ k).hessianFlow_eq (hN k) _ _).trans (by rw [Quotient.out_eq, ha k])
    replace h3 := congrArg (Int.cast : ℤ → ZMod 4) h3
    push_cast at h3
    beta_reduce
    rw [eq_add_of_sub_eq h3, add_comm, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [h4]
    split_ifs <;> ring
  · exact ⟨0, fun x => (h0 ⟨x⟩).elim⟩

/-- The index if some solution of dimension zero has the limits `x`. -/
theorem HasIndexModFour.eq_of_number_ne_zero [Finite κ] {W : F.Ends N ε} {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : Family F Λ}
    {e : (∀ k, (N k).CriticalClass) → ZMod 4} (he : W.HasIndexModFour P.fixedTerm e)
    (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsAdapted W)
    (hl : ∀ l x, IsStraight ((P.metric l).toFun x)) {f : Λ → (M → FormSpace) → Φ}
    (hf : F.theory.IsCondition f) {x : ∀ k, (N k).CriticalClass} {K : Set (Λ × (M → FormSpace))}
    (hK : ∀ z ∈ K, z.2 ∈ W.withLimits x) {sgn : Λ × (M → FormSpace) →
      (Λ × F.imaginaryForms.jets →L[ℝ] MeasureTheory.Lp (ImaginaryForm 4) 2 T.volume × Φ) → ℤ}
    (h : (P.problem f).number K sgn ≠ 0) : e x + finrank ℝ Λ = finrank ℝ Φ := by
  classical
  obtain ⟨c, hc⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  have h1 : (P.problem f).IsRegular c.out.1 := of_not_not fun h => hc (if_neg h)
  have hz := c.out.2
  obtain ⟨A₀, R, hA₀, hn, hx⟩ := hK _ hz.2
  have hb := W.exists_norm_le hA₀ hx
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have h2 := W.hasDimension_of_memLp hP hN hA₀ hx hb hC hz.1.isField hn (hl c.out.1.1) hf
    (hz.1.equation_eq_zero ▸ .zero)
  rw [← he hA₀ hb hC hx]
  have h3 := congrArg (Int.cast : ℤ → ZMod 4) (hasDimension_eq h2 h1.hasDimension)
  push_cast at h3
  exact sub_eq_zero.1 h3

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
