/-
The parity of the indices of the linearised equation over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.LimitParity
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Cocycle

/-!
# The parity of the indices

Over a four-orbifold with cylindrical ends an invertible operator which extends the linearised
equation by further unknowns and further equations has a number of them whose parity depends on the
limits only.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasParity_of_index`: the parities as indices.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_hasParity`: the parities.
-/

open scoped Manifold NNReal
open MeasureTheory Module
open FurtherProofs.InstantonKnot (corner index_corner index_eq_of_corner_eq_zero isFredholm_corner
  isFredholm_of_fst_comp_inr)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

namespace QuaternionBundle.Ends

/-- The parity of the index at connections which are constant far out with the same limits. -/
private theorem exists_index_eq {W : F.Ends N ε} {Q : Perturbation F}
    {c : (∀ k, (N k).CriticalClass) → ℝ} (h : W.HasIndices Q c) (x : ∀ k, (N k).CriticalClass) :
    ∃ a : ZMod 2, ∀ ⦃A : M → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄ (hA : F.IsConnection A)
      (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C),
        (∀ k, (W.toEnd k).IsConstantAfter A (x k) R) →
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 2) = a := by
  by_cases h0 : ∃ (A : M → FormSpace) (R : ℝ) (C : ℝ≥0) (_ : F.IsConnection A)
    (_ : ∃ K, ∀ y, ‖A y‖ ≤ K) (_ : F.imaginaryForms.IsEmbedded C),
      ∀ k, (W.toEnd k).IsConstantAfter A (x k) R
  · obtain ⟨A, R, C, hA, hb, hC, hAx⟩ := h0
    refine ⟨(Q.sliceDeriv hA hb hC 0).toLinearMap.index, fun B R' D hB hb' hD hBx => ?_⟩
    obtain ⟨n, hn⟩ := W.exists_int_charge_eq (fun k => (N k).hasIndexStep) (by norm_num)
      hA hB hAx hBx
    have h1 := h hA hb hC hAx
    have h2 := h hB hb' hD hBx
    have h3 : (Q.sliceDeriv hB hb' hD 0).toLinearMap.index =
        (Q.sliceDeriv hA hb hC 0).toLinearMap.index + 2 * n := by
      have h4 : ((Q.sliceDeriv hB hb' hD 0).toLinearMap.index : ℝ) =
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index + 2 * n : ℤ) := by
        push_cast
        rw [h1, h2, hn]
        push_cast
        ring
      exact_mod_cast h4
    rw [h3, Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * n) 2).2 ⟨_, rfl⟩, add_zero]
  · exact ⟨0, fun A R C hA hb hC hAx => (h0 ⟨A, R, C, hA, hb, hC, hAx⟩).elim⟩

/-- **The parity of the linearised equation** is that of the index at connections which are constant
far out. -/
theorem hasParity_of_index (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular) {P : Family F Λ}
    (hP : P.IsAdapted W) (hp : ∀ l x, IsStraight ((P.metric l).toFun x))
    {e : (∀ k, (N k).CriticalClass) → ZMod 2}
    (he : ∀ x, ∀ ⦃A : M → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄ (hA : F.IsConnection A)
      (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C),
        (∀ k, (W.toEnd k).IsConstantAfter A (x k) R) →
          ((P.fixedTerm.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 2) = e x) :
    W.HasParity P e := by
  intro x z hz p q S hS hi
  obtain ⟨l, A⟩ := z
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hz
  have hb := W.exists_norm_le hA₀ h
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC' := F.imaginaryForms.isEmbedded hC
  rw [← he x hA₀ hb hC' h]
  have h1 := index_corner hi
  rw [finrank_fin_fun, finrank_fin_fun] at h1
  have key : (P.fixedTerm.sliceDeriv hA₀ hb hC' 0).toLinearMap.index = (q - p : ℤ) := by
    by_cases h2 : F.theory.IsField A ∧ ∃ L, (P.problem fun _ _ => ()).IsLinearization (l, A) L
    · obtain ⟨L, hL, -, hLi⟩ := W.hasDimension hP hN hA₀ h hb hC' h2.1 hn (hp l)
        (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) h2.2
      rw [hL.fieldOperator_eq h2.1] at hS
      have h3 := (isFredholm_of_fst_comp_inr (isFredholm_corner hi) (L := L)
        fun v => (DFunLike.congr_fun hS v).symm).2
      exact (add_right_cancel (sub_left_injective (hLi.symm.trans h3))).trans h1
    · have h3 : (P.problem fun _ _ => ()).fieldOperator (l, A) = 0 := by
        by_cases hA : F.theory.IsField A
        · have h5 : (P.problem fun _ _ => ()).linearization (l, A) = 0 :=
            dif_neg fun h5 => h2 ⟨hA, h5⟩
          rw [Problem.fieldOperator, if_pos hA, h5]
          exact ContinuousLinearMap.ext fun _ => rfl
        · exact if_neg hA
      have h4 := index_eq_of_corner_eq_zero hi (hS.trans h3)
        (P.fixedTerm.sliceDeriv hA₀ hb hC' 0).toLinearMap
      rwa [finrank_fin_fun, finrank_fin_fun] at h4
  rw [key]
  push_cast
  rw [CharTwo.sub_eq_add, add_comm]

/-- The parity of the linearised equation depends on the limits only. -/
theorem exists_hasParity (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular) {P : Family F Λ}
    (hP : P.IsAdapted W) (hp : ∀ l x, IsStraight ((P.metric l).toFun x)) :
    ∃ e, W.HasParity P e := by
  obtain ⟨c₀, -, h₀, -⟩ := W.exists_hasIndices hN hP (Q := fun k => (N k).perturbation)
    fun k => ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  choose e he using exists_index_eq h₀
  exact ⟨e, W.hasParity_of_index hN hP hp he⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
