/-
The parity of the indices of the linearised equation at connections with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Cocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Padded

/-!
# The parity of the indices

Over a four-manifold with cylindrical ends an invertible operator which extends the linearised
equation by further unknowns and further equations has a number of them whose parity depends on the
limits only.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasParity W P e`: the parity is `e`.

## Main results

* `FurtherProofs.InstantonKnot.isFredholm_corner`: the corner of an invertible operator.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.hasParity_of_index`: the parities as indices.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_hasParity`: the parities.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Module
open LinearMap.FiniteRangeSetoid (equiv_iff_hasNoetherianRange)
open scoped LinearMap.FiniteRangeSetoid
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Corner

variable {E F U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The corners of an isomorphism and of its inverse. -/
private theorem equiv_id (e : (E × U) ≃L[ℝ] (F × W)) :
    (ContinuousLinearMap.fst ℝ E U ∘L (e.symm : F × W →L[ℝ] E × U) ∘L .inl ℝ F W).toLinearMap ∘ₗ
      (corner (e : E × U →L[ℝ] F × W)).toLinearMap ≈ LinearMap.id := by
  have h : ((-(LinearMap.fst ℝ E U ∘ₗ e.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inr ℝ F W)) ∘ₗ
      (LinearMap.snd ℝ F W ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.inl ℝ E U)).HasNoetherianRange :=
    LinearMap.HasNoetherianRange.of_isNoetherian_dom.comp_right _
  refine equiv_iff_hasNoetherianRange.2
    ((congrArg LinearMap.HasNoetherianRange (LinearMap.ext fun x => ?_)).mpr h)
  have h1 : e.symm ((e (x, 0)).1, 0) + e.symm (0, (e (x, 0)).2) = (x, 0) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, e.symm_apply_apply]
  exact sub_eq_iff_eq_add.2 (eq_neg_add_of_add_eq ((add_comm _ _).trans (congrArg Prod.fst h1)))

/-- **The corner of an invertible operator** is a Fredholm operator. -/
theorem isFredholm_corner [FiniteDimensional ℝ U] {S : E × U →L[ℝ] F × W} (hS : S.IsInvertible) :
    (corner S).IsFredholm := by
  obtain ⟨e, rfl⟩ := hS
  exact .of_isQuasiInverse ⟨equiv_id e, equiv_id e.symm⟩

/-- All operators have the same index if the corner of an invertible operator is zero. -/
theorem index_eq_of_corner_eq_zero [FiniteDimensional ℝ U] {S : E × U →L[ℝ] F × W}
    (hS : S.IsInvertible) (h : corner S = 0) (T : E →ₗ[ℝ] F) :
    T.index = finrank ℝ W - finrank ℝ U := by
  have h1 := isFredholm_corner hS
  have h2 := index_corner hS
  rw [h] at h1 h2
  have h3 : FiniteDimensional ℝ (0 : E →ₗ[ℝ] F).ker := h1.finite_ker
  have h4 : FiniteDimensional ℝ (F ⧸ (0 : E →ₗ[ℝ] F).range) := h1.finite_coker
  have h5 : FiniteDimensional ℝ E := by
    rw [LinearMap.ker_zero] at h3
    exact Module.Finite.of_surjective (⊤ : Submodule ℝ E).subtype fun x => ⟨⟨x, trivial⟩, rfl⟩
  have h6 : FiniteDimensional ℝ F := by
    rw [LinearMap.range_zero] at h4
    exact (Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ F) rfl).finiteDimensional
  rw [LinearMap.index_eq_of_finiteDimensional, ← h2]
  exact LinearMap.index_zero.symm

end Corner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

namespace QuaternionBundle.Ends

/-- The parity of the index at connections which are constant far out with the same limits. -/
private theorem exists_index_eq (hE : finrank ℝ E = 4) {W : F.Ends N ε} {Q : Perturbation F}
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
    obtain ⟨n, hn⟩ := W.exists_int_charge_eq hE hA hB hAx hBx
    have h1 := h hA hb hC hAx
    have h2 := h hB hb' hD hBx
    have h3 : (Q.sliceDeriv hB hb' hD 0).toLinearMap.index =
        (Q.sliceDeriv hA hb hC 0).toLinearMap.index + 2 * (4 * n) := by
      have h4 : ((Q.sliceDeriv hB hb' hD 0).toLinearMap.index : ℝ) =
          ((Q.sliceDeriv hA hb hC 0).toLinearMap.index + 2 * (4 * n) : ℤ) := by
        push_cast
        rw [h1, h2, hn]
        ring
      exact_mod_cast h4
    rw [h3, Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (4 * n)) 2).2 ⟨_, rfl⟩, add_zero]
  · exact ⟨0, fun A R C hA hb hC hAx => (h0 ⟨A, R, C, hA, hb, hC, hAx⟩).elim⟩

/-- An invertible operator which extends the linearised equation at a connection with the limits
`x` has `e x` further unknowns and equations, modulo two. -/
def HasParity (W : F.Ends N ε) (P : Family F Λ) (e : (∀ k, (N k).CriticalClass) → ZMod 2) : Prop :=
  ∀ ⦃x : ∀ k, (N k).CriticalClass⦄ ⦃z : Λ × (M → FormSpace)⦄, z.2 ∈ W.withLimits x →
    ∀ ⦃p q : ℕ⦄ ⦃S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)⦄,
      corner S = (P.problem fun _ _ => ()).fieldOperator z → S.IsInvertible →
        ((p + q : ℕ) : ZMod 2) = e x

/-- **The parity of the linearised equation** is that of the index at connections which are constant
far out. -/
theorem hasParity_of_index (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular) {P : Family F Λ}
    (hP : P.IsAdapted W) (hp : ∀ l x, ((P.metric l).toFun x).PosDef)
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
theorem exists_hasParity (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsRegular) {P : Family F Λ} (hP : P.IsAdapted W)
    (hp : ∀ l x, ((P.metric l).toFun x).PosDef) : ∃ e, W.HasParity P e := by
  obtain ⟨c₀, -, h₀, -⟩ := exists_hasIndices hE hE' W hN hP (Q := fun k => (N k).perturbation)
    fun k => ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  choose e he using exists_index_eq hE h₀
  exact ⟨e, W.hasParity_of_index hN hP hp he⟩

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
