/-
The numbers of four-orbifolds with ends in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Charge
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily

/-!
# The numbers of orbifolds in other frames

The index of the linearised equation over a four-orbifold with cylindrical ends is four times the
charge plus a number of the orbifold, which depends on the limits.  The frames may be changed to
those of another metric, which is one on the ends.  This changes neither the index nor the charge,
so the numbers of the orbifold stay the same.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndices.index_operator`: the index for one
  parameter of a family.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasIndices.eq_of_stretch`: **the numbers in other
  frames**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.innerPart_stretch`: the part which does not depend
  on the limits.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open InstantonKnot (isFredholm_comp_inr isFredholm_of_fst_comp_inr)

/-- Operators which correspond have the same index. -/
private theorem index_eq {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}
    (hD : D.IsFredholm) {a : X' ≃L[ℝ] X} {b : Y' ≃L[ℝ] Y} (h : ∀ x, D (a x) = b (D' x)) :
    D'.toLinearMap.index = D.toLinearMap.index := by
  have h1 : D' = (b.symm : Y →L[ℝ] Y') ∘L D ∘L (a : X' →L[ℝ] X) :=
    ContinuousLinearMap.ext fun x => (b.symm_apply_eq.2 (h x)).symm
  rw [h1]
  exact (FloerAnalysis.isFredholm_equiv_comp hD a b.symm).2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ} {c : (∀ k, (N k).CriticalClass) → ℝ}
  (hN : ∀ k, (N k).term.IsRegular) (hP : P.IsAdapted W)
  (hl : ∀ y, IsStraight ((P.metric l).toFun y))
include hN hP hl

/-- **The index for one parameter** at a connection which is constant far out. -/
theorem HasIndices.index_operator (hc : W.HasIndices P.fixedTerm c)
    {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace} {R : ℝ} (hA : F.IsConnection A)
    (h : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) : (P.operator l A).IsFredholm ∧
      ((P.operator l A).toLinearMap.index : ℝ) = 4 * F.charge A + c x := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have hb := W.exists_norm_le hA h
  obtain ⟨L, hL, -⟩ := P.exists_operator_eq l ⟨hA, hb⟩ hC
  obtain ⟨L', hL', h1, h2⟩ := W.hasDimension hP hN hA h hb hC ⟨hA, hb⟩ (.of_isNear (.refl _ _)) hl
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) ⟨L, hL⟩
  have h3 : P.operator l A = .fst ℝ _ Unit ∘L L' ∘L .inr ℝ Λ _ := hL'.fieldOperator_eq ⟨hA, hb⟩
  have h4 : (P.operator l A).IsFredholm := by
    rw [h3]
    exact (FloerAnalysis.isFredholm_equiv_comp (isFredholm_comp_inr h1) (.refl ℝ _)
      (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1
  have h5 := (isFredholm_of_fst_comp_inr h4 fun J => (DFunLike.congr_fun h3 J).symm).2
  exact ⟨h4, (congrArg Int.cast (add_right_cancel (sub_left_inj.1 (h5.symm.trans h2)))).trans
    (hc hA hb hC h)⟩

variable {G : T.Stretch} (hW : ∀ x, 0 < W.time x → G.toFun x = 1)
  (hl' : ∀ y, IsStraight ((G.relative (P.metric l)).toFun y))
include hl'

/-- **The numbers of an orbifold** are the same in the frames of the metric `G`, if some metric is
straight in both frames. -/
theorem HasIndices.eq_of_stretch (hc : W.HasIndices P.fixedTerm c)
    {c' : (∀ k, (N k).CriticalClass) → ℝ}
    (hc' : (W.stretch le_rfl hW).HasIndices (P.fixedTerm.stretch (W.isEndSystem.isCompact_le 0)
      fun x hx => hW x (not_le.1 hx)) c') : c' = c := by
  funext x
  have hK := W.isEndSystem.isCompact_le 0
  have hG (y) (hy : y ∉ {y | W.time y ≤ 0}) : G.toFun y = 1 := hW y (not_le.1 hy)
  obtain ⟨A, hA, hAx⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (x k).out.2.1
  have h1 (k : κ) (t : ℝ) (y : (N k).Slice) :
      ((W.stretch le_rfl hW).endAt k).map (t, y) = (W.endAt k).map (t, y) := by
    rw [stretch_map, mul_zero, add_zero]
  obtain ⟨h2, h3⟩ := hc.index_operator hN hP hl hA (R := 1) fun k =>
    ⟨(x k).out, Quotient.out_eq _, hAx k⟩
  obtain ⟨-, h4⟩ := HasIndices.index_operator (P := P.stretch hK hG) hN
    (hP.imp' _ fun R hR k => W.isSliceTermAfter_stretch le_rfl hW (hR k)) hl' hc'
    ((F.isConnection_components G).2 hA) (x := x) (R := 1) fun k =>
      ⟨(x k).out, Quotient.out_eq _, fun t y ht => by
        refine (congrArg (G.components A) (h1 k t y)).trans
          ((G.components_of_eq_one A (hW _ ?_)).trans (hAx k t y ht))
        have h5 : 0 < ε k * t := zero_lt_one.trans ht
        exact h5.trans_eq (W.time_map k (p := (t, y)) h5).symm⟩
  have h5 := ((P.isImage_stretch hK hG).isMatching_symm (W := W) (W' := W.stretch le_rfl hW)
    (R := 0) (fun k t y _ => h1 k t y)
    (fun l l' y hy => (P.turn_stretch hK hG l hy).trans (P.turn_stretch hK hG l' hy).symm)
      l).fieldOperator_apply (l, G.components A)
  dsimp only at h5
  rw [(Equiv.symm_apply_eq _).2 (F.carry_stretch hK hG hA).symm] at h5
  have h6 := index_eq h2 h5
  rw [F.charge_stretch G hA] at h4
  have h7 : ((P.operator l A).toLinearMap.index : ℝ) = 4 * F.charge A + c' x :=
    (congrArg Int.cast h6).symm.trans h4
  linarith

/-- **The part of these numbers** which does not depend on the limits. -/
theorem innerPart_stretch (hx : ∀ k, Nonempty (N k).CriticalClass) {δ : ℝ}
    (hδ : ∀ k, (N k).HasGap δ) : (W.stretch le_rfl hW).innerPart δ = W.innerPart δ := by
  cases nonempty_fintype κ
  have hQ (k : κ) : ∃ R, ∀ i, ((N k).cylinder.toEnd i).IsSliceTermAfter
      (N k).perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  have hP' : ∃ R, ∀ k, ((W.stretch le_rfl hW).toEnd k).IsSliceTermAfter
      (P.fixedTerm.stretch (W.isEndSystem.isCompact_le 0) fun x hx => hW x (not_le.1 hx)).toFun R :=
    hP.imp' _ fun R hR k => W.isSliceTermAfter_stretch le_rfl hW (hR k)
  obtain ⟨c, -, hc, -⟩ := W.exists_hasIndices hN hP hQ
  obtain ⟨c', -, hc', -⟩ := (W.stretch le_rfl hW).exists_hasIndices hN hP' hQ
  have h1 := hc.eq_innerPart_add hN hP hδ fun k => (hx k).some
  have h2 := hc'.eq_innerPart_add hN hP' hδ fun k => (hx k).some
  rw [hc.eq_of_stretch hN hP hl hW hl' hc'] at h2
  linarith

end FurtherProofs.Orbifold.QuaternionBundle.Ends
