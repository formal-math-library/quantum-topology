/-
The parity of the linearised equations and their indices, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LimitParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses

/-!
# Parities and indices over orbifolds

Over a four-orbifold with cylindrical ends the parity of the linearised equations is that of their
indices at connections which are constant far out.  It does not depend on the metric and on the
perturbation inside.  If it is odd, then regular solutions are not isolated.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasParity.index_eq`: **the index**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasParity.eq`: **two families**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasParity.hasDimensionsFrom_one`: **odd indices**.
-/

open scoped Manifold NNReal
open Filter MeasureTheory Module Set
open FurtherProofs.InstantonKnot (bordered corner_bordered exists_corner_eq index_corner
  isFredholm_corner isFredholm_of_fst_comp_inr isInvertible_bordered)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.HasParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {e : (∀ k, (N k).CriticalClass) → ZMod 2}

/-- **Odd indices**: if the linearised equations of the family have odd indices, then regular
solutions have at least the dimension one. -/
theorem hasDimensionsFrom_one (he : W.HasParity P e) (h : ∀ x, e x = finrank ℝ Λ + 1)
    (hr : ∀ x : ∀ k, (N k).CriticalClass,
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) :
    P.HasDimensionsFrom W univ 1 := by
  intro x d z hz _
  by_contra! hd
  have hz' : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} := ⟨hz.1, hz.2.1⟩
  obtain rfl : d = 0 := le_antisymm (by omega) ((hr x).nonneg hz' hz.2.2 (by omega))
  obtain ⟨L, hL, hi⟩ := (hr x).isRegular hz' hz.2.2 le_rfl
  have h1 := he hz.2.1 ((corner_bordered L).trans
    (Family.fst_comp_eq_fieldOperator hL hz.1.isField)) (isInvertible_bordered hi)
  rw [h x, finrank_zero_of_subsingleton (M := Unit)] at h1
  simp at h1

omit [FiniteDimensional ℝ Λ] in
/-- The parity for other ends, with the same connections near limits. -/
theorem of_withLimits {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W' : F.Ends N' ε'}
    {e' : (∀ k, (N' k).CriticalClass) → ZMod 2} (he : W.HasParity P e)
    (h : ∀ x', ∃ x, W'.withLimits x' ⊆ W.withLimits x ∧ e' x' = e x) : W'.HasParity P e' := by
  intro x' z hz p q S hS hi
  obtain ⟨x, hx, hxe⟩ := h x'
  exact (he (hx hz) hS hi).trans hxe.symm

variable [T2Space M] [Finite κ]

/-- **The parity** is that of the index at connections which are constant far out. -/
theorem index_eq (he : W.HasParity P e) (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace} {R : ℝ} {C : ℝ≥0} (hA : F.IsConnection A)
    (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (h : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R) :
    ((P.fixedTerm.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 2) = e x := by
  cases nonempty_fintype κ
  have f : F.theory.IsField A := ⟨hA, hb⟩
  have hn : F.InClass A A := .of_isNear (.refl T A)
  have hz : A ∈ W.withLimits x := ⟨A, R, hA, hn, h⟩
  obtain ⟨L₀, hL₀, -⟩ := P.exists_operator_eq (0 : Λ) f hC
  obtain ⟨L, hL, -, hi⟩ := W.hasDimension hP.isAdapted hN hA h hb hC f hn (hP.isStraight 0)
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) ⟨L₀, hL₀⟩
  obtain ⟨p, q, S, hS, iS⟩ :=
    exists_corner_eq (isFredholm_operator_of_mem_withLimits hP hN (hP.isStraight 0) f hz)
  have h1 := index_corner iS
  rw [finrank_fin_fun, finrank_fin_fun] at h1
  have h2 := hS.trans (hL.fieldOperator_eq f)
  have h3 := (isFredholm_of_fst_comp_inr (isFredholm_corner iS) (L := L)
    fun v => (DFunLike.congr_fun h2 v).symm).2
  rw [← he (z := (0, A)) hz hS iS,
    (add_right_cancel (sub_left_injective (hi.symm.trans h3))).trans h1]
  push_cast
  rw [CharTwo.sub_eq_add, add_comm]

variable {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  {P' : Family F Λ'}

/-- **Two families** have the same parity, whatever their metrics and perturbations are inside. -/
theorem eq {e' : (∀ k, (N k).CriticalClass) → ZMod 2} (he : W.HasParity P e)
    (he' : W.HasParity P' e') (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) : e = e' := by
  cases nonempty_fintype κ
  funext x
  obtain ⟨δ, hδ⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
  obtain ⟨A, hA, h⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (x k).out.2.1
  have hAx (k : κ) : (W.toEnd k).IsConstantAfter A (x k) 1 := ⟨(x k).out, Quotient.out_eq _, h k⟩
  have hb := W.exists_norm_le hA hAx
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  have hQ (k : κ) :
      ∃ R, ∀ i, ((N k).cylinder.toEnd i).IsSliceTermAfter (N k).perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨c, -, h1, -⟩ := W.exists_hasIndices hN hP.isAdapted hQ
  obtain ⟨c', -, h1', -⟩ := W.exists_hasIndices hN hP'.isAdapted hQ
  rw [← he.index_eq hP hN hA hb hC hAx, ← he'.index_eq hP' hN hA hb hC hAx]
  refine congrArg Int.cast (Int.cast_injective (α := ℝ) ?_)
  rw [h1 hA hb hC hAx, h1' hA hb hC hAx, h1.eq_innerPart_add hN hP.isAdapted hδ,
    h1'.eq_innerPart_add hN hP'.isAdapted hδ]

theorem congr (he : W.HasParity P e) (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) : W.HasParity P' e := by
  obtain ⟨e', he'⟩ := exists_hasParity W hN hP'.isAdapted hP'.isStraight
  exact he.eq he' hP hP' hN ▸ he'

end FurtherProofs.Orbifold.QuaternionBundle.Ends.HasParity
