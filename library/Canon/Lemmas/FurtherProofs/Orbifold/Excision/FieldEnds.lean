/-
The index of operators with local terms over a manifold whose halves have infinite ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.CutDirac
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.Index
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutField

/-!
# Joined ends and operators with local terms

Some of the ends of two manifolds are joined in a neck.  Let operators of Dirac type with terms of
order zero over the result, over both halves and over the cylinders be the same where these
manifolds have parts in common.  The index over the result and those over the cylinders are together
the sum of the indices over the halves.

## Main result

* `FurtherProofs.Orbifold.LongNeck.HasEnds.index_diracOperator_add_sum`: the theorem.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set Manifold
open FurtherProofs.PropertyP (neckLeft)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck.HasEnds

/-- The derivatives of a cut-off vanish off the middle of the neck. -/
private theorem frameDeriv_neckLeft_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
        [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {h : M → ℝ}
    (hh : Continuous h) {r : ℝ} (hr : 0 < r) {y : M} (hy : r / 2 < |h y|) (i : Fin n) :
    T.frameDeriv i (fun y => neckLeft (h y / r)) y = 0 := by
  refine frameDeriv_neckLeft_comp (h := fun y => h y / r) (hh.div_const r) ?_ i
  rw [abs_div, abs_of_pos hr, lt_div_iff₀ hr]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {K : Type*} [Fintype K] {C : K → Type*}
  [∀ k, TopologicalSpace (C k)] [∀ k, OrbifoldSpace J (C k)] [∀ k, MeasurableSpace (C k)]
  [∀ k, BorelSpace (C k)] [∀ k, SigmaCompactSpace (C k)] [∀ k, T2Space (C k)] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {T₀ : ∀ k, MetricFrame J (C k) n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {h h' : ∀ k, C k → ℝ}
  {c : ∀ k, OpenPartialHomeomorph (C k) L} {c' : ∀ k, OpenPartialHomeomorph (C k) R} {σ : K → L → ℝ}
  {σ' : K → R → ℝ} {X : LongNeck T' s T'' s' T r} {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [CompleteSpace W] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {F₀ : ∀ k, MetricBundle (T₀ k) V} {γ : Fin n → V →L[ℝ] W} {β : M → V →L[ℝ] W} {β' : L → V →L[ℝ] W}
  {β'' : R → V →L[ℝ] W} {β₀ : ∀ k, C k → V →L[ℝ] W}

omit [Fintype K] [CompleteSpace W] [SigmaCompactSpace L] [∀ (k : K), SigmaCompactSpace (C k)] in
/-- The operators over a half and over a cylinder. -/
private theorem isCompactOperator_sub
    (e : IsEndFamily T' s T₀ h c σ r) (k : K) (hr : 0 < r) (hC : IsCompact {p | |h k p| ≤ r / 2})
    (hc : (F₀ k).IsIdentification F' (c k)) (hβ' : MemLp β' ∞ T'.volume)
    (hβ₀ : MemLp (β₀ k) ∞ (T₀ k).volume) (h3 : ∀ p ∈ (c k).source, β' (c k p) = β₀ k p) :
    IsCompactOperator (F'.diracOperator γ (fieldMulL T'.volume β' hβ') ∘L
      (e.isSharedCutoff k hr).symm.cutJets hc.symm - (e.isSharedCutoff k hr).symm.cutLp W ∘L
        (F₀ k).diracOperator γ (fieldMulL (T₀ k).volume (β₀ k) hβ₀)) := by
  have h5 : Continuous fun p => -h k p := ((e.isNeckTime_height k).contMDiff.continuous.sub
    continuous_const).congr fun p => sub_sub_cancel_left r (h k p)
  refine (e.isSharedCutoff k hr).symm.isCompactOperator_diracOperator_sub hc.symm hC
    (fun p hp i => ?_) isCompact_empty fun J w _ _ =>
      ((e.isSharedCutoff k hr).symm.cutLp_fieldMulL hβ₀ hβ' (fun x hx _ => ?_) _).symm
  · have h6 := frameDeriv_neckLeft_div (T := T₀ k) h5 hr
      ((not_le.1 hp).trans_eq (abs_neg _).symm) i
    simpa only [neg_div] using h6
  · have h6 := h3 _ ((c k).map_target hx)
    rwa [(c k).right_inv hx] at h6

omit [SigmaCompactSpace L] [SigmaCompactSpace R] [∀ (k : K), SigmaCompactSpace (C k)]
  [SigmaCompactSpace M] in
/-- **The indices** of operators with local terms over a manifold, over its halves, whose ends are
joined, and over the cylinders. -/
theorem index_diracOperator_add_sum (e : X.HasEnds T₀ h h' c c' σ σ')
    (hC : ∀ k, IsCompact {p | |h k p| ≤ r / 2}) (hl : F'.IsIdentification F X.left)
    (hr : F''.IsIdentification F X.right) (hc : ∀ k, (F₀ k).IsIdentification F' (c k))
    (hc' : ∀ k, (F₀ k).IsIdentification F'' (c' k)) (hβ : MemLp β ∞ T.volume)
    (hβ' : MemLp β' ∞ T'.volume) (hβ'' : MemLp β'' ∞ T''.volume)
    (hβ₀ : ∀ k, MemLp (β₀ k) ∞ (T₀ k).volume) (h1 : ∀ x ∈ X.left.source, β (X.left x) = β' x)
    (h2 : ∀ x ∈ X.right.source, β (X.right x) = β'' x)
    (h3 : ∀ k, ∀ p ∈ (c k).source, β' (c k p) = β₀ k p)
    (h4 : ∀ k, ∀ p ∈ (c' k).source, β'' (c' k p) = β₀ k p)
    (hD : IsFredholm (F.diracOperator γ (fieldMulL T.volume β hβ)))
    (hD' : IsFredholm (F'.diracOperator γ (fieldMulL T'.volume β' hβ')))
    (hD'' : IsFredholm (F''.diracOperator γ (fieldMulL T''.volume β'' hβ'')))
    (hD₀ : ∀ k, IsFredholm ((F₀ k).diracOperator γ (fieldMulL (T₀ k).volume (β₀ k) (hβ₀ k)))) :
    (F.diracOperator γ (fieldMulL T.volume β hβ)).toLinearMap.index +
        ∑ k, ((F₀ k).diracOperator γ
          (fieldMulL (T₀ k).volume (β₀ k) (hβ₀ k))).toLinearMap.index =
      (F'.diracOperator γ (fieldMulL T'.volume β' hβ')).toLinearMap.index +
        (F''.diracOperator γ (fieldMulL T''.volume β'' hβ'')).toLinearMap.index := by
  have hK := e.isCompact_neck (half_lt_self X.pos) hC
  refine e.index_add_sum_index hl hr hc hc' hD hD' hD'' hD₀ ?_ ?_ (fun k => ?_) fun k => ?_
  · exact X.isSharedCutoff.isCompactOperator_diracOperator_sub hl hK (fun y hy =>
      frameDeriv_neckLeft_div X.isNeckTime.contMDiff.continuous X.pos (not_le.1 hy)) isCompact_empty
        fun J w _ _ => (X.isSharedCutoff.cutLp_fieldMulL hβ hβ'
          (fun x hx _ => (h1 x hx).symm) _).symm
  · exact X.swap.isSharedCutoff.isCompactOperator_diracOperator_sub hr hK (fun y hy =>
      frameDeriv_neckLeft_div X.isNeckTime.contMDiff.continuous.neg X.pos
        ((not_le.1 hy).trans_eq (abs_neg _).symm)) isCompact_empty fun J w _ _ =>
          (X.swap.isSharedCutoff.cutLp_fieldMulL hβ hβ'' (fun x hx _ => (h2 x hx).symm) _).symm
  · exact isCompactOperator_sub e.left k X.pos (hC k) (hc k) hβ' (hβ₀ k) (h3 k)
  · exact isCompactOperator_sub e.right k X.pos (by simpa only [e.height_eq, abs_neg] using hC k)
      (hc' k) hβ'' (hβ₀ k) (h4 k)

end FurtherProofs.Orbifold.LongNeck.HasEnds
