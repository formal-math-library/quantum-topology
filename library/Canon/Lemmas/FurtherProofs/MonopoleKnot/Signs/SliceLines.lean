/-
Operators over the cylinder over a slice and their complex structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection

/-!
# Operators over the cylinder over a slice

Terms of order zero over a slice which depend on the time give operators over its cylinder.  The
extended Hessian of a pair on the slice has such a term.  Triples over the slice have a complex
structure, and fields over the cylinder are paths of triples.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.line`: the operators over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.limitTerm`: the part of order zero of the extended
  Hessian.
* `FurtherProofs.MonopoleKnot.SliceDatum.pairJets`,
  `FurtherProofs.MonopoleKnot.SliceDatum.pairLp`: fields over the cylinder as paths of triples.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isComplexField`: the complex structure of triples.
* `FurtherProofs.MonopoleKnot.SliceDatum.evolution_pairJets`: they are evolution operators.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The complex structure of the values of triples. -/
def slicePairI : SlicePair →L[ℝ] SlicePair :=
  (prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]).symm ∘L
    (formI ℝ).toContinuousLinearMap.prodMap (phase Complex.I).toContinuousLinearMap ∘L
      prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]

theorem slicePairI_apply (p : SlicePair) :
    slicePairI p = toLp 2 (formI ℝ p.fst, phase Complex.I p.snd) := rfl

theorem slicePairI_slicePairI (p : SlicePair) : slicePairI (slicePairI p) = -p := by
  refine ofLp_injective 2 (Prod.ext (formI_formI p.fst) ?_)
  show phase Complex.I (phase Complex.I p.snd) = -p.snd
  rw [← phase_mul, Complex.I_mul_I, map_neg, LinearMap.neg_apply, phase_one]

/-- The symbol on forms and spinors. -/
theorem slicePairSymbol_apply (i : Fin 3) (p : SlicePair) :
    slicePairSymbol i p = toLp 2 (hessianMap i p.fst, cliffordSymbol i.succ p.snd) :=
  ofLp_injective 2 (Prod.ext ((congrArg (consForm 3 ℝ).symm (valueSymbol_succ i p.fst)).trans
    ((consForm 3 ℝ).symm_apply_apply _)) rfl)

theorem cylinderSymbol_slicePairSymbol (i : Fin 4) (p : PairSpace) :
    slicePair (pairSymbol i p) = cylinderSymbol slicePairSymbol i (slicePair p) :=
  Fin.cases (congrArg slicePair (pairSymbol_zero p)) (fun i => (slicePairSymbol_slicePair i p).symm)
    i

namespace SliceDatum

variable (N : SliceDatum)

/-- Terms of order zero over the slice. -/
abbrev ZeroTerm : Type :=
  Completion (SmoothSection N.pairs) →L[ℝ] Completion (SmoothSection N.pairs)

/-- The operator over the cylinder with the slice terms `b`. -/
def line (b : ℝ →ᵇ N.ZeroTerm) :
    N.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume :=
  MetricBundle.lineOperator (Ψ := N.metric.cylinderEnd 1 (by norm_num)) N.pairs N.spinc.pairs
    pairSymbol slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv b

variable {N} in
/-- The complex structure of extended variations. -/
theorem toSection_extendedI (w : Extended N.Slice) (y : N.Slice) :
    N.toSection (extendedI N.isLocalFrameOn N.field w) y = slicePairI (N.toSection w y) := by
  refine ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))) ?_)
  · match i with
    | 0 =>
      show -2 * w.1 y / 2 = -w.1 y
      ring
    | 1 => rfl
    | 2 => exact neg_div _ _
  · exact (phase_toSpinor N.isLocalFrameOn N.contMDiff_field N.field_ne_zero _).symm

/-- The complex structure of the sections over the slice. -/
theorem isComplexField : IsComplexField N.pairs slicePairSymbol fun _ => slicePairI where
  isSmooth {u} hu := by
    obtain ⟨v, hv⟩ := N.sectionEquiv.surjective (.mk N.pairs u hu)
    have h1 : N.toSection (extendedSection.symm ⇑v) = u := congrArg DFunLike.coe hv
    have h2 := isSmoothExtended_symm v.contMDiff
    set w := extendedSection.symm ⇑v
    have h3 : IsSmoothExtended (extendedI N.isLocalFrameOn N.field w) := by
      have h4 (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => w.2.1 y i :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contMDiff.comp h2.2.1
      refine ⟨(h4 0).div_const 2, contMDiff_pi_space.2 fun i => ?_, contMDiff_spinorSMul
        (SeibergWitten.contMDiff_direction _ _ N.contMDiff_field N.field_ne_zero) contMDiff_const
          h2.2.2⟩
      match i with
      | 0 => exact contMDiff_const.mul h2.1
      | 1 => exact h4 2
      | 2 => exact (h4 1).neg
    refine (funext fun y => ?_ : _ = fun y => slicePairI (u y)) ▸ N.isSmooth_toSection h3
    rw [toSection_extendedI, h1]
  apply_apply _ := slicePairI_slicePairI
  norm_apply _ p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 p, WithLp.prod_norm_sq_eq_of_L2 (slicePairI p)]
    refine congrArg₂ (fun a b => a ^ 2 + b ^ 2) ((formI ℝ).norm_map _)
      ((norm_phase Complex.I p.snd).trans ?_)
    rw [Complex.norm_I, mul_one]
  symbol_apply i _ p := by
    rw [slicePairSymbol_apply, slicePairSymbol_apply]
    refine ofLp_injective 2 (Prod.ext (formI_hessianMap i p.fst) ?_)
    exact (mul_assoc _ _ _)

/-- The part of order zero exists. -/
theorem exists_term {x : MonopoleFloer.Field N.Slice} (hx : IsSmoothField x) :
    ∃ B : N.ZeroTerm, ∀ v : SmoothSection N.pairs, B v =
      ((N.hessian hx v - N.isParallelSymbol_slicePairSymbol.operator v : SmoothSection N.pairs) :
        Completion (SmoothSection N.pairs)) :=
  have ⟨_, h⟩ := exists_isExtension_hessian hx
  h.exists_term N.isParallelSymbol_slicePairSymbol

/-- The part of order zero of the extended Hessian. -/
def limitTerm {x : MonopoleFloer.Field N.Slice} (hx : IsSmoothField x) : N.ZeroTerm :=
  (N.exists_term hx).choose

theorem limitTerm_coe {x : MonopoleFloer.Field N.Slice} (hx : IsSmoothField x)
    (v : SmoothSection N.pairs) : N.limitTerm hx v =
      ((N.hessian hx v - N.isParallelSymbol_slicePairSymbol.operator v : SmoothSection N.pairs) :
        Completion (SmoothSection N.pairs)) :=
  (N.exists_term hx).choose_spec v

/-- The operator over the slice with the term `β` is complex linear. -/
abbrev IsComplexTerm (β : N.ZeroTerm) : Prop :=
  N.isComplexField.IsLinearTerm N.isParallelSymbol_slicePairSymbol β

/-- The terms whose operators over the slice are complex linear and invertible over the cylinder. -/
abbrev ComplexTerm : Type :=
  {β : N.ZeroTerm // N.IsComplexTerm β ∧ (N.line (.const ℝ β)).IsInvertible}

private theorem exists_pairJets : ∃ Φ : N.spinc.pairs.jets ≃L[ℝ] N.pairs.cylinder.jets,
    (∀ K u, N.spinc.pairs.IsJet K.1 u →
      N.pairs.cylinder.IsJet (Φ K).1 fun p => slicePair (u p)) ∧
    (∀ K, N.pairs.cylinder.jetValue (Φ K) = slicePair.toContinuousLinearEquiv.compLpL
      N.metric.cylinder.volume 2 (N.spinc.pairs.jetValue K)) ∧
    ∀ b K, N.pairs.evolution slicePairSymbol b (Φ K) = slicePair.toContinuousLinearEquiv.compLpL
      N.metric.cylinder.volume 2 (N.line b K) := by
  have h := MetricBundle.exists_evolution_eq (Ψ := N.metric.cylinderEnd 1 (by norm_num))
    (F := N.pairs) (F' := N.spinc.pairs) (γ := pairSymbol) (β := slicePairSymbol)
    (ρ := slicePair.toContinuousLinearEquiv) (σ := slicePair.toContinuousLinearEquiv)
    N.isParallel_slicePair N.isParallel_slicePair.symm cylinderSymbol_slicePairSymbol
  exact h

/-- Fields over the cylinder as paths of triples. -/
def pairJets : N.spinc.pairs.jets ≃L[ℝ] N.pairs.cylinder.jets := N.exists_pairJets.choose

/-- The values of fields over the cylinder as those of paths of triples. -/
def pairLp :
    Lp PairSpace 2 N.metric.cylinder.volume ≃L[ℝ] Lp SlicePair 2 N.metric.cylinder.volume :=
  slicePair.toContinuousLinearEquiv.compLpL N.metric.cylinder.volume 2

variable {N}

theorem isJet_pairJets {K : N.spinc.pairs.jets} {u : ℝ × N.Slice → PairSpace}
    (hu : N.spinc.pairs.IsJet K.1 u) :
    N.pairs.cylinder.IsJet (N.pairJets K).1 fun p => slicePair (u p) :=
  N.exists_pairJets.choose_spec.1 K u hu

theorem jetValue_pairJets (K : N.spinc.pairs.jets) :
    N.pairs.cylinder.jetValue (N.pairJets K) = N.pairLp (N.spinc.pairs.jetValue K) :=
  N.exists_pairJets.choose_spec.2.1 K

/-- The operators over the cylinder are evolution operators. -/
theorem evolution_pairJets (b : ℝ →ᵇ N.ZeroTerm) (K : N.spinc.pairs.jets) :
    N.pairs.evolution slicePairSymbol b (N.pairJets K) = N.pairLp (N.line b K) :=
  N.exists_pairJets.choose_spec.2.2 b K

theorem isInvertible_line_iff (b : ℝ →ᵇ N.ZeroTerm) :
    (N.line b).IsInvertible ↔ (N.pairs.evolution slicePairSymbol b).IsInvertible := by
  have h : N.pairs.evolution slicePairSymbol b ∘L N.pairJets.toContinuousLinearMap =
      N.pairLp.toContinuousLinearMap ∘L N.line b :=
    ContinuousLinearMap.ext fun K => evolution_pairJets b K
  rw [← ContinuousLinearMap.isInvertible_comp_equiv (e := N.pairJets), h,
    ContinuousLinearMap.isInvertible_equiv_comp]

end SliceDatum

end FurtherProofs.MonopoleKnot
