/-
Complex linear operators over the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SkewProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceLabels

/-!
# Complex linear limits exist

A one-form of length one on a closed three-manifold belongs to a self-dual two-form on the cylinder,
and the product with this two-form is a complex structure on the forms.  With a suitable term of
order zero the linearised equation of instantons over the cylinder is complex linear and an
isomorphism.

## Main definitions

* `FurtherProofs.InstantonKnot.pairProduct w`: the complex structure on the fibres.
* `FurtherProofs.InstantonKnot.SliceDatum.UnitForm.sections`: the one on the smooth pairs.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.toPairs_line`: operators over the cylinder as evolution
  operators.
* `FurtherProofs.InstantonKnot.SliceDatum.line_comp_jetStructure`: complex linear operators.
* `FurtherProofs.InstantonKnot.SliceDatum.isInvertible_line_const`: isomorphisms.
* The type `FurtherProofs.InstantonKnot.SliceDatum.ComplexTerm` is not empty.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace BoundedContinuousFunction Quaternion
open Set Filter Manifold MeasureTheory UniformSpace Module
open FurtherProofs.InstantonKnot.MetricBundle (pairJets)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {D : End ℝ (SmoothSection F)}
  {B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- The operator `d/dt + D` over the cylinder on smooth sections. -/
private theorem IsParallelSymbol.coeFn_evolution_const (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hB : ∀ v : SmoothSection F, B v = ((D - h.operator) v : SmoothSection F))
    (hD : ∀ {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u),
      F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u)
    (hu : HasCompactSupport u) : F.evolution β (.const ℝ B) J =ᵐ[T.cylinder.volume]
      fun p => F.cylinder.deriv 0 u p + D (hJ.isSmooth.path p.1) p.2 := by
  have h1 := hJ.isSmooth.cylinder_deriv_zero.add (hD hJ.isSmooth)
  have h2 := hJ.isSmooth.cylinder_deriv_zero.add (h.isSmooth_operator_path hJ.isSmooth)
  have h3 := (h1.sub h2).memLp 2 ((hJ.isSmooth.hasCompactSupport_deriv_add hu D).sub
    (hJ.isSmooth.hasCompactSupport_deriv_add hu h.operator))
  have h4 := MetricBundle.eq_sliceTerm (B := .const ℝ B) hJ.isSmooth hJ.fst_ae_eq (h1.sub h2)
    h3.coeFn_toLp fun t => (hB _).trans (congrArg _ (DFunLike.ext _ _ fun y =>
      (add_sub_add_left_eq_sub _ _ _).symm))
  filter_upwards [(h.isTimeOperator hs hcl).ae_eq hJ, h3.coeFn_toLp,
    Lp.coeFn_add (F.cylinder.diracOperator (cylinderSymbol β) 0 J) h3.toLp] with p h5 h6 h7
  have h8 : F.evolution β (.const ℝ B) J =
      F.cylinder.diracOperator (cylinderSymbol β) 0 J + h3.toLp := congrArg (_ + ·) h4.symm
  rw [h8, h7, Pi.add_apply, h5, h6]
  change F.cylinder.deriv 0 u p - -(h.operator (hJ.isSmooth.path p.1) p.2) +
    (F.cylinder.deriv 0 u p + D (hJ.isSmooth.path p.1) p.2 -
      (F.cylinder.deriv 0 u p + h.operator (hJ.isSmooth.path p.1) p.2)) = _
  abel

end Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

namespace SliceDatum

/-- The product with a one-form on the smooth pairs. -/
def UnitForm.sections (v : N.UnitForm) : End ℝ (SmoothSection N.bundle.imaginaryPairs) where
  toFun u := .mk _ (fun y => pairProduct (v.toFun y) (u y)) (by
    have h1 := N.bundle.isParallel_imaginaryPair.symm.isSmooth u.isSmooth.comp_snd
    have h2 := N.bundle.cylinder.isParallelPairing_imaginaryProduct.isSmooth
      (isBounded_fieldForm v.isSmooth).isSmooth h1
    exact (N.bundle.isParallel_imaginaryPair.isSmooth h2).slice 0)
  map_add' u w := DFunLike.ext _ _ fun y => map_add (pairProduct (v.toFun y)) (u y) (w y)
  map_smul' c u := DFunLike.ext _ _ fun y => map_smul (pairProduct (v.toFun y)) c (u y)

/-- The operators over the cylinder as evolution operators on pairs. -/
theorem toPairs_line (b : ℝ →ᵇ N.ZeroTerm) (J : N.bundle.cylinder.imaginaryForms.jets) :
    toPairs N.frame (N.line b J) = N.bundle.imaginaryPairs.evolution
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i)) b
        (N.bundle.toPairJets J) :=
  (evolution_toPairJets (fun _ => (toPairs N.frame).apply_symm_apply _) J).symm

variable (v : N.UnitForm) {D : End ℝ (SmoothSection N.bundle.imaginaryPairs)} {B : N.ZeroTerm}
  (hB : ∀ u : SmoothSection N.bundle.imaginaryPairs, B u =
    ((D - N.bundle.isParallelSymbol_imaginaryPairs.operator) u :
      SmoothSection N.bundle.imaginaryPairs))
  (hD : ∀ {u} (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u),
    N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => D (hu.path p.1) p.2)
include hB hD

/-- The operator over the cylinder on smooth forms. -/
private theorem coeFn_toPairs_line {J : N.bundle.cylinder.imaginaryForms.jets}
    {u : ℝ × N.Slice → ImaginaryForm 4} (hJ : N.bundle.cylinder.imaginaryForms.IsJet J.1 u)
    (hu : HasCompactSupport u)
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => imaginaryPair (u p)) :
    toPairs N.frame (N.line (.const ℝ B) J) =ᵐ[N.frame.cylinder.volume] fun p =>
      N.bundle.imaginaryPairs.cylinder.deriv 0 (fun p => imaginaryPair (u p)) p +
        D (hu'.path p.1) p.2 := by
  rw [toPairs_line]
  exact N.bundle.isParallelSymbol_imaginaryPairs.coeFn_evolution_const inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) hB hD
    (QuaternionBundle.isJet_toPairJets hJ) (hu.comp_left (map_zero imaginaryPair))

omit [I.Boundaryless] hB hD in
/-- The derivative of a product in the direction of the time. -/
private theorem UnitForm.deriv_pairProduct
    {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u)
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => pairProduct (v.toFun p.2) (u p))
    (p : ℝ × N.Slice) : N.bundle.imaginaryPairs.cylinder.deriv 0
      (fun p => pairProduct (v.toFun p.2) (u p)) p =
        pairProduct (v.toFun p.2) (N.bundle.imaginaryPairs.cylinder.deriv 0 u p) :=
  (MetricBundle.hasDerivAt_cylinder (hu'.isDiffAt p)).unique
    ((pairProduct (v.toFun p.2)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
      (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt p)))

omit hB hD in
/-- The complex structure on square integrable pairs. -/
private theorem UnitForm.coeFn_toPairs_lpStructure
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    toPairs N.frame (v.lpStructure f) =ᵐ[N.frame.cylinder.volume] fun p =>
      -pairProduct (v.toFun p.2) (toPairs N.frame f p) := by
  have hb := isBounded_fieldForm v.isSmooth
  filter_upwards [coeFn_toPairs f, coeFn_toPairs (v.lpStructure f),
    coeFn_fieldMulL (hb.memLp imaginaryProduct) f,
    Lp.coeFn_neg (fieldMulL _ _ (hb.memLp imaginaryProduct) f)] with p h1 h2 h3 h4
  rw [h1, h2, pairProduct_imaginaryPair, ← map_neg]
  exact congrArg imaginaryPair (h4.trans (congrArg Neg.neg h3))

omit hB hD in
/-- The operator `d/dt + D` commutes with the product. -/
private theorem UnitForm.deriv_add_pairProduct (hDv : ∀ u, D (v.sections u) = v.sections (D u))
    {u : ℝ × N.Slice → ImaginaryForm 4}
    (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => imaginaryPair (u p))
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth fun p =>
      imaginaryPair (imaginaryProduct (fieldForm (v.toFun p.2)) (u p))) (p : ℝ × N.Slice) :
    N.bundle.imaginaryPairs.cylinder.deriv 0
        (fun p => imaginaryPair (imaginaryProduct (fieldForm (v.toFun p.2)) (u p))) p +
          D (hu'.path p.1) p.2 =
      pairProduct (v.toFun p.2) (N.bundle.imaginaryPairs.cylinder.deriv 0
        (fun p => imaginaryPair (u p)) p + D (hu.path p.1) p.2) := by
  have e (p : ℝ × N.Slice) : imaginaryPair (imaginaryProduct (fieldForm (v.toFun p.2)) (u p)) =
      pairProduct (v.toFun p.2) (imaginaryPair (u p)) := (pairProduct_imaginaryPair _ _).symm
  have e1 : hu'.path p.1 = v.sections (hu.path p.1) := DFunLike.ext _ _ fun y => e (p.1, y)
  have e2 := v.deriv_pairProduct hu ((funext e) ▸ hu') p
  rw [← funext e] at e2
  rw [e1, hDv, e2, map_add]
  rfl

/-- The operator commutes with the product on smooth forms. -/
private theorem line_pairJets (hDv : ∀ u, D (v.sections u) = v.sections (D u))
    {J : N.bundle.cylinder.imaginaryForms.jets} {u : ℝ × N.Slice → ImaginaryForm 4}
    (hJ : N.bundle.cylinder.imaginaryForms.IsJet J.1 u) (hu : HasCompactSupport u) :
    toPairs N.frame (N.line (.const ℝ B) (pairJets
      N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm v.isSmooth) J))
        =ᵐ[N.frame.cylinder.volume] fun p =>
          pairProduct (v.toFun p.2) (toPairs N.frame (N.line (.const ℝ B) J) p) := by
  have hb := isBounded_fieldForm v.isSmooth
  have hu1 : N.bundle.imaginaryPairs.cylinder.IsSmooth fun p => imaginaryPair (u p) :=
    N.bundle.isParallel_imaginaryPair.isSmooth hJ.isSmooth
  have hJ' : N.bundle.cylinder.imaginaryForms.IsJet (pairJets
      N.bundle.cylinder.isParallelPairing_imaginaryProduct hb J).1 fun p =>
        imaginaryProduct (fieldForm (v.toFun p.2)) (u p) :=
    hJ.pairJet N.bundle.cylinder.isParallelPairing_imaginaryProduct hb
  have hu2 : N.bundle.imaginaryPairs.cylinder.IsSmooth fun p =>
      imaginaryPair (imaginaryProduct (fieldForm (v.toFun p.2)) (u p)) :=
    N.bundle.isParallel_imaginaryPair.isSmooth hJ'.isSmooth
  have hu3 : HasCompactSupport fun p => imaginaryProduct (fieldForm (v.toFun p.2)) (u p) :=
    hu.mono (Function.support_subset_iff'.2 fun p hp => by
      rw [Function.notMem_support.1 hp, map_zero])
  filter_upwards [coeFn_toPairs_line hB hD hJ hu hu1, coeFn_toPairs_line hB hD hJ' hu3 hu2]
    with p h1 h2
  exact h2.trans ((v.deriv_add_pairProduct hDv hu1 hu2 p).trans
    (congrArg (pairProduct (v.toFun p.2)) h1.symm))

private theorem line_jetStructure (hDv : ∀ u, D (v.sections u) = v.sections (D u))
    {J : N.bundle.cylinder.imaginaryForms.jets} {u : ℝ × N.Slice → ImaginaryForm 4}
    (hJ : N.bundle.cylinder.imaginaryForms.IsJet J.1 u) (hu : HasCompactSupport u) :
    toPairs N.frame (N.line (.const ℝ B) (v.jetStructure J)) =
      toPairs N.frame (v.lpStructure (N.line (.const ℝ B) J)) := by
  have h1 : toPairs N.frame (N.line (.const ℝ B) (v.jetStructure J)) =
      -toPairs N.frame (N.line (.const ℝ B) (pairJets
        N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm v.isSmooth) J)) :=
    (congrArg (toPairs N.frame) (map_neg (N.line (.const ℝ B)) _)).trans (map_neg _ _)
  rw [h1]
  refine Lp.ext ?_
  filter_upwards [line_pairJets v hB hD hDv hJ hu, Lp.coeFn_neg (toPairs N.frame
    (N.line (.const ℝ B) (pairJets N.bundle.cylinder.isParallelPairing_imaginaryProduct
      (isBounded_fieldForm v.isSmooth) J))),
    v.coeFn_toPairs_lpStructure (N.line (.const ℝ B) J)] with p h2 h3 h4
  exact h3.trans ((congrArg Neg.neg h2).trans h4.symm)

/-- **Complex linear terms give complex linear operators** over the cylinder. -/
theorem line_comp_jetStructure (hDv : ∀ u, D (v.sections u) = v.sections (D u)) :
    N.line (.const ℝ B) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ B) := by
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction
    (P := fun J => (N.line (.const ℝ B) ∘L v.jetStructure) J =
      (v.lpStructure ∘L N.line (.const ℝ B)) J)
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    (fun J u hu hJ => (toPairs N.frame).injective (line_jetStructure v hB hD hDv hJ hu)) J

omit hB hD in
private theorem isInvertible_line {b : ℝ →ᵇ N.ZeroTerm} (hb : (N.bundle.imaginaryPairs.evolution
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i))
        b).IsInvertible) : (N.line b).IsInvertible := by
  have h1 : N.line b = ((toPairs N.frame).symm : _ →L[ℝ] _) ∘L N.bundle.imaginaryPairs.evolution
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i)) b ∘L
        (N.bundle.toPairJets : _ →L[ℝ] _) := ContinuousLinearMap.ext fun J =>
    ((toPairs N.frame).symm_apply_apply _).symm.trans
      (congrArg (toPairs N.frame).symm (toPairs_line b J))
  rw [h1]
  exact .comp ⟨_, rfl⟩ (.comp hb ⟨_, rfl⟩)

omit hB hD in
/-- The complex linear part of the Hessian at the reference connection. -/
private theorem exists_complexHessian :
    ∃ (D : End ℝ (SmoothSection N.bundle.imaginaryPairs)) (B : N.ZeroTerm),
      (∀ u : SmoothSection N.bundle.imaginaryPairs, B u =
        ((D - N.bundle.isParallelSymbol_imaginaryPairs.operator) u :
          SmoothSection N.bundle.imaginaryPairs)) ∧
      (∀ u, D (v.sections u) = v.sections (D u)) ∧ ∃ c > 0, IsSliceOperator D D c ∧
        IsHyperbolic N.bundle.isParallelSymbol_imaginaryPairs.operator B c :=
  N.bundle.isParallelSymbol_imaginaryPairs.exists_complexTerm inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) (K := v.sections)
    (Y := fun y => pairProduct (v.toFun y)) (fun _ _ => rfl)
    (fun y => pairProduct_pairProduct (v.norm_eq_one y)) (fun _ => inner_pairProduct _)
    fun i _ => pairProduct_hessianSymbol _ i

omit hB hD in
/-- Terms with which the Hessian is bounded below on paths give isomorphisms. -/
theorem isInvertible_line_const {c : ℝ} (hc : 0 < c)
    (h : IsHyperbolic N.bundle.isParallelSymbol_imaginaryPairs.operator B c) :
    (N.line (.const ℝ B)).IsInvertible := by
  rcases isEmpty_or_nonempty N.Slice with h0 | h0
  · have h1 : Subsingleton (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
      ⟨fun f g => Lp.ext (.of_forall fun p => isEmptyElim p)⟩
    have h2 : Subsingleton N.bundle.cylinder.imaginaryForms.jets :=
      N.bundle.cylinder.imaginaryForms.injective_jetValue.subsingleton
    rw [Subsingleton.elim (N.line (.const ℝ B)) 0]
    exact ContinuousLinearMap.isInvertible_zero_iff.2 ⟨h2, h1⟩
  · exact isInvertible_line (N.bundle.isParallelSymbol_imaginaryPairs.isInvertible_evolution
      inner_pairSymbol (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) hc h)

omit hB hD in
/-- **Complex linear limits** exist. -/
instance : Nonempty (ComplexTerm v) :=
  let ⟨_, _, hB, hDv, _, hc, hD, hD'⟩ := exists_complexHessian v
  ⟨⟨_, isInvertible_line_const hc hD', line_comp_jetStructure v hB hD.isSmooth hDv⟩⟩

end SliceDatum

end FurtherProofs.InstantonKnot
