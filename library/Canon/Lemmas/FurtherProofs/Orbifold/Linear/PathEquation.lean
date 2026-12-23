/-
The linearised equation along a path of connections as an evolution equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ParallelMap

/-!
# The linearised equation along a path of connections

Let `a(t)` be a path of connections over a closed three-dimensional orbifold `N`.  The linearised
equation at the connection `a` over the cylinder `ℝ × N` is an evolution equation: one-forms over
the cylinder are paths of pairs of a function and a one-form, and on these the equation is
`d/dt + H(t)` with the extended Hessians `H(t)` of the perturbed function at `a(t)`.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.evolution F β B`: the operator `d/dt + D + B(t)`.
* `FurtherProofs.Orbifold.toPairs T`: square integrable forms over the cylinder as pairs.
* `FurtherProofs.Orbifold.QuaternionBundle.toPairJets F`: forms of class `L²_1` as pairs.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.toPairs_sliceDeriv`: the linearised equation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open scoped BoundedContinuousFunction
open Set Manifold MeasureTheory Module UniformSpace Filter
open FurtherProofs.InstantonKnot
  (ImaginaryForm consForm consForm_hessianBracket cylinderSymbol headForm hessianBracket
  hessianSymbol imaginary imaginaryBracket imaginaryPair imaginaryPair_imaginarySymbol
  imaginaryPart imaginarySymbol imaginarySymbol_zero pairsIn timeSlice toForm
  toForm_imaginaryBracket toForm_imaginaryPart valuesIn)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}

/-- A parallel map carries operators with corresponding symbols to each other. -/
theorem IsParallel.compLpL_diracOperator {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {F : MetricBundle T V} {F' : MetricBundle T V'} {ρ : V →L[ℝ] V'} (hρ : IsParallel F F' ρ)
    {γ : Fin n → V →L[ℝ] W} {γ' : Fin n → V' →L[ℝ] W'} {σ : W →L[ℝ] W'}
    (h : ∀ i p, σ (γ i p) = γ' i (ρ p)) {Φ : F.jets →L[ℝ] F'.jets}
    (hΦ : ∀ (J : F.jets) (u : M → V), F.IsJet J.1 u → F'.IsJet (Φ J).1 fun x => ρ (u x))
    (J : F.jets) : σ.compLpL 2 T.volume (F.diracOperator γ 0 J) = F'.diracOperator γ' 0 (Φ J) := by
  refine MetricBundle.jets_induction (P := fun J => σ.compLpL 2 T.volume (F.diracOperator γ 0 J) =
    F'.diracOperator γ' 0 (Φ J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J u _ hJ => Lp.ext ?_) J
  filter_upwards [σ.coeFn_compLpL (F.diracOperator γ 0 J), hJ.coeFn_diracOperator γ,
    (hΦ J u hJ).coeFn_diracOperator γ'] with x h1 h2 h3
  rw [h1, h2, h3, map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i _).trans
    (congrArg (γ' i) (hρ.deriv (hJ.isSmooth.isDiffAt x) i).symm)

/-- Continuous linear maps which agree on smooth sections. -/
theorem MetricBundle.jets_ext {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L L' : F.jets →L[ℝ] G} (h : ∀ (J : F.jets) (u : M → V), F.IsJet J.1 u → L J = L' J) :
    L = L' :=
  ContinuousLinearMap.ext fun J => jets_induction (P := fun J => L J = L' J)
    (isClosed_eq L.continuous L'.continuous) (fun J u _ hJ => h J u hJ) J

variable [I.Boundaryless] [T2Space M]

/-- The part of order zero of the linearised equation. -/
theorem Perturbation.toForm_zeroOrder {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {P : Perturbation F} {A : M → FormSpace} (hA : F.IsConnection A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume)
    {J : F.imaginaryForms.jets} {v : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 v) :
    ∀ᵐ x ∂T.volume, toForm ((fieldMulL T.volume _ hm + P.valueDeriv hA hC)
      (F.imaginaryForms.jetValue J) x) =
        formBracket (A x) (toForm (v x)) + P.deriv A (fun y => toForm (v y)) x := by
  have h0 : F.imaginaryForms.jetValue J =ᵐ[T.volume] v := hJ.fst_ae_eq
  filter_upwards [Lp.coeFn_add (fieldMulL T.volume _ hm (F.imaginaryForms.jetValue J))
    (P.valueDeriv hA hC (F.imaginaryForms.jetValue J)),
    coeFn_fieldMulL hm (F.imaginaryForms.jetValue J), P.toForm_valueDeriv hA hC hJ, h0]
    with x h2 h3 h4 h5
  rw [add_apply, h2, Pi.add_apply, map_add, h3, h4, h5,
    toForm_imaginaryBracket, toForm_imaginaryPart (hA.2 x)]

/-- The principal part and the part of order zero of the linearised equation. -/
theorem Perturbation.exists_sliceDeriv_apply {T : MetricFrame I M 4} {F : QuaternionBundle T}
    (P : Perturbation F) {A : M → FormSpace} (hA : F.IsConnection A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    ∃ hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume, ∀ J,
      P.sliceDeriv hA hb hC 0 J = F.imaginaryForms.diracOperator imaginarySymbol 0 J +
        (fieldMulL T.volume _ hm + P.valueDeriv hA hC) (F.imaginaryForms.jetValue J) := by
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hb
  exact ⟨hm, fun J => (DFunLike.congr_fun e J).trans (MetricBundle.diracOperator_eq_add J)⟩

end Bundle

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

namespace MetricBundle

variable (F β B) in
/-- The operator `d/dt + D + B(t)` over the cylinder for an operator `D` with the symbol `β`. -/
def evolution : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume :=
  F.cylinder.diracOperator (cylinderSymbol β) 0 + F.sliceTerm B ∘L F.cylinder.jetValue

/-- The operators `B(t)` on smooth sections. -/
theorem eq_sliceTerm {f g : Lp V 2 T.cylinder.volume} {u w : ℝ × N → V}
    (hu : F.cylinder.IsSmooth u) (hf : f =ᵐ[T.cylinder.volume] u) (hw : F.cylinder.IsSmooth w)
    (hg : g =ᵐ[T.cylinder.volume] w)
    (h : ∀ t, B t (hu.path t : Completion (SmoothSection F)) = hw.path t) :
    g = F.sliceTerm B f := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [hw.coeFn_sliceEquiv hg, coeFn_sliceEquiv_sliceTerm B f, hu.coeFn_sliceEquiv hf]
    with t h1 h2 h3
  rw [h1, h2, h3, h]

end MetricBundle

end Slice

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  (T : MetricFrame I N 3)

/-- Square integrable forms over the cylinder as pairs of a function and a form on the slice. -/
def toPairs : Lp (ImaginaryForm 4) 2 T.cylinder.volume ≃L[ℝ]
    Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume :=
  imaginaryPair.toContinuousLinearEquiv.compLpL T.cylinder.volume 2

variable {T}

theorem coeFn_toPairs (f : Lp (ImaginaryForm 4) 2 T.cylinder.volume) :
    toPairs T f =ᵐ[T.cylinder.volume] fun p => imaginaryPair (f p) :=
  imaginaryPair.toContinuousLinearEquiv.coeFn_compLpL T.cylinder.volume 2 f

namespace QuaternionBundle

variable [I.Boundaryless] [T2Space N] (F : QuaternionBundle T)

private theorem exists_toPairJets :
    ∃ Φ : F.cylinder.imaginaryForms.jets ≃L[ℝ] F.imaginaryPairs.cylinder.jets,
      (∀ (J : F.cylinder.imaginaryForms.jets) (v : ℝ × N → ImaginaryForm 4),
        F.cylinder.imaginaryForms.IsJet J.1 v →
          F.imaginaryPairs.cylinder.IsJet (Φ J).1 fun p => imaginaryPair (v p)) ∧
      ∀ J, F.imaginaryPairs.cylinder.jetValue (Φ J) =
        toPairs T (F.cylinder.imaginaryForms.jetValue J) := by
  have h := MetricBundle.IsJetField.exists_jetEquiv (F := F.cylinder.imaginaryForms)
    (F' := F.imaginaryPairs.cylinder)
    (Y := fun _ => imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (Z := fun _ => imaginaryPair.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (IsParallel.isJetField F.isParallel_imaginaryPair)
    (IsParallel.isJetField (IsParallel.symm F.isParallel_imaginaryPair))
    (fun _ => imaginaryPair.symm_apply_apply) fun _ => imaginaryPair.apply_symm_apply
  exact h.elim fun Φ h1 => ⟨Φ, h1.2.2.1, fun J =>
    Lp.ext ((h1.2.2.2.2 J).trans (coeFn_toPairs _).symm)⟩

/-- Forms of class `L²_1` over the cylinder as pairs of a function and a form on the slice. -/
def toPairJets : F.cylinder.imaginaryForms.jets ≃L[ℝ] F.imaginaryPairs.cylinder.jets :=
  F.exists_toPairJets.choose

variable {F}

theorem isJet_toPairJets {J : F.cylinder.imaginaryForms.jets} {v : ℝ × N → ImaginaryForm 4}
    (h : F.cylinder.imaginaryForms.IsJet J.1 v) :
    F.imaginaryPairs.cylinder.IsJet (F.toPairJets J).1 fun p => imaginaryPair (v p) :=
  F.exists_toPairJets.choose_spec.1 J v h

theorem jetValue_toPairJets (J : F.cylinder.imaginaryForms.jets) :
    F.imaginaryPairs.cylinder.jetValue (F.toPairJets J) =
      toPairs T (F.cylinder.imaginaryForms.jetValue J) := F.exists_toPairJets.choose_spec.2 J

end QuaternionBundle

end Pairs

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (ha : F.IsConnectionPath a) {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
  (hAa : ∀ p, A p = liftForm (a p.1 p.2)) {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
  {hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C} (hφ1 : ∀ t, φ t = 1)

variable (S A) in
/-- The part of order zero of the linearised equation. -/
private def zeroPart (v : ℝ × N → ImaginaryForm 4) (p : ℝ × N) : ImaginaryForm 4 :=
  imaginaryBracket (imaginaryPart (A p)) (v p) + imaginaryPart (headForm 3 ℍ[ℝ]
    (S.deriv (timeSlice A p.1) (timeSlice (fun q => toForm (v q)) p.1) p.2))

include hA in
omit [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
private theorem toForm_zeroPart {v : ℝ × N → ImaginaryForm 4}
    (hv : F.cylinder.imaginaryForms.IsSmooth v) (p : ℝ × N) : toForm (zeroPart S A v p) =
      formBracket (A p) (toForm (v p)) + headForm 3 ℍ[ℝ]
        (S.deriv (timeSlice A p.1) (timeSlice (fun q => toForm (v q)) p.1) p.2) := by
  have h1 : ∀ i, (headForm 3 ℍ[ℝ]
      (S.deriv (timeSlice A p.1) (timeSlice (fun q => toForm (v q)) p.1) p.2) i).re = 0 := by
    have h2 := (QuaternionBundle.isConnection_toForm hv).isConnectionPath_timeSlice
    exact fun i => Fin.cases rfl (fun i => ((S.isConnectionPath_deriv
      hA.isConnectionPath_timeSlice h2).isConnection p.1).2 p.2 i) i
  rw [zeroPart, map_add, toForm_imaginaryBracket, toForm_imaginaryPart (hA.2 p),
    toForm_imaginaryPart h1]

omit [T2Space N] in
/-- The derivative of the perturbation. -/
private theorem deriv_perturbation (hφ1 : ∀ t, φ t = 1) (B : ℝ × N → FormSpace) (p : ℝ × N) :
    (S.perturbation φ hφ hφ').deriv A B p =
      headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice B p.1) p.2) :=
  (congrArg (· • _) (hφ1 p.1)).trans (one_smul ℝ _)

include hA hφ hφ' hφ1 in
omit [T2Space N] in
/-- The part of order zero is smooth. -/
private theorem isSmooth_zeroPart {v : ℝ × N → ImaginaryForm 4}
    (hv : F.cylinder.imaginaryForms.IsSmooth v) :
    F.cylinder.imaginaryValues.IsSmooth (zeroPart S A v) := by
  have h1 := QuaternionBundle.isConnection_toForm hv
  have h2 := (F.cylinder.isParallelPairing_formBracket.isSmooth hA.1 h1.1).add
    ((S.perturbation φ hφ hφ').isSmooth_deriv hA h1)
  have h3 : F.cylinder.values.IsSmooth fun p => toForm (zeroPart S A v p) := by
    simp only [toForm_zeroPart hA hv, ← deriv_perturbation (hφ := hφ) (hφ' := hφ') hφ1]
    exact h2
  exact (MetricBundle.isSmooth_restrict _).2 h3

include hA hAa in
omit [T2Space N] [SecondCountableTopology N] in
/-- The part of order zero on the slices. -/
private theorem imaginaryPair_zeroPart {v : ℝ × N → ImaginaryForm 4}
    (hv : F.cylinder.imaginaryForms.IsSmooth v)
    (hu : F.imaginaryPairs.cylinder.IsSmooth fun p => imaginaryPair (v p)) (h0 : F.forms.IsSmooth 0)
    (p : ℝ × N) : imaginaryPair (zeroPart S A v p) =
      (S.hessian (ha.isConnection p.1) - F.hessian h0) (hu.path p.1) p.2 := by
  have h1 : ((S.hessian (ha.isConnection p.1) - F.hessian h0) (hu.path p.1) p.2).1 =
      (F.hessian (ha.isConnection p.1).1 (hu.path p.1) p.2).1 + WithLp.toLp 2 (0,
        S.deriv (a p.1) (fun y => (imaginaryPair (v (p.1, y))).1.snd) p.2) -
          (F.hessian h0 (hu.path p.1) p.2).1 := rfl
  have h2 : timeSlice A p.1 = a p.1 := funext fun y => PiLp.ext fun i =>
    congrArg (fun b : FormSpace => b i.succ) (hAa (p.1, y))
  have h3 : (imaginaryPair (zeroPart S A v p)).1 =
      hessianBracket (a p.1 p.2) (imaginaryPair (v p)).1 + WithLp.toLp 2 (0,
        S.deriv (a p.1) (fun y => (imaginaryPair (v (p.1, y))).1.snd) p.2) := by
    have h4 (w : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair w).1 = toForm w :=
      (consForm 3 ℍ[ℝ]).apply_symm_apply _
    refine (consForm 3 ℍ[ℝ]).injective ?_
    rw [map_add, consForm_hessianBracket, h4, h4, toForm_zeroPart hA hv, h2, hAa]
    rfl
  refine Subtype.ext (h3.trans (Eq.trans ?_ h1.symm))
  rw [QuaternionBundle.coe_hessian, QuaternionBundle.coe_hessian]
  have h4 : hessianBracket ((0 : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) p.2)
      (hu.path p.1 p.2).1 = 0 := by
    rw [Pi.zero_apply, map_zero, LinearMap.zero_apply]
  rw [h4, add_zero, add_assoc, add_sub_cancel_left]
  rfl

variable (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
  {B : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
    Completion (SmoothSection F.imaginaryPairs)} {h0 : F.forms.IsSmooth 0}
  (hB : ∀ t (u : SmoothSection F.imaginaryPairs), B t (u : Completion _) =
    ((S.hessian (ha.isConnection t) - F.hessian h0) u : SmoothSection F.imaginaryPairs))

include hB hA hAa hφ1 in
private theorem toPairs_zeroOrder_of_isJet {J : F.cylinder.imaginaryForms.jets}
    {v : ℝ × N → ImaginaryForm 4} (hJ : F.cylinder.imaginaryForms.IsJet J.1 v)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.cylinder.volume) :
    toPairs T ((fieldMulL T.cylinder.volume _ hm + (S.perturbation φ hφ hφ').valueDeriv hA hC)
      (F.cylinder.imaginaryForms.jetValue J)) =
        F.imaginaryPairs.sliceTerm B (F.imaginaryPairs.cylinder.jetValue (F.toPairJets J)) := by
  have hv := hJ.isSmooth
  have hu := QuaternionBundle.isJet_toPairJets hJ
  have hw : F.imaginaryPairs.cylinder.IsSmooth fun p => imaginaryPair (zeroPart S A v p) :=
    F.isParallel_imaginaryPair_values.isSmooth
      (isSmooth_zeroPart (hφ := hφ) (hφ' := hφ') hA hφ1 hv)
  refine MetricBundle.eq_sliceTerm hu.isSmooth hu.fst_ae_eq hw ?_ fun t => ?_
  · have h1 := Perturbation.toForm_zeroOrder (P := S.perturbation φ hφ hφ') hA hC hm hJ
    refine (coeFn_toPairs _).trans ?_
    filter_upwards [h1] with p h2
    refine congrArg imaginaryPair (toForm.injective (h2.trans ?_))
    rw [toForm_zeroPart hA hv, deriv_perturbation hφ1]
  · rw [hB]
    exact congrArg _ (DFunLike.ext _ _ fun y =>
      (imaginaryPair_zeroPart ha hA hAa hv hu.isSmooth h0 (t, y)).symm)

omit [CompactSpace N] in
/-- The principal part of the linearised equation. -/
private theorem toPairs_diracOperator (J : F.cylinder.imaginaryForms.jets) :
    toPairs T (F.cylinder.imaginaryForms.diracOperator imaginarySymbol 0 J) =
      F.imaginaryPairs.cylinder.diracOperator (cylinderSymbol fun i =>
        (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) 0
          (F.toPairJets J) :=
  IsParallel.compLpL_diracOperator (T := T.cylinder) (F := F.cylinder.imaginaryForms)
    (F' := F.imaginaryPairs.cylinder)
    (ρ := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (σ := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (γ := imaginarySymbol)
    (γ' := cylinderSymbol fun i =>
        (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
    (Φ := F.toPairJets.toContinuousLinearMap)
    F.isParallel_imaginaryPair (fun i p => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact congrArg imaginaryPair (imaginarySymbol_zero p)
      · exact imaginaryPair_imaginarySymbol i p) (fun _ _ => QuaternionBundle.isJet_toPairJets)
        J

/-- Operators of order zero which agree on smooth sections. -/
private theorem toPairs_eq_of_isJet {b : Lp (ImaginaryForm 4) 2 T.cylinder.volume →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (h : ∀ (J : F.cylinder.imaginaryForms.jets) (v : ℝ × N → ImaginaryForm 4),
      F.cylinder.imaginaryForms.IsJet J.1 v →
        toPairs T (b (F.cylinder.imaginaryForms.jetValue J)) =
          F.imaginaryPairs.sliceTerm B (F.imaginaryPairs.cylinder.jetValue (F.toPairJets J)))
    (J : F.cylinder.imaginaryForms.jets) : toPairs T (b (F.cylinder.imaginaryForms.jetValue J)) =
      F.imaginaryPairs.sliceTerm B (F.imaginaryPairs.cylinder.jetValue (F.toPairJets J)) := by
  let L₁ : F.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume :=
      (toPairs T).toContinuousLinearMap ∘L b ∘L F.cylinder.imaginaryForms.jetValue
  let L₂ : F.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume :=
      F.imaginaryPairs.sliceTerm B ∘L F.imaginaryPairs.cylinder.jetValue ∘L
        F.toPairJets.toContinuousLinearMap
  have h1 := MetricBundle.jets_ext (F := F.cylinder.imaginaryForms)
    (G := Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 T.cylinder.volume) (L := L₁) (L' := L₂)
  exact DFunLike.congr_fun (h1 h) J

include hB hA hAa hφ1 in
/-- **The linearised equation along a path of connections** is an evolution equation. -/
theorem SliceTerm.toPairs_sliceDeriv (J : F.cylinder.imaginaryForms.jets) :
    toPairs T ((S.perturbation φ hφ hφ').sliceDeriv hA hb hC 0 J) =
      F.imaginaryPairs.evolution (fun i => (hessianSymbol ℍ[ℝ] i).restrict
        (hessianSymbol_mem i)) B (F.toPairJets J) :=
  ((S.perturbation φ hφ hφ').exists_sliceDeriv_apply hA hC hb).elim fun _ e =>
    (congrArg (toPairs T) (e J)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·)
      (toPairs_diracOperator J) (toPairs_eq_of_isJet (fun _ _ hJ =>
        toPairs_zeroOrder_of_isJet ha hA hAa hφ1 hC hB hJ _) J)))

end Path

end FurtherProofs.Orbifold
