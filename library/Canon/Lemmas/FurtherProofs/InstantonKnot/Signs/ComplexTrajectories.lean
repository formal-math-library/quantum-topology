/-
Complex framings of the official operators have the sign one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DeformedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns

/-!
# Complex framings along trajectories

The sign of a trajectory in the instanton complex is that of a transport from a complex framing of
the linearised equation, which is moved to a complex linear one.  With a small exponential weight
this equation is a complex linear operator over the cylinder, and a complex framing has the complex
sign one.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.UnitForm.isComplexField`: the complex structure of a
  one-form of length one on the pairs over the slice.
* `FurtherProofs.InstantonKnot.SliceDatum.hasSign_of_isComplexFraming`: complex framings of
  complex linear equations over the cylinder have the sign one.
* `FurtherProofs.InstantonKnot.FloerSlice.eventually_hasSign_of_isComplexFraming`: so do the
  complex framings of a trajectory for small weights.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace Module InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_comm)
open FurtherProofs.InstantonKnot.MetricBundle (pairJets coeFn_jetValue_pairJets jetValue_pairJets)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- The same operators. -/
private theorem realises_of_eq {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X}
    {W : WeakSpaces U E F} {D D' : X → X} {L L' : E →L[ℝ] F} (hL : L = L') (hD : D' = D)
    (h : L'.IsFredholm ∧ W.Realises D' L') : L.IsFredholm ∧ W.Realises D L := by
  subst hL hD
  exact h

private theorem switchedTerm_sub {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T D J : End ℝ S} {s : ℝ} (u : S) :
    switchedTerm (-T) (D - T) J s u = switchedTerm (-T) (D + -T) J s u := by
  rw [sub_eq_add_neg]

/-- Complex signs in other coordinates. -/
private theorem WeakSpaces.HasSign.carried_complexSigns {X E F G H : Type*} [AddCommGroup X]
    [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Submodule ℝ X} {W : WeakSpaces U E F}
    {L : E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : G →L[ℝ] G} {K' : H →L[ℝ] H}
    {a : G ≃L[ℝ] E} {b : H ≃L[ℝ] F} {f : Border X X} {s : ℤ}
    (hf : W.HasSign L (complexSigns J J') f s) (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (ha : ∀ x, a (K x) = J (a x)) (hb : ∀ y, b (K' y) = J' (b y)) (hL : L ∘L J = J' ∘L L) :
    W.HasSign L ((complexSigns K K').carried a b) f s := by
  have h1 : IsMultiple 1 {L} (complexSigns J J') ((complexSigns K K').carried a b) :=
    isMultiple_complexSigns (a := a.symm) (b := b.symm) hJ hJ'
      (fun x => a.symm_apply_eq.2 (by rw [ha, a.apply_symm_apply]))
      (fun y => b.symm_apply_eq.2 (by rw [hb, b.apply_symm_apply])) fun T hT => by
        rw [mem_singleton_iff.1 hT, PropertyP.IsAlmostComplex, hL, sub_self]
        exact zero_mem _
  exact one_mul s ▸ hf.of_isMultiple (mem_singleton L) h1

private theorem add_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D P : End ℝ S}
    {c : Completion S →L[ℝ] Completion S} {δ : ℝ}
    (hc : ∀ u : S, c u = ((P u - δ • u - D u : S) : Completion S)) (u : S) :
    c u + D u = ((P u - δ • u : S) : Completion S) := by
  rw [hc, ← Completion.coe_add, sub_add_cancel]

private theorem deform_comm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D K : End ℝ S} (hK : ∀ u, (-K) ((-K) u) = -u) (δ : ℝ) (u : S) :
    (D + (1 : ℝ) • (complexPart (-K) D - D) - (1 : ℝ) • K) ((-K) u) - δ • (-K) u =
      (-K) ((D + (1 : ℝ) • (complexPart (-K) D - D) - (1 : ℝ) • K) u - δ • u) := by
  have h1 : D + (1 : ℝ) • (complexPart (-K) D - D) - (1 : ℝ) • K = complexPart (-K) D + -K := by
    module
  rw [h1, LinearMap.add_apply, complexPart_comm hK, LinearMap.add_apply, ← map_smul, ← map_add,
    ← map_sub]

private theorem pairSymbol_pairSymbol (i j : Fin 3)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : pairSymbol i (pairSymbol j p) +
      pairSymbol j (pairSymbol i p) = (if i = j then (-2 : ℝ) else 0) • p :=
  Subtype.ext (hessianMap_hessianMap i j p.1)

private theorem imaginaryPair_neg (w : PiLp 2 fun _ : Fin 3 => ℝ) (a : ImaginaryForm 4) :
    imaginaryPair (-imaginaryProduct (fieldForm w) a) =
      (-(pairProduct w).toContinuousLinearMap) (imaginaryPair a) :=
  (map_neg imaginaryPair _).trans (congrArg (fun a => -imaginaryPair (imaginaryProduct (fieldForm w)
    a)) (imaginaryPair.symm_apply_apply a).symm)

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} (v : N.UnitForm)

/-- The complex structure of the fibres of the pairs. -/
theorem UnitForm.isComplexField : IsComplexField N.bundle.imaginaryPairs pairSymbol
    fun y => -(pairProduct (v.toFun y)).toContinuousLinearMap where
  isSmooth {u} hu := (v.sections (.mk _ u hu)).isSmooth.neg
  apply_apply y p := by
    change -pairProduct _ (-pairProduct _ p) = -p
    rw [map_neg, neg_neg, pairProduct_pairProduct (v.norm_eq_one y)]
  norm_apply y p := by
    refine (norm_neg _).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪pairProduct (v.toFun y) p, pairProduct (v.toFun y) p⟫ = _
    rw [inner_pairProduct, pairProduct_pairProduct (v.norm_eq_one y), inner_neg_right, neg_neg]
  symbol_apply i y p := by
    change -pairProduct _ _ = pairSymbol i (-pairProduct _ p)
    rw [map_neg]
    exact congrArg Neg.neg (pairProduct_hessianSymbol _ i p)

private theorem coeFn_jetStructure (J : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure J) =ᵐ[N.frame.cylinder.volume]
      fun p => -imaginaryProduct (fieldForm (v.toFun p.2))
        (N.bundle.cylinder.imaginaryForms.jetValue J p) := by
  have h1 := Lp.coeFn_neg (N.bundle.cylinder.imaginaryForms.jetValue (pairJets
    N.bundle.cylinder.isParallelPairing_imaginaryProduct (isBounded_fieldForm v.isSmooth) J))
  rw [← map_neg] at h1
  filter_upwards [h1, coeFn_jetValue_pairJets N.bundle.cylinder.isParallelPairing_imaginaryProduct
    (isBounded_fieldForm v.isSmooth) J] with p h2 h3
  exact h2.trans (congrArg Neg.neg h3)

/-- The complex structure on pairs of class `L²_1`. -/
private theorem toPairJets_jetStructure (J : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.toPairJets (v.jetStructure J) = v.isComplexField.jetsI (N.bundle.toPairJets J) := by
  refine N.bundle.imaginaryPairs.cylinder.injective_jetValue
    ((QuaternionBundle.jetValue_toPairJets _).trans (Lp.ext ?_))
  have h1 : N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets J)
      =ᵐ[N.frame.cylinder.volume] fun p => imaginaryPair
        (N.bundle.cylinder.imaginaryForms.jetValue J p) :=
    (EventuallyEq.of_eq (congrArg (fun f : Lp _ 2 _ => (f : _ → _))
      (QuaternionBundle.jetValue_toPairJets J))).trans (coeFn_toPairs _)
  filter_upwards [v.isComplexField.coeFn_jetValue_jetsI (N.bundle.toPairJets J), h1,
    coeFn_toPairs (N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure J)),
    coeFn_jetStructure v J] with p h2 h3 h4 h5
  exact h4.trans ((congrArg imaginaryPair h5).trans ((imaginaryPair_neg _ _).trans
    ((congrArg _ h3.symm).trans h2.symm)))

/-- The complex structure on square integrable pairs. -/
private theorem toPairs_lpStructure (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    toPairs N.frame (v.lpStructure f) = v.isComplexField.lpI (toPairs N.frame f) := by
  refine N.bundle.cylinder.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq ((toPairs N.frame).continuous.comp v.lpStructure.continuous)
      (v.isComplexField.lpI.continuous.comp (toPairs N.frame).continuous)) fun J => ?_
  have h1 : v.lpStructure (N.bundle.cylinder.imaginaryForms.jetValue J) =
      N.bundle.cylinder.imaginaryForms.jetValue (v.jetStructure J) :=
    (congrArg Neg.neg (jetValue_pairJets N.bundle.cylinder.isParallelPairing_imaginaryProduct
        (isBounded_fieldForm v.isSmooth) J).symm).trans
      (map_neg N.bundle.cylinder.imaginaryForms.jetValue _).symm
  refine (congrArg (toPairs N.frame) h1).trans ((QuaternionBundle.jetValue_toPairJets _).symm.trans
    ((congrArg _ (toPairJets_jetStructure v J)).trans ((v.isComplexField.jetValue_jetsI _).trans
      (congrArg _ (QuaternionBundle.jetValue_toPairJets J)))))

variable {v}

/-- Complex linear terms. -/
private theorem IsDeformedTerm.isLinearTerm {D : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    {δ : ℝ} {c : N.ZeroTerm} (hc : IsDeformedTerm v D 1 δ c) :
    v.isComplexField.IsLinearTerm N.bundle.isParallelSymbol_imaginaryPairs c := by
  have h1 (u) : v.isComplexField.sections u = (-v.sections) u := DFunLike.ext _ _ fun _ => rfl
  have h2 (u) : (-v.sections) ((-v.sections) u) = -u :=
    ((congrArg _ (h1 u).symm).trans (h1 _).symm).trans (v.isComplexField.sections_sections u)
  refine fun u => (add_eq hc _).trans ((congrArg _ ?_).trans
    ((v.isComplexField.term_coe _).symm.trans (congrArg _ (add_eq hc u).symm)))
  rw [h1, h1]
  exact deform_comm h2 δ u

/-- **Complex framings** have the sign one. -/
theorem hasSign_of_isComplexFraming {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection N.bundle.imaginaryPairs} {φ : ℝ → ℝ} (h : IsSquareSpace Φ φ)
    (hφ : ContDiff ℝ ∞ φ) {J : X → X}
    (hJ : ∀ u : U₀, ∃ w : U₀, w = J u ∧ ∀ t, Φ w t = -v.sections (Φ u t)) {c : ℝ →ᵇ N.ZeroTerm}
    {K : ℝ → End ℝ (SmoothSection N.bundle.imaginaryPairs)} {δ : ℝ}
    (hc : ∀ t, IsDeformedTerm v (K t) 1 δ (c t)) {D : X → X}
    (hD : (h.weakSpaces hφ).Realises D (N.bundle.imaginaryPairs.evolution pairSymbol c))
    (hL : (N.bundle.imaginaryPairs.evolution pairSymbol c).IsFredholm) {Q₀ : Set (X → ℝ)}
    {f : Border X X} (hf : f.IsComplexFraming D J J U₀ U₀ Q₀) :
    (h.weakSpaces hφ).HasSign (N.bundle.imaginaryPairs.evolution pairSymbol c)
      ((complexSigns v.jetStructure v.lpStructure).carried N.bundle.toPairJets (toPairs N.frame))
        f 1 := by
  have h1 (t : ℝ) := (hc t).isLinearTerm
  have h2 := h.hasSign_complexSigns v.isComplexField hφ
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol pairSymbol_pairSymbol h1 hL hD
    (fun u => (hJ u).imp fun w hw => ⟨hw.1, fun t =>
      (hw.2 t).trans (DFunLike.ext _ _ fun _ => rfl)⟩) hf
  exact h2.carried_complexSigns v.isComplexField.jetsI_comp_jetsI v.isComplexField.lpI_comp_lpI
    (toPairJets_jetStructure v) (toPairs_lpStructure v)
    (v.isComplexField.evolution_comp_jetsI N.bundle.isParallelSymbol_imaginaryPairs
      inner_pairSymbol pairSymbol_pairSymbol h1)

/-- The linearised equation at the reference connection. -/
private theorem exists_isDirac (N : SliceDatum I) : ∃ b c,
    N.bundle.imaginaryPairs.readings.IsDirac (finBasis ℝ E)
      (-N.bundle.hessian N.bundle.isConnection_zero.1) b c :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  ⟨_, _, isDirac_neg h⟩

end SliceDatum

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The complex structure of the official signs on paths of smooth pairs. -/
private theorem eq_pairI {u w : weightedSubmodule (P := P)}
    (h : ∀ t, sectionPath g ho hA hB w t = fieldEnd ho hA ξ hB (sectionPath g ho hA hB u t)) :
    w.1 = fun t => ξ.pairI (u.1 t) := by
  have h1 (q : weightedSubmodule (P := P)) (t : ℝ) :
      ((pairEquiv g ho hA hB).symm (sectionPath g ho hA hB q t)).1 = q.1 t :=
    congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply _)
  funext t
  rw [← h1 w, h, symm_fieldEnd, h1]

end Official

namespace FloerSlice

open SliceDatum

variable {N : FloerSlice}
  {hA : SolvableOperator (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1)}
  (hΦ : IsSlowSpace hA (Official.sectionPath N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection) 0)
  {X Y : {B // N.datum.term.IsCritical B}}
  {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a)

/-- The operators with deformed terms along a trajectory. -/
private theorem evolution_eq {K : C(EReal × EReal, N.datum.ZeroTerm)} (hK : IsSlidingTerm hA
      (h.switchedHessian (-N.unitForm.sections) FurtherProofs.InstantonKnot.switchTime) K)
    {p q : EReal} {δ : ℝ} {c : ℝ →ᵇ N.datum.ZeroTerm}
    (hc : ∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian
      (h.isConnection_withEnds (t + q))) (FurtherProofs.InstantonKnot.switchTime (t + p)) δ
        (c t)) :
    N.datum.bundle.imaginaryPairs.evolution pairSymbol c = slidingOperator pairSymbol K δ p q := by
  have h0 (u) : (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1) u =
      -N.datum.bundle.isParallelSymbol_imaginaryPairs.operator u :=
    congrArg Neg.neg (LinearMap.congr_fun
      (QuaternionBundle.hessian_eq_operator N.datum.bundle.isConnection_zero.1) u)
  refine evolution_eq_slidingOperator fun t => (hc t).eq (isDeformedTerm_sub_smul h0 fun u => ?_)
  refine (DFunLike.congr_fun (diagonal_apply K p q t).symm _).trans
    (((hK.isOrderZero p q).apply_coe t u).trans ?_)
  exact congrArg _ (switchedTerm_sub u)

include hΦ in
/-- The complex structure of the official signs on faster paths. -/
private theorem exists_pairI {δ : ℝ} (hδ : 0 ≤ δ) (u : fasterPart hA (Official.sectionPath
    N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
      N.reference.isConnection) δ) :
    ∃ w : fasterPart hA (Official.sectionPath N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.isConnection) δ,
      (w.1 = fun t => N.orientation.field.pairI (u.1 t)) ∧ ∀ t, fasterPaths hA _ δ w t =
        -N.unitForm.sections (fasterPaths hA _ δ u t) := by
  refine N.datum.exists_isDirac.elim fun b h1 => h1.elim fun c hT => ?_
  have h2 := Official.isBoundedTerm_fieldEnd N.data.isOriented (fun i => (N.data.isPositive i).1)
    N.orientation.field N.reference.isConnection hT
  refine ((hΦ.faster hδ).exists_apply h2 u).imp fun w hw => ⟨?_, fun t => (hw t).trans ?_⟩
  · exact Official.eq_pairI N.data.isOriented (fun i => (N.data.isPositive i).1) N.orientation.field
      N.reference.isConnection (u := Submodule.inclusion fasterPart_le u)
        (w := Submodule.inclusion fasterPart_le w) hw
  · exact (LinearMap.congr_fun (neg_eq_iff_eq_neg.2 N.sections_unitForm) _).symm

private theorem switchTime_add_bot (t : ℝ) :
    FurtherProofs.InstantonKnot.switchTime ((t : EReal) + ⊥) = 1 := by
  rw [EReal.add_bot]
  rfl

/-- The operator at the time `⊥` of the switch. -/
private theorem switchedOperator_bot :
    Official.switchedOperator N.orientation.field N.data.perturbation N.reference.spin
      (fun q => N.connection (withEnds X.1 Y.1 a q)) ⊥ 0 =
      pathOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun t => N.connection (a t)) fun _ => 1 := by
  simp only [Official.switchedOperator, switchTime_add_bot, add_zero]
  rfl

private theorem isDeformedTerm_congr {q q' : EReal} {s s' δ : ℝ} (hq : q = q') (hs : s = s')
    {c : N.datum.ZeroTerm} (hc : IsDeformedTerm N.unitForm
      (N.datum.term.hessian (h.isConnection_withEnds q)) s δ c) :
    IsDeformedTerm N.unitForm (N.datum.term.hessian (h.isConnection_withEnds q')) s' δ c := by
  subst hq hs
  exact hc

/-- The operators of complex framings are realised. -/
private theorem eventually_realises_evolution :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ (hδ : 0 < δ) {c : ℝ →ᵇ N.datum.ZeroTerm},
      (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian (h.isConnection_withEnds t)) 1 δ
        (c t)) → (N.datum.bundle.imaginaryPairs.evolution pairSymbol c).IsFredholm ∧
          (hΦ.fasterSpaces hδ).Realises (pathOperator N.orientation.field N.data.perturbation
            N.reference.spin (fun t => N.connection (a t)) fun _ => 1)
              (N.datum.bundle.imaginaryPairs.evolution pairSymbol c)) ∧
      Gains (weightedSubmodule (P := N.reference.bundle)) (fasterPart hA (Official.sectionPath
        N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
          N.reference.isConnection) δ) (pathOperator N.orientation.field N.data.perturbation
            N.reference.spin (fun t => N.connection (a t)) fun _ => 1) := by
  refine N.datum.exists_isDirac.elim fun b h1 => h1.elim fun c hT => ?_
  refine (exists_isSlidingTerm h hT).elim fun K hK => ?_
  have hβA : -N.datum.bundle.isParallelSymbol_imaginaryPairs.operator =
    -N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1 :=
      congrArg Neg.neg (QuaternionBundle.hessian_eq_operator _).symm
  have h2 := hK.1.eventually_realises hK.2 (hasSmoothCore_of_isDirac hT) hΦ
    (isPathOperator_switchedOperator h hT) N.datum.bundle.isParallelSymbol_imaginaryPairs
    inner_pairSymbol pairSymbol_pairSymbol hβA
  have h3 := hK.1.eventually_gains hK.2 (hasSmoothCore_of_isDirac hT) hΦ
    (isPathOperator_switchedOperator h hT)
  refine (h2.and h3).mono fun δ h4 => ⟨fun hδ c hc => realises_of_eq
    (evolution_eq h hK.1 (p := ⊥) (q := 0) fun t => isDeformedTerm_congr h (add_zero _).symm
      (switchTime_add_bot t).symm (hc t)) switchedOperator_bot (h4.1 hδ ⊥ 0), ?_⟩
  exact (congrArg (Gains _ _) switchedOperator_bot).mp (h4.2 ⊥ 0)

/-- **Complex framings** have the sign one for small weights. -/
theorem eventually_hasSign_of_isComplexFraming
    {f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
    (hf : f.IsComplexFraming (pathOperator N.orientation.field N.data.perturbation
      N.reference.spin (fun t => N.connection (a t)) fun _ => 1)
        (fun u t => N.orientation.field.pairI (u t)) (fun u t => N.orientation.field.pairI (u t))
          (weightedSections N.reference.bundle) (weightedSections N.reference.bundle)
            (testForms N.data.atlas)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {c : ℝ →ᵇ N.datum.ZeroTerm},
      (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian (h.isConnection_withEnds t)) 1 δ
        (c t)) →
        (hΦ.fasterSpaces hδ).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol c)
          ((complexSigns N.unitForm.jetStructure N.unitForm.lpStructure).carried
            N.datum.bundle.toPairJets (toPairs N.datum.frame)) f 1 := by
  have h1 := isFraming_of_isComplexFraming (U := weightedSubmodule (P := N.reference.bundle)) hf
  refine ((eventually_realises_evolution hΦ h).and (eventually_all.2 fun j =>
    hΦ.eventually_mem_fasterPart (h1.1 j))).mono fun δ h2 hδ c hc => ?_
  exact hasSign_of_isComplexFraming ((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ))
    (hasRates_mul δ).contDiff (exists_pairI hΦ hδ.le) hc (h2.1.1 hδ hc).2 (h2.1.1 hδ hc).1
    (isComplexFraming_of_le (U := weightedSubmodule (P := N.reference.bundle)) hf fasterPart_le
      (h2.1.2.isFraming fasterPart_le h1 h2.2))

end FloerSlice

end FurtherProofs.InstantonKnot
