/-
Smooth data on manifolds with ends which are regular in all dimensions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SingularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.UniversalSurjective
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveCharts
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SliceMap

/-!
# Smooth data are regular in all dimensions

For a family of perturbations which is smooth on forms of class `L²_2`, the perturbations with a
singular solution near a given one form a closed set without interior, whatever the dimension of the
solution is.  So generic smooth data on a manifold with ends are regular in all dimensions.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isRegularUpTo_near`: smooth regular
  data near given ones.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isRegularUpTo`: smooth regular data.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace formBracket IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of an equation with a trivial condition. -/
private theorem isFredholm_of_hasFDerivAt {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ψ : P × X → Y × Unit} (hΨ : DifferentiableAt ℝ Ψ 0)
    (h : (fderiv ℝ Ψ 0 ∘L .inr ℝ P X).IsFredholm) {D : X →L[ℝ] Y}
    (hD : HasFDerivAt (fun x => (Ψ (0, x)).1) D 0) : D.IsFredholm := by
  have h1 := (ContinuousLinearMap.fst ℝ Y Unit).hasFDerivAt.comp (0 : X) (HasFDerivAt.comp
    (f := fun x => ((0 : P), x)) 0 hΨ.hasFDerivAt (hasFDerivAt_prodMk_right 0 0))
  rw [hD.unique h1]
  exact (FloerAnalysis.isFredholm_equiv_comp h (.refl ℝ X) (ContinuousLinearEquiv.equivOfInverse
    (.fst ℝ Y Unit) (.inl ℝ Y Unit) (fun _ => rfl) fun _ => rfl)).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

namespace Perturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The equation with the perturbation `Q` and with further perturbations from `D`, which are
parameters. -/
private abbrev universal (Q : Perturbation F) (D : PerturbationSpace F X) :
    Problem F.theory (Unit × (Unit → X)) Unit :=
  (Q.family Unit).universal D (fun (_ _ : Unit) => 1) fun _ _ => ()

variable {Q : Perturbation F} {D : PerturbationSpace F X} {w : Unit × (Unit → X)}
  {A a : M → FormSpace}

omit [T2Space M] in
/-- The equation with gauge fixing near a solution. -/
private theorem sliceEquation_universal (h0 : (Q.universal D).equation (w, A) = 0)
    (hA : F.IsConnection A) (ha : F.IsConnection a) (v : Unit × (Unit → X)) (p : M) :
    (Q.universal D).sliceEquation (w, A) (v, a) p = F.deformation A a p +
      (1 / 2 : ℝ) • formBracket (a p) (a p) +
        ((Q + D.perturbation (w.2 ())).toFun (A + a) p -
          (Q + D.perturbation (w.2 ())).toFun A p) +
            (D.perturbation (v.2 ())).toFun (A + a) p := by
  have h1 := QuaternionBundle.equation_add_fixing (F := F) 1 (hA.1.isSmoothAt p)
    (ha.1.isSmoothAt p)
  rw [QuaternionBundle.deformation_stretch isOpen_univ (fun _ _ => rfl) (mem_univ p) A
    (ha.1.isSmoothAt p), MetricFrame.Stretch.components_of_eq_one _ _ rfl] at h1
  have h2 (u : Unit × (Unit → X)) (B : M → FormSpace) :
      (Q.universal D).term u B p = Q.toFun B p + (D.perturbation (u.2 ())).toFun B p := by
    simp [Q.family_term]
  have h3 : F.theory.equation 1 A p = -(Q.universal D).term w A p :=
    eq_neg_of_add_eq_zero_left (congrFun h0 p)
  show F.theory.equation 1 (A + a) p + (Q.universal D).term (w + v) (A + a) p +
    F.theory.fixing 1 A a p = _
  rw [add_right_comm (F.theory.equation 1 (A + a) p), h1, h3, h2, h2, Prod.snd_add, Pi.add_apply,
    D.perturbation_add_toFun (hA.add ha), Pi.add_apply, Perturbation.add_toFun,
    Perturbation.add_toFun, Pi.add_apply, Pi.add_apply]
  abel

/-- The equation with gauge fixing is smooth on forms of class `L²_2`. -/
private theorem jetValue_add_eq (h0 : (Q.universal D).equation (w, A) = 0) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {Ψ : (Unit × (Unit → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hΨ : (Q.universal D).IsSliceMap (w, A) Ψ)
    {Φ : F.imaginaryForms.secondJets → F.imaginaryValues.jets} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : ∀ J, F.imaginaryValues.jetValue (Φ J) =
      (Q + D.perturbation (w.2 ())).sliceMap hA hb hC (F.imaginaryForms.toJet J))
    {G : X × F.imaginaryForms.secondJets → F.imaginaryValues.jets} (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ w a, Represents (F.imaginaryValues.jetValue (G (w, F.imaginaryForms.testJet a)))
      ((D.perturbation w).toFun (A + fun x => toForm (a.1 x)))) (v : Unit × (Unit → X))
    (J : F.imaginaryForms.secondJets) : F.imaginaryValues.jetValue (Φ J + G (v.2 (), J)) =
      (Ψ (v, F.imaginaryForms.toJet J)).1 := by
  refine F.imaginaryForms.denseRange_testJet.induction_on J (isClosed_eq
    (F.imaginaryValues.jetValue.continuous.comp (hΦ.continuous.add
      (hG.continuous.comp (by fun_prop)))) (continuous_fst.comp
        (hΨ.continuous.comp (by fun_prop)))) fun a => ?_
  have ha := (MetricBundle.isSecondJet_testJet a).fst
  have h1 : Represents (F.imaginaryValues.jetValue (Φ (F.imaginaryForms.testJet a))) fun x =>
      F.deformation A (fun y => toForm (a.1 y)) x +
        (1 / 2 : ℝ) • formBracket (toForm (a.1 x)) (toForm (a.1 x)) +
          ((Q + D.perturbation (w.2 ())).toFun (A + fun y => toForm (a.1 y)) x -
            (Q + D.perturbation (w.2 ())).toFun A x) := by
    rw [hΦ']
    exact toForm_sliceMap hA hb hC ha
  have h2 := (hΨ.apply_eq v (J := F.imaginaryForms.toJet (F.imaginaryForms.testJet a)) ha).1
  rw [map_add]
  refine (h1.add (hG' (v.2 ()) a)).eq (h2.mono fun x hx => hx.trans ?_)
  exact sliceEquation_universal h0 hA (QuaternionBundle.isConnection_toForm a.2.1) v x

omit [T2Space M] in
/-- The equation with gauge fixing for a fixed perturbation. -/
private theorem fst_apply_zero (h0 : (Q.universal D).equation (w, A) = 0) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {Ψ : (Unit × (Unit → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hΨ : (Q.universal D).IsSliceMap (w, A) Ψ) (J : F.imaginaryForms.jets) :
    (Ψ (0, J)).1 = (Q + D.perturbation (w.2 ())).sliceMap hA hb hC J := by
  refine F.imaginaryForms.denseRange_smoothJet.induction_on J (isClosed_eq (continuous_fst.comp
    (hΨ.continuous.comp (by fun_prop))) (continuous_iff_continuousAt.2 fun J =>
      (hasFDerivAt_sliceMap hA hb hC J).continuousAt)) fun u => ?_
  have hu := MetricBundle.isJet_smoothJet u
  have h1 := QuaternionBundle.isConnection_toForm (F := F) hu.isSmooth
  refine Represents.eq ((hΨ.apply_eq 0 hu).1.mono fun x hx => hx.trans
    (sliceEquation_universal h0 hA h1 0 x)) ((toForm_sliceMap hA hb hC hu).mono fun x hx =>
      hx.trans (.symm ?_))
  have h2 := congrFun (D.perturbation_smul_toFun (hA.add h1) 0 0) x
  rw [zero_smul, zero_smul] at h2
  exact add_eq_left.2 h2

/-- **The perturbations with a singular solution** near a given one form a closed set without
interior, up to those which are far away. -/
private theorem exists_isClosed [SigmaCompactSpace M] [CompleteSpace X] (hQ : Q.IsSmoothTerm)
    (hD : D.IsSmooth) {τ : M → ℝ} (hτ : IsSecondExhaustion T τ) {N N' : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hN' : F.imaginaryForms.forms.IsCurvatureBound N')
    {S : ℝ≥0} (hS : IsSobolevPiece I T.frame univ S) (h0 : (Q.universal D).equation (w, A) = 0)
    (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {Ψ : (Unit × (Unit → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hΨ : (Q.universal D).IsSliceMap (w, A) Ψ) (hΨ' : ContDiff ℝ 1 Ψ)
    (hF : (fderiv ℝ Ψ 0 ∘L .inr ℝ (Unit × (Unit → X)) F.imaginaryForms.jets).IsFredholm)
    (hs : Surjective (fderiv ℝ Ψ 0)) :
    ∃ Z : Set (Unit × (Unit → X)), IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 0, Ψ y = 0 → y.1 ∉ Z →
      DenseRange fun J => (fderiv ℝ Ψ y (0, J)).1 := by
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨Φ, hΦ, hΦ'⟩ := (hQ.add (hD.isSmoothTerm (w.2 ()))).exists_contDiff_sliceMap hA hk hb hC hS
  obtain ⟨G, hG, hG'⟩ := hD.exists_contDiff hA hk
  have h1 := isRegularRestriction hτ hN hN' hA hk hb hC (hΦ.differentiable (by simp) 0) hΦ'
  have h2 := jetValue_add_eq h0 hA hb hC hΨ hΦ hΦ' hG hG'
  have h3 : ContDiff ℝ ∞ fun y : (Unit × (Unit → X)) × F.imaginaryForms.secondJets =>
      Φ y.2 + G (y.1.2 (), y.2) := (hΦ.comp contDiff_snd).add (hG.comp (by fun_prop))
  have h4 := (hasFDerivAt_sliceMap (P := Q + D.perturbation (w.2 ())) hA hb hC
    0).congr_of_eventuallyEq (.of_forall (fst_apply_zero h0 hA hb hC hΨ))
  have h5 (y) : fderiv ℝ (fun y => (Ψ y).1) y = .fst ℝ _ _ ∘L fderiv ℝ Ψ y :=
    fderiv.fst (hΨ'.differentiable one_ne_zero y)
  obtain ⟨Z, hZ, hZ', h6⟩ := h1.exists_isClosed_of_hasFDerivAt hΨ'.fst h3 (fun z => h2 z.1 z.2) h4
    (isFredholm_of_hasFDerivAt (hΨ'.differentiable one_ne_zero 0) hF h4) (by
      rw [h5]
      exact Prod.fst_surjective.comp hs)
  refine ⟨Z, hZ, hZ', h6.mono fun y hy hy0 hyZ => ?_⟩
  have h7 := hy (congrArg Prod.fst hy0) hyZ
  rw [h5] at h7
  exact h7

variable [SigmaCompactSpace M] [CompleteSpace X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}

/-- The solutions with the limits `x`, for all perturbations. -/
private abbrev withLimits (X : Type*) (W : F.Ends N ε) (x : ∀ k, (N k).CriticalClass) :
    Set ((Unit × (Unit → X)) × (M → FormSpace)) := {z | z.2 ∈ W.withLimits x}

omit [SigmaCompactSpace M] [CompleteSpace X] in
private theorem isGaugeInvariant_universal : (Q.universal D).IsGaugeInvariant :=
  Family.isGaugeInvariant_universal (f := fun _ => ()) (empty_disjoint _) (fun _ => contDiff_const)
    contDiff_const

private instance : (Q.universal D).IsInvariant (withLimits X W x) :=
  isGaugeInvariant_universal.isInvariant fun _ hz _ h =>
    let ⟨A₀, R, hA₀, h0, hR⟩ := hz
    ⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h, hR⟩

/-- An operator is onto for fixed parameters if it has a dense range there, up to its values. -/
private theorem isOntoOver_bot_of_denseRange {P X Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {L : P × X →L[ℝ] Y × Unit} (hL : (L ∘L .inr ℝ P X).IsFredholm)
    {K : X → Y} (hK : DenseRange K)
    (h : ∀ x, (K x - (L (0, x)).1, ()) ∈ (L ∘L .inr ℝ P X).range) : IsOntoOver L ⊥ := by
  have h1 : range (fun x => (K x, ())) ⊆ (L ∘L .inr ℝ P X).range := by
    rintro _ ⟨x, rfl⟩
    have h2 := Submodule.add_mem _ (h x)
      (⟨x, rfl⟩ : (L ∘L .inr ℝ P X) x ∈ (L ∘L .inr ℝ P X).range)
    have h3 : (K x - (L (0, x)).1, ()) + (L ∘L .inr ℝ P X) x = (K x, ()) :=
      Prod.ext (sub_add_cancel _ _) rfl
    rwa [h3] at h2
  have h2 : DenseRange fun x => (K x, ()) :=
    (Function.Surjective.denseRange (f := fun y : Y => (y, ())) fun y => ⟨y.1, rfl⟩).comp hK
      (by fun_prop)
  intro y
  obtain ⟨x, hx⟩ := closure_minimal h1 hL.isClosed_range (h2 y)
  exact ⟨0, rfl, x, hx⟩

variable (hW : (Q.family Unit).IsAdapted W)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hN : ∀ k, (N k).term.IsRegular)
include hW hM hN

omit [CompleteSpace X] in
/-- The linearised equation at a solution is onto if the derivative of a slice map has a dense
range. -/
private theorem isOntoOver_bot {z : (Unit × (Unit → X)) × (M → FormSpace)}
    {Ψ : (Unit × (Unit → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hΨ : (Q.universal D).IsSliceMap z Ψ) {v : (Unit × (Unit → X)) × F.imaginaryForms.jets}
    (hΨ' : DifferentiableAt ℝ Ψ v) (hv : DenseRange fun J => (fderiv ℝ Ψ v (0, J)).1)
    {y : (Q.universal D).SolutionSpace (withLimits X W x)} {g : F.boundedGaugeGroup}
    (hg : F.theory.IsTranslate z v ((g • y).parameter, (g • y).field))
    {L : (Unit × (Unit → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (Q.universal D).IsLinearization (y.parameter, y.field) L) : IsOntoOver L ⊥ := by
  have hPD : Disjoint (Q.family Unit).core D.domain := empty_disjoint _
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  have hf : ContDiff ℝ ∞ fun _ : Unit => () := contDiff_const
  obtain ⟨_, -, -, hL'⟩ := Family.exists_isSliceMap_isLinearization hPD hb W hf (g • y).isSolution
  obtain ⟨h1, h2⟩ := Family.isFredholm_universal hPD hb hW hM hN hf (g • y).isSolution
    (g • y).mem hL'
  set π : FormSpace →L[ℝ] Fin 3 → ℍ[ℝ] := .pi fun i => PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ
  refine hL'.isOntoOver isGaugeInvariant_universal (g • y).isSolution.isField y.isSolution.isField
    (F.theory.equivalence.symm (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨g, rfl⟩).2) hL
      (isOntoOver_bot_of_denseRange h1 hv fun J => h2 _ ?_)
  have h3 := (hΨ.ae_fderiv_apply_eq (π := π) (fun _ _ _ _ => funext fun i => rfl) hΨ' hg hL'
    (0, J)).1
  filter_upwards [h3, Lp.coeFn_sub (fderiv ℝ Ψ v (0, J)).1 _] with p h4 h5 i
  rw [h5, Pi.sub_apply, map_sub]
  exact sub_eq_zero.2 (congrFun h4 i)

/-- Near a solution with bounded derivatives the perturbations with a singular solution form a
closed set without interior. -/
private theorem exists_isClosed_of_orderSize_le (hQ : Q.IsSmoothTerm) (hD : D.IsSmooth)
    (z : (Q.universal D).SolutionSpace (withLimits X W x)) {k : ℝ≥0}
    (hk : ∀ p, F.forms.orderSize 1 z.field p ≤ k)
    (hs : ∀ L, (Q.universal D).IsLinearization (z.parameter, z.field) L → Surjective L) :
    ∃ Z : Set (Unit × (Unit → X)), IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 z, y.parameter ∉ Z →
      ∀ L, (Q.universal D).IsLinearization (y.parameter, y.field) L → IsOntoOver L ⊥ := by
  have hPD : Disjoint (Q.family Unit).core D.domain := empty_disjoint _
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  have hf : ContDiff ℝ ∞ fun _ : Unit => () := contDiff_const
  obtain ⟨Ψ, hΨ, hΨ', hΨL⟩ := Family.exists_isSliceMap_isLinearization hPD hb W hf z.isSolution
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound
    fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨R', hR'⟩ := W.exists_isCurvatureBound_forms
  obtain ⟨Z, hZ, hZ', h⟩ := exists_isClosed hQ hD W.isEndSystem.isSecondExhaustion hR hR' hS
    z.isSolution.equation_eq_zero z.isSolution.isField.1 hk z.isSolution.isField.2 hΨ'
      (hΨ.of_le one_le_two)
        (Family.isFredholm_universal hPD hb hW hM hN hf z.isSolution z.mem hΨL).1 (hs _ hΨL)
  refine ⟨(· - z.parameter) ⁻¹' Z, hZ.preimage (by fun_prop), ?_, ?_⟩
  · exact ((Homeomorph.subRight z.parameter).preimage_interior Z).symm.trans (by rw [hZ']; rfl)
  filter_upwards [Family.eventually_exists_isTranslate_universal hM (fun k B _ f hf hre h =>
    (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace _, hre⟩ h) (fun i => (hb i).continuous)
      z z.mem hΨ' h] with y ⟨v, hv, hv0, g, hg⟩ hyZ L hL
  have hv' : v.1 = y.parameter - z.parameter := by
    obtain ⟨w, -, h3⟩ := hg
    exact eq_sub_of_add_eq' (congrArg Prod.fst h3).symm
  exact isOntoOver_bot hW hM hN hΨ' (hΨ.differentiable (by simp) v) (hv hv0 (hv' ▸ hyZ)) hg hL

/-- Near each solution the perturbations with a singular solution form a closed set without
interior. -/
private theorem exists_isClosed_near [∀ k, ConnectedSpace (N k).Slice] (hQ : Q.IsSmoothTerm)
    (hD : D.IsSmooth) (hs : ∀ z, (Q.universal D).IsSolution z → z.2 ∈ W.withLimits x → ∀ L,
      (Q.universal D).IsLinearization z L → Surjective L)
    (z : (Q.universal D).SolutionSpace (withLimits X W x)) :
    ∃ Z : Set (Unit × (Unit → X)), IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 z, y.parameter ∉ Z →
      ∀ L, (Q.universal D).IsLinearization (y.parameter, y.field) L → IsOntoOver L ⊥ := by
  have hPD : Disjoint (Q.family Unit).core D.domain := empty_disjoint _
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  have hA := z.isSolution.isField.1
  obtain ⟨g, hg, h1⟩ := W.exists_orderSize_le hN hA z.mem (Family.IsAdapted.exists_isSolutionAfter
    (P := (Q.family Unit).withTerms D z.parameter.2 hPD hb) hW hA
      ((Family.isSolution_withTerms_iff hPD hb).2 z.isSolution).equation_eq_zero)
  obtain ⟨k, hk⟩ := h1 1
  have hB : F.theory.IsField (F.gaugeTransform g z.field) := ⟨hA.gaugeTransform hg, k, fun y =>
    enorm_le_coe.1 ((F.forms.enorm_le_orderSize 1 _ y).trans (hk y))⟩
  let z' : (Q.universal D).SolutionSpace (withLimits X W x) :=
    ⟨(z.parameter, F.gaugeTransform g z.field),
      Problem.IsInvariant.mem_solutions z.2 hB ⟨g, hg, rfl⟩⟩
  obtain ⟨u, hu⟩ : ∃ u : F.boundedGaugeGroup, u • z = z' :=
    Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, g, hg, rfl⟩
  obtain ⟨Z, hZ, hZ', h⟩ := exists_isClosed_of_orderSize_le hW hM hN hQ hD z' hk
    (hs _ z'.isSolution z'.mem)
  rw [← hu] at h
  refine ⟨Z, hZ, hZ', ((continuous_const_smul u).continuousAt.eventually h).mono
    fun y hy hyZ L hL => ?_⟩
  obtain ⟨_, -, -, hL'⟩ := Family.exists_isSliceMap_isLinearization hPD hb W
    (f := fun _ => ()) contDiff_const (u • y).isSolution
  exact hL'.isOntoOver isGaugeInvariant_universal (u • y).isSolution.isField y.isSolution.isField
    (F.theory.equivalence.symm (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨u, rfl⟩).2) hL
      (hy hyZ _ hL')

omit [SigmaCompactSpace M] [CompleteSpace X] hW hM hN in
/-- The equation for a fixed perturbation. -/
private theorem problem_add (w : Unit → X) (hPD : Disjoint (Q.family Unit).core D.domain)
    (hb : ∀ _ : Unit, ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ)) :
    (Q + D.perturbation (w ())).problem =
      ((Q.family Unit).withTerms D w hPD hb).problem fun _ _ => () := by
  refine congrArg (fun t => (⟨fun _ => 1, t, fun _ _ => ()⟩ : Problem F.theory Unit Unit))
    (funext₂ fun l A => ?_)
  rw [Perturbation.family_term]
  exact (((Q.family Unit).addTerms_term _ _ _ _ _ l A).trans (by
    simp [Perturbation.family_term])).symm

/-- Generic small perturbations make the solutions of all dimensions regular. -/
private theorem exists_forall_isRegularTo [∀ k, ConnectedSpace (N k).Slice]
    [∀ k, Finite (N k).CriticalClass] [SecondCountableTopology X] (hQ : Q.IsSmoothTerm)
    (hD : D.IsSmooth) (hs : ∀ z, (Q.universal D).IsSolution z → ∀ x, z.2 ∈ W.withLimits x → ∀ L,
      (Q.universal D).IsLinearization z L → Surjective L) {U : Set X} (hU : U ∈ 𝓝 0) :
    ∃ w ∈ U, ∀ x d, (Q + D.perturbation w).problem.IsRegularTo {z | z.2 ∈ W.withLimits x} d := by
  choose 𝒜 h𝒜 hc hA using fun x : ∀ k, (N k).CriticalClass =>
    exists_countable_inClass (Φ := W.toEnd) W.isEndSystem x
  have key (x) (A₀ : M → FormSpace) : ∃ G : Set (Unit × (Unit → X)), IsGδ G ∧ Dense G ∧
      ∀ y : (Q.universal D).SolutionSpace (withLimits X W x), T.IsNear y.field A₀ →
        y.parameter ∈ G → ∀ L, (Q.universal D).IsLinearization (y.parameter, y.field) L →
          IsOntoOver L ⊥ := by
    have := Problem.SolutionSpace.secondCountableTopology (P := Q.universal D)
      (K := withLimits X W x) A₀
    obtain ⟨G, hG, hGd, h1⟩ := PropertyP.exists_isGδ_of_nhds
      (S := {z : (Q.universal D).SolutionSpace (withLimits X W x) // T.IsNear z.field A₀})
      (f := fun s => s.1.parameter) (C := {s | ¬ ∀ L, (Q.universal D).IsLinearization
        (s.1.parameter, s.1.field) L → IsOntoOver L ⊥}) fun s _ => by
      obtain ⟨Z, hZ, hZ', h⟩ :=
        exists_isClosed_near hW hM hN hQ hD (fun z hz hx => hs z hz x hx) s.1
      refine ⟨_, continuous_subtype_val.continuousAt.eventually h, Z, hZ, hZ', ?_⟩
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact by_contra fun hyZ => hy' (hy hyZ)
    exact ⟨G, hG, hGd, fun y hy hyG => by_contra fun h => h1 ⟨y, hy⟩ h hyG⟩
  choose G hG hGd h1 using key
  have := fun x => (h𝒜 x).to_subtype
  obtain ⟨⟨l, w⟩, hw, hwU⟩ := (dense_iInter_of_Gδ (f := fun i : Σ x, 𝒜 x => G i.1 i.2)
    (fun i => hG _ _) fun i => hGd _ _).inter_nhds_nonempty (ContinuousAt.preimage_mem_nhds
      (f := fun v : Unit × (Unit → X) => v.2 ()) (x := 0) (by fun_prop) hU)
  have hPD : Disjoint (Q.family Unit).core D.domain := empty_disjoint _
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  have hf : ContDiff ℝ ∞ fun _ : Unit => () := contDiff_const
  refine ⟨w (), hwU, fun x d => ?_⟩
  rw [problem_add w hPD hb]
  rintro ⟨l, A⟩ ⟨hz, hAx⟩ L hL - -
  have hz' := (Family.isSolution_withTerms_iff hPD hb).1 hz
  obtain ⟨A₀, hA₀, u, hu, hn⟩ := hA x A hAx
  have hA' : F.theory.IsField (F.gaugeTransform u A) := by
    obtain ⟨h4, R, hR⟩ := hc x A₀ hA₀
    obtain ⟨B, hB⟩ := W.exists_norm_le h4 hR
    obtain ⟨B', hB'⟩ := hn.exists_norm_le
    exact ⟨hz.isField.1.gaugeTransform hu, B' + B, fun y =>
      (norm_le_norm_sub_add _ (A₀ y)).trans (add_le_add (hB' y) (hB y))⟩
  let y : (Q.universal D).SolutionSpace (withLimits X W x) :=
    ⟨((l, w), F.gaugeTransform u A), Problem.IsInvariant.mem_solutions ⟨hz', hAx⟩ hA' ⟨u, hu, rfl⟩⟩
  obtain ⟨_, -, -, hL'⟩ := Family.exists_isSliceMap_isLinearization hPD hb W hf hz'
  obtain ⟨_, -, -, hL''⟩ := Family.exists_isSliceMap_isLinearization hPD hb W hf y.isSolution
  obtain rfl := hL.eq (Family.isLinearization_withTerms hPD hb hz.isField.1 hL')
  intro v
  obtain ⟨_, rfl, J, hJ⟩ := hL''.isOntoOver isGaugeInvariant_universal hA' hz.isField
    (F.theory.equivalence.symm ⟨u, hu, rfl⟩) hL'
      (h1 x A₀ y hn (mem_iInter.1 hw ⟨x, A₀, hA₀⟩) _ hL'') v
  exact ⟨(0, J), hJ⟩

end Perturbation

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {d : ℤ} {R R' δ : ℝ}

/-- **Smooth data near given ones** on a manifold with ends which are regular in all dimensions, if
those of the slices are regular. -/
theorem QuaternionBundle.Ends.exists_isRegularUpTo_near [SigmaCompactSpace M] (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hN : ∀ k, (N k).IsMorse)
    (hd : ∀ k s t, (N k).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (N k).cylinder.withLimits (SliceDatum.limits s t)} d)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle),
      𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ SliceTerm.Detects 𝓣) {Q : Perturbation F}
    (hQ : Q.IsSmoothTerm) (hQl : Q.IsLocalOver W.time) (hR : 0 < R) (hRR' : R ≤ R')
    (hQs : (Q.family Unit).IsSlicedAfter W 0 R)
    (hQ' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R') (hδ : 0 < δ) :
    ∃ P : Perturbation F, P.IsSmoothTerm ∧ (P.family Unit).IsSlicedAfter W 0 R ∧
      W.IsRegularUpTo P d ∧ (∀ A, F.IsConnection A → ∀ x, ‖P.toFun A x - Q.toFun A x‖ ≤ δ) ∧
        (P.family Unit).IsCylindricalAfter W (R' + 2) := by
  have := fun k => (hN k).connectedSpace
  have := fun k => (hN k).finite
  choose 𝓣 h𝓣 h𝓣s h𝓣d using h𝓣
  obtain ⟨D, hD, hDs⟩ := W.exists_isDetecting_isSmooth h𝓣 h𝓣s R'
  have hPD : Disjoint (Q.family Unit).core D.domain := empty_disjoint _
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  obtain ⟨r, hr, hDr⟩ := D.exists_small (ε := δ.toNNReal) (Real.toNNReal_pos.2 hδ)
  obtain ⟨w, hwr, hw⟩ := Perturbation.exists_forall_isRegularTo (Q := Q) (D := D) (W := W)
    ⟨_, hQ'⟩ hM (fun k => (hN k).isRegular) hQ hDs (fun z hz x hx L hL =>
      Family.surjective_universal hPD hb (fun x hx => absurd hx (Set.notMem_empty x)) hQ' hM
        (fun k => (hN k).isRegular) contDiff_const hD h𝓣d
          ((hQs.isSliced hR (hR.trans_le hRR')).mem_continuationData hM _) hz hx (i := ())
            one_ne_zero (fun _ => ⟨(), rfl⟩) hL)
    (Metric.closedBall_mem_nhds 0 hr)
  have h1 : ((Q + D.perturbation w).family Unit).IsCylindricalAfter W (R' + 2) := by
    refine ⟨fun _ _ => Matrix.PosDef.one, fun hx => absurd hx (Set.notMem_empty _),
      fun k A hA t y ht => ?_, (hQl.add (D.isLocalOver_perturbation hD.isLocalOver w)).mono
        fun x y hxy => by rw [hxy], Empty.rec⟩
    have h1 : R' + 2 < ε k * t := ht
    have h2 : 0 < R' := hR.trans_le hRR'
    refine (congrArg₂ (· + ·) (hQ' k A hA t y ((by linarith : R' < R' + 2).trans ht))
      ((D.perturbation w).eq_zero fun h => h1.not_ge ?_)).trans (add_zero _)
    exact (W.time_map k (p := (t, y)) (by linarith)).symm.trans_le
      ((hD.time_le h).trans_eq (by rw [max_eq_left h2.le]))
  refine ⟨Q + D.perturbation w, hQ.add (hDs.isSmoothTerm w), ?_,
    ⟨hN, h1.isCylindrical, fun x => hw x d, hd⟩, fun A hA x => ?_, h1⟩
  · intro l
    obtain ⟨η, Ω, t, N', J', h1, -, h3⟩ :=
      hQs.withTerms hPD hb (fun _ => w) le_rfl hR hRR' hD l
    have h4 : (Q + D.perturbation w).toFun = ((Q.family Unit).withTerms D _ hPD hb).term l :=
      ((Q + D.perturbation w).family_term l).symm.trans
        (congrArg (fun p => p.term l) (Perturbation.problem_add (fun _ => w) hPD hb))
    rw [← h4] at h3
    exact ⟨η, Ω, t, N', J', h1, h3, ((Q + D.perturbation w).family_term l).symm ▸ h3⟩
  · obtain ⟨S, hS, -, -, -, hSδ, -⟩ := hDr w (mem_closedBall_zero_iff.1 hwr)
    have h1 := (S.enorm_le x hA).trans (ENNReal.coe_le_coe.2 hSδ)
    rw [hS] at h1
    refine (congrArg norm (add_sub_cancel_left (Q.toFun A x) _)).trans_le ?_
    exact (NNReal.coe_le_coe.2 (enorm_le_coe.1 h1)).trans_eq (Real.coe_toNNReal δ hδ.le)

/-- **Smooth data** on a manifold with ends which are regular in all dimensions, if those of the
slices are smooth and regular.  They are hardly larger than those of the slices. -/
theorem QuaternionBundle.Ends.exists_isRegularUpTo [SigmaCompactSpace M] (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hN : ∀ k, (N k).IsMorse)
    (hd : ∀ k s t, (N k).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (N k).cylinder.withLimits (SliceDatum.limits s t)} d)
    (hs : ∀ k, (N k).term.IsSmoothTerm) (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle),
      𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ SliceTerm.Detects 𝓣) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ P : Perturbation F, P.IsSmoothTerm ∧ (P.family Unit).IsSlicedAfter W 0 R ∧
      W.IsRegularUpTo P d ∧ (∀ C, 0 ≤ C → (∀ k B, (N k).bundle.IsConnection B → ∀ y,
        ‖(N k).term.toFun B y‖ ≤ C) → ∀ A, F.IsConnection A → ∀ x, ‖P.toFun A x‖ ≤ C + δ) ∧
          (P.family Unit).IsCylindricalAfter W (R + 3) := by
  have := fun k => (hN k).connectedSpace
  obtain ⟨Q, -, hQl, hQ, hQ', hQC, hQs⟩ := W.exists_isLate_isSmoothTerm hR
  have h1 : (Q.family Unit).IsSlicedAfter W 0 R := fun l => by
    obtain ⟨t, N', J', h1⟩ := W.exists_isProductSystem (G := (Q.family Unit).metric l)
      (fun _ _ => rfl) le_rfl hR
    have h2 : F.IsSliced {x | W.time x < R} t N' Q.toFun :=
      (hQ.isSliced h1 le_rfl hR le_rfl).mono fun x hx => ⟨hx, hx⟩
    exact ⟨κ, _, t, N', J', h1, h2, (Q.family_term l).symm ▸ h2⟩
  obtain ⟨P, hP, hPs, hPd, hPQ, hPR⟩ :=
    W.exists_isRegularUpTo_near hM hN hd h𝓣 (hQs hs) hQl hR (lt_add_one R).le h1 hQ' hδ
  exact ⟨P, hP, hPs, hPd, fun C hC h A hA x => (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add (hQC C hC h A hA x) (hPQ A hA x)), hPR.mono (by linarith)⟩

end FurtherProofs.InstantonKnot
