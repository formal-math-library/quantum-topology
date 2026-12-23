/-
The operators over the model of a point at which a gauge transformation is not defined.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.PointModel.SphereEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Local

/-!
# The model of a zero

Let a section of norm one of a bundle of quaternions have an isolated singularity, like `y / |y|` or
its conjugate at zero.  On the quaternions, with a frame which grows like `|y|` far out, conjugation
by it carries the deformation operator of one connection to that of another one off zero, up to a
compact operator, if it is cut off near zero.  Both operators are Fredholm, and their indices differ
by eight.

## Main definitions

* `FurtherProofs.InstantonKnot.imaginaryField`: a field of linear maps on all forms, on those with
  imaginary values.
* `FurtherProofs.InstantonKnot.cutConjugate`: conjugation, cut off.

## Main results

* `FurtherProofs.InstantonKnot.carries_of_isBoundedField`: fields which carry one operator of
  Dirac type to another off a compact set.
* `FurtherProofs.InstantonKnot.exists_pointModel`: the operators of the model.
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace IsBoundedField TwistedJets TwistedLp deformationSymbol
  deformationPotential diracOperator jetMul quaternionBasis twistForm twistedJets twistedLp)
open SeibergWitten (jetValue coeFn_jetValue)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Spaces

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Functions with imaginary values as functions twisted by the trivial group. -/
private theorem exists_lpEquiv : ∃ b : Lp (ImaginaryForm 4) 2 μ ≃L[ℝ]
    TwistedLp (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms 2 μ,
    ∀ f, (b f).1 =ᵐ[μ] fun x => toForm (f x) := by
  have h1 (f : Lp (ImaginaryForm 4) 2 μ) :=
    (toForm (n := 4)).toContinuousLinearMap.coeFn_compLp f
  have h2 (f : Lp FormSpace 2 μ) := (imaginaryPart (n := 4)).coeFn_compLp f
  let a : Lp (ImaginaryForm 4) 2 μ →L[ℝ]
      ↥(twistedLp (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms 2 μ) :=
    ((toForm (n := 4)).toContinuousLinearMap.compLpL 2 μ).codRestrict _ fun f =>
      ⟨fun x => toForm (f x), h1 f, fun x => re_toForm _, fun g x => by
        ext i : 1
        simp [smul_trivialGroup]⟩
  refine ⟨.equivOfInverse a ((imaginaryPart (n := 4)).compLpL 2 μ ∘L Submodule.subtypeL _)
    (fun f => Lp.ext ?_) fun f => Subtype.ext (Lp.ext ?_), h1⟩
  · filter_upwards [h1 f, h2 (a f).1] with x hx hx'
    exact hx'.trans ((congrArg imaginaryPart hx).trans (imaginaryPart_toForm _))
  · obtain ⟨f', hf, hf'⟩ := f.2
    filter_upwards [h1 ((imaginaryPart (n := 4)).compLp f.1), h2 f.1, hf] with x hx hx' hx''
    refine hx.trans ((congrArg toForm hx').trans ?_)
    rw [hx'']
    exact toForm_imaginaryPart (hf'.mem x)

end Spaces

/-- Compositions of essentially bounded fields. -/
private theorem memLp_top_comp {X U V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {β : X → V →L[ℝ] W} {S : X → U →L[ℝ] V}
    (hβ : MemLp β ∞ μ) (hS : MemLp S ∞ μ) : MemLp (fun x => β x ∘L S x) ∞ μ :=
  (ContinuousLinearMap.compL ℝ U V W).memLp_of_bilin ∞ hβ hS

/-- Sums of two essentially bounded functions. -/
private theorem memLp_add {X V : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V]
    {f g : X → V} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) : MemLp (fun x => f x + g x) ∞ μ :=
  hf.add hg

/-- Sums of essentially bounded functions. -/
private theorem memLp_sum_add {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f g : X → V} {h : Fin 4 → X → V} (hh : ∀ i, MemLp (h i) ∞ μ)
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) : MemLp (fun x => ∑ i, h i x + (f x - g x)) ∞ μ :=
  (memLp_finsetSum _ fun i _ => hh i).add (hf.sub hg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {e : Fin 4 → (x : X) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
/-- A constant field is bounded. -/
private theorem isBoundedField_const {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) :
    IsBoundedField e fun _ : X => L :=
  ⟨contMDiff_const, ‖L‖, fun x => ⟨le_rfl, fun i => by
    rw [frameDeriv_fun_const, norm_zero]
    exact norm_nonneg L⟩⟩

omit [SigmaCompactSpace X] in
/-- The action of a constant field. -/
private theorem coeFn_jetMul_const {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (L : V →L[ℝ] W) (J : ↥(frameSobolevJets V he)) :
    (jetMul he (isBoundedField_const L) J).1 =ᵐ[frameVolume e]
      fun x => (L (J.1 x).1, fun i => L ((J.1 x).2 i)) := by
  filter_upwards [PropertyP.coeFn_jetMul he (isBoundedField_const L) J] with x hx
  rw [hx]
  simp [frameDeriv_fun_const]

omit [SigmaCompactSpace X] in
/-- The same for functions of class `L²_1`. -/
private theorem exists_jetEquiv (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ a : ↥(frameSobolevJets (ImaginaryForm 4) he) ≃L[ℝ]
      TwistedJets (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms he,
    ∀ J, (a J).1.1 =ᵐ[frameVolume e] fun x =>
      (toForm (J.1 x).1, fun i => toForm ((J.1 x).2 i)) := by
  have h1 (J : ↥(frameSobolevJets (ImaginaryForm 4) he)) :=
    coeFn_jetMul_const (toForm (n := 4)).toContinuousLinearMap J
  have h2 (J : ↥(frameSobolevJets FormSpace he)) := coeFn_jetMul_const (imaginaryPart (n := 4)) J
  let a : ↥(frameSobolevJets (ImaginaryForm 4) he) →L[ℝ]
      ↥(twistedJets (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms he) :=
    (jetMul he (isBoundedField_const (toForm (n := 4)).toContinuousLinearMap)).codRestrict _
      fun J => ⟨_, h1 J, fun x => PropertyP.mem_jetSubspace.2 ⟨re_toForm _, fun _ => re_toForm _⟩,
        fun g x => by
          rw [smul_trivialGroup]
          refine Prod.ext ?_ (funext fun k => ?_)
          all_goals
            ext i : 1
            simp⟩
  refine ⟨.equivOfInverse a (jetMul he (isBoundedField_const (imaginaryPart (n := 4))) ∘L
    Submodule.subtypeL _) (fun J => Subtype.ext (Lp.ext ?_)) fun J => Subtype.ext (Subtype.ext
      (Lp.ext ?_)), h1⟩
  · filter_upwards [h1 J, h2 (a J).1] with x hx hx'
    refine hx'.trans ?_
    rw [show (a J).1.1 x = _ from hx]
    simp
  · obtain ⟨f', hf, hf'⟩ := J.2
    filter_upwards [h1 (jetMul he (isBoundedField_const (imaginaryPart (n := 4))) J.1), h2 J.1, hf]
      with x hx hx' hx''
    refine hx.trans ?_
    rw [hx']
    have h3 : J.1.1 x = f' x := hx''
    have h4 := PropertyP.mem_jetSubspace.1 (hf'.mem x)
    rw [h3]
    exact Prod.ext (toForm_imaginaryPart h4.1) (funext fun i => toForm_imaginaryPart (h4.2 i))

/-- The field of linear maps on forms with imaginary values. -/
def imaginaryField (P : X → FormSpace →L[ℝ] FormSpace) (x : X) :
    ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L P x ∘L toForm.toContinuousLinearMap

omit [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] in
/-- It is bounded. -/
private theorem memLp_imaginaryField {P : X → FormSpace →L[ℝ] FormSpace}
    (hP : MemLp P ∞ (frameVolume e)) : MemLp (imaginaryField P) ∞ (frameVolume e) := by
  have hc : Continuous fun L : FormSpace →L[ℝ] FormSpace =>
      (imaginaryPart (n := 4)) ∘L L ∘L (toForm (n := 4)).toContinuousLinearMap :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  refine MemLp.of_le_mul (F := FormSpace →L[ℝ] FormSpace) (c := 1) hP
    (hc.comp_aestronglyMeasurable hP.1) (ae_of_all _ fun x => ?_)
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (P x)) fun a => ?_
  exact (norm_imaginaryPart_le _).trans
    (((P x).le_opNorm _).trans_eq (congrArg (‖P x‖ * ·) (toForm.norm_map a)))

omit [SigmaCompactSpace X] in
/-- An operator on twisted functions with imaginary values as an operator of Dirac type. -/
private theorem isFredholm_index_eq {P : X → FormSpace →L[ℝ] FormSpace}
    (hP : MemLp P ∞ (frameVolume e))
    (hPi : ∀ x, ∀ a ∈ PropertyP.imaginaryForms, P x a ∈ PropertyP.imaginaryForms)
    {T : TwistedJets (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms he →L[ℝ]
      TwistedLp (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms 2 (frameVolume e)}
    (hT : ∀ J, (T J).1 =ᵐ[frameVolume e] fun x =>
      ∑ k, deformationSymbol k ((J.1.1 x).2 k) + P x (J.1.1 x).1) (hF : IsFredholm T) :
    IsFredholm (diracOperator he imaginarySymbol (fieldMulL _ _ (memLp_imaginaryField hP))) ∧
      (diracOperator he imaginarySymbol
        (fieldMulL _ _ (memLp_imaginaryField hP))).toLinearMap.index = T.toLinearMap.index := by
  obtain ⟨a, ha⟩ := exists_jetEquiv he
  obtain ⟨b, hb⟩ := exists_lpEquiv (μ := frameVolume e)
  have h : diracOperator he imaginarySymbol (fieldMulL _ _ (memLp_imaginaryField hP)) =
      (b.symm : _ →L[ℝ] _) ∘L T ∘L (a : _ →L[ℝ] _) := by
    refine ContinuousLinearMap.ext fun J => b.injective ?_
    refine Eq.trans ?_ (b.apply_symm_apply _).symm
    refine Subtype.ext (Lp.ext ?_)
    rw [PropertyP.diracOperator_eq_add]
    filter_upwards [hb (diracOperator he imaginarySymbol 0 J +
        fieldMulL _ _ (memLp_imaginaryField hP) (jetValue he (ImaginaryForm 4) J)),
      Lp.coeFn_add (diracOperator he imaginarySymbol 0 J)
        (fieldMulL _ _ (memLp_imaginaryField hP) (jetValue he (ImaginaryForm 4) J)),
      PropertyP.coeFn_diracOperator_zero (γ := imaginarySymbol) J,
      coeFn_fieldMulL (memLp_imaginaryField hP) (jetValue he (ImaginaryForm 4) J),
      coeFn_jetValue he J, hT (a J), ha J] with x h1 h2 h3 h4 h5 h6 h7
    refine h1.trans (Eq.trans ?_ h6.symm)
    rw [h2, Pi.add_apply, h3, h4, h5, h7, map_add, map_sum]
    simp only [toForm_imaginarySymbol, valueSymbol_quaternion]
    congr 1
    exact toForm_imaginaryPart (hPi x _ (J.1 x).1.2)
  rw [h]
  exact FloerAnalysis.isFredholm_equiv_comp hF a b.symm

section Carries

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {γ : Fin 4 → V →L[ℝ] V} {K : Set X}

/-- A bounded field with compact support is a compact term. -/
private theorem isCompactOperator_fieldMulL_jetValue {κ : X → V →L[ℝ] V}
    (hκ : MemLp κ ∞ (frameVolume e)) (hK : IsCompact K) (h0 : ∀ x ∉ K, κ x = 0) :
    IsCompactOperator (fieldMulL (frameVolume e) κ hκ ∘L jetValue he V) := by
  obtain ⟨θ, hθ, hc, hθ1⟩ := PropertyP.exists_isBoundedCutoff he hK
  refine (congrArg IsCompactOperator (funext fun J => Lp.ext ?_)).mp
    ((PropertyP.isCompactOperator_jetValue_jetSmul (V := V) (he := he) hθ hc).clm_comp
      (fieldMulL (frameVolume e) κ hκ))
  refine (coeFn_fieldMulL hκ (jetValue he V (jetSmul he hθ J))).trans
    (EventuallyEq.trans ?_ (coeFn_fieldMulL hκ (jetValue he V J)).symm)
  filter_upwards [coeFn_jetValue he (jetSmul he hθ J), coeFn_jetSmul he hθ J, coeFn_jetValue he J]
    with x h1 h2 h3
  by_cases hx : x ∈ K
  · rw [h1, h2, h3, hθ1 x hx, one_smul]
  · rw [h0 x hx, zero_apply, zero_apply]

omit [SigmaCompactSpace X] [BoundarylessManifold I X] [T2Space X] in
/-- The commutator is an essentially bounded field. -/
private theorem memLp_commutator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : Fin 4 → V →L[ℝ] V} (he : IsLocalFrameOn I E ∞ e univ)
    {S : X → V →L[ℝ] V} (hS : IsBoundedField e S)
    {β β' : X → V →L[ℝ] V} (hβ : MemLp β ∞ (frameVolume e)) (hβ' : MemLp β' ∞ (frameVolume e)) :
    MemLp (fun x => ∑ i, γ i ∘L frameDeriv e i S x + (β' x ∘L S x - S x ∘L β x)) ∞
      (frameVolume e) := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  have h1 : MemLp (fun x => β' x ∘L S x) ∞ (frameVolume e) := memLp_top_comp hβ' hS.memLp_top
  have h2 : MemLp (fun x => S x ∘L β x) ∞ (frameVolume e) := memLp_top_comp hS.memLp_top hβ
  have hd (i) : MemLp (fun x => γ i ∘L frameDeriv e i S x) ∞ (frameVolume e) := by
    have h1 : Continuous (frameDeriv e i S) :=
      continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hS.contMDiff
        (by simp)
    refine memLp_top_of_bound (continuous_const.clm_comp h1).aestronglyMeasurable (‖γ i‖ * C)
      (ae_of_all _ fun x => ?_)
    exact ((γ i).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((hC x).2 i) (norm_nonneg _))
  exact memLp_sum_add hd h1 h2

/-- **Fields which carry one operator to another off a compact set.** -/
theorem carries_of_isBoundedField {S : X → V →L[ℝ] V} (hS : IsBoundedField e S)
    {β β' : X → V →L[ℝ] V} (hβ : MemLp β ∞ (frameVolume e)) (hβ' : MemLp β' ∞ (frameVolume e))
    (hγ : ∀ x i v, γ i (S x v) = S x (γ i v)) (hK : IsCompact K)
    (h : ∀ x ∉ K, ∀ v, ∑ i, γ i (frameDeriv e i S x v) + β' x (S x v) = S x (β x v)) :
    Carries (jetValue he V) (jetValue he V) (fieldMulL (frameVolume e) S hS.memLp_top)
      (diracOperator he γ (fieldMulL (frameVolume e) β hβ))
      (diracOperator he γ (fieldMulL (frameVolume e) β' hβ'))
      (fieldMulL (frameVolume e) S hS.memLp_top) := by
  let κ (x : X) : V →L[ℝ] V :=
    ∑ i, γ i ∘L frameDeriv e i S x + (β' x ∘L S x - S x ∘L β x)
  have hκ : MemLp κ ∞ (frameVolume e) := memLp_commutator he hS hβ hβ'
  have hκv (x) (v : V) : κ x v =
      ∑ i, γ i (frameDeriv e i S x v) + (β' x (S x v) - S x (β x v)) := by
    simp [κ]
  have hκ0 (x) (hx : x ∉ K) : κ x = 0 := ContinuousLinearMap.ext fun v => by
    rw [hκv, ← add_sub_assoc, h x hx, sub_self, zero_apply]
  refine ⟨jetMul he hS, fun J => Lp.ext ?_, ?_⟩
  · filter_upwards [coeFn_jetValue he (jetMul he hS J), PropertyP.coeFn_jetMul he hS J,
      coeFn_fieldMulL hS.memLp_top (jetValue he V J), coeFn_jetValue he J] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  · refine (congrArg IsCompactOperator (funext fun J => Lp.ext ?_)).mp
      (isCompactOperator_fieldMulL_jetValue (he := he) hκ hK hκ0)
    have h1 := PropertyP.diracOperator_eq_add (γ := γ) (B := fieldMulL (frameVolume e) β hβ) J
    have h2 := PropertyP.diracOperator_eq_add (γ := γ) (B := fieldMulL (frameVolume e) β' hβ')
      (jetMul he hS J)
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h1, h2]
    filter_upwards [coeFn_fieldMulL hκ (jetValue he V J), coeFn_jetValue he J,
      coeFn_jetValue he (jetMul he hS J), PropertyP.coeFn_jetMul he hS J,
      Lp.coeFn_sub (diracOperator he γ 0 (jetMul he hS J) +
        fieldMulL (frameVolume e) β' hβ' (jetValue he V (jetMul he hS J)))
        (fieldMulL (frameVolume e) S hS.memLp_top (diracOperator he γ 0 J +
          fieldMulL (frameVolume e) β hβ (jetValue he V J))),
      Lp.coeFn_add (diracOperator he γ 0 (jetMul he hS J))
        (fieldMulL (frameVolume e) β' hβ' (jetValue he V (jetMul he hS J))),
      Lp.coeFn_add (diracOperator he γ 0 J) (fieldMulL (frameVolume e) β hβ (jetValue he V J)),
      PropertyP.coeFn_diracOperator_zero (γ := γ) J,
      PropertyP.coeFn_diracOperator_zero (γ := γ) (jetMul he hS J),
      coeFn_fieldMulL hβ (jetValue he V J),
      coeFn_fieldMulL hβ' (jetValue he V (jetMul he hS J)),
      coeFn_fieldMulL hS.memLp_top (diracOperator he γ 0 J +
        fieldMulL (frameVolume e) β hβ (jetValue he V J))]
      with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    rw [a1, a2, hκv, a5, Pi.sub_apply, a6, Pi.add_apply, a12, a7, Pi.add_apply, a8, a9, a10, a11,
      a3, a4, a2]
    simp only [map_add, map_sum, hγ, Finset.sum_add_distrib]
    abel

end Carries

section Conjugation

variable {w : X → ℍ[ℝ]} {ψ : X → ℝ} {K : Set X}

/-- Conjugation by `u`, cut off by `ψ`. -/
def cutConjugate {M : Type*} (ψ : M → ℝ) (u : M → ℍ[ℝ]) (x : M) :
    ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 := ψ x • conjugate u x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The derivative at a point depends on the function near this point. -/
private theorem frameDeriv_eq_of_eventuallyEq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : X → V} {x : X} (h : f =ᶠ[𝓝 x] g) {i : Fin 4} :
    frameDeriv e i f x = frameDeriv e i g x := by
  unfold frameDeriv
  rw [h.mfderiv_eq]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
private theorem contMDiffAt_conjugate {x : X} (hw : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x)
    (h0 : w x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) ∞ (conjugate w) x :=
  contMDiffAt_const.clm_comp ((PropertyP.contMDiffAt_twistForm hw h0).clm_comp contMDiffAt_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The derivative of the conjugation by `w` on forms with imaginary values. -/
private theorem toForm_frameDeriv_conjugate {x : X} (hw : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x)
    (h0 : w x ≠ 0) (i : Fin 4) (v : ImaginaryForm 4) :
    toForm (frameDeriv e i (conjugate w) x v) = frameDeriv e i (twistForm w) x (toForm v) := by
  have h1 := frameDeriv_clm_apply e i ((toForm (n := 4)).toContinuousLinearMap ∘L
    ContinuousLinearMap.apply ℝ (ImaginaryForm 4) v)
      ((contMDiffAt_conjugate hw h0).mdifferentiableAt (by simp))
  have h2 := frameDeriv_clm_apply e i (ContinuousLinearMap.apply ℝ FormSpace (toForm v))
    ((PropertyP.contMDiffAt_twistForm hw h0).mdifferentiableAt (by simp))
  refine h1.symm.trans (Eq.trans ?_ h2)
  exact congrArg (frameDeriv e i · x) (funext fun y => toForm_conjugate w y v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I X]
  [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- **Conjugation by a function without zeros near infinity** is a bounded field, if it is cut off
where the function is not smooth. -/
private theorem isBoundedField_cutConjugate (he : IsLocalFrameOn I E ∞ e univ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hw : ∀ x, (∀ᶠ y in 𝓝 x, ψ y = 0) ∨ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1)
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ∀ᶠ y in 𝓝 x, ψ y = 1) {C : ℝ}
    (hC : ∀ x ∉ K, ∀ i, ‖frameDeriv e i w x‖ ≤ C) : IsBoundedField e (cutConjugate ψ w) := by
  have h0 {x : X} (h : ‖w x‖ = 1) : w x ≠ 0 := norm_ne_zero_iff.1 (h ▸ one_ne_zero)
  have hs : ContMDiff I 𝓘(ℝ, ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) ∞ (cutConjugate ψ w) :=
    fun x => by
      rcases hw x with h | h
      · refine contMDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
        filter_upwards [h] with y hy
        rw [cutConjugate, hy, zero_smul]
      · exact (hψ x).smul (contMDiffAt_conjugate h.1 (h0 h.2))
  have hd (i) : Continuous (frameDeriv e i (cutConjugate ψ w)) :=
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hs (by simp)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hs.continuous.continuousOn
  choose D' hD' using fun i => hK.exists_bound_of_continuousOn (hd i).continuousOn
  have hc : ∀ x ∉ K, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 := fun x hx =>
    (hw x).resolve_left fun h => by
      have := h.self_of_nhds.symm.trans (hψK x hx).self_of_nhds
      exact zero_ne_one this
  have he (x) (hx : x ∉ K) : cutConjugate ψ w =ᶠ[𝓝 x] conjugate w := by
    filter_upwards [hψK x hx] with y hy
    rw [cutConjugate, hy, one_smul]
  have hb (x) (hx : x ∉ K) (v : ImaginaryForm 4) : ‖conjugate w x v‖ = ‖v‖ := by
    rw [← toForm.norm_map, toForm_conjugate, PropertyP.norm_twistForm_apply (hc x hx).2,
      toForm.norm_map]
  have hsum (i) : |D' i| ≤ ∑ i, |D' i| :=
    Finset.single_le_sum (f := fun i => |D' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h1 : 0 ≤ ∑ i, |D' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hs, 1 + |D| + 2 * |C| + ∑ i, |D' i|, fun x => ?_⟩
  by_cases hx : x ∈ K
  · refine ⟨(hD x hx).trans ?_, fun i => (hD' i x hx).trans ?_⟩
    · linarith [le_abs_self D, abs_nonneg C]
    · linarith [le_abs_self (D' i), hsum i, abs_nonneg C, abs_nonneg D]
  refine ⟨?_, fun i => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [(he x hx).self_of_nhds, hb x hx]
    exact le_mul_of_one_le_left (norm_nonneg v) (by linarith [abs_nonneg C, abs_nonneg D])
  · rw [frameDeriv_eq_of_eventuallyEq (he x hx)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [← toForm.norm_map, toForm_frameDeriv_conjugate (hc x hx).1 (h0 (hc x hx).2),
      ← toForm.norm_map v]
    refine ((frameDeriv e i (twistForm w) x).le_of_opNorm_le
      (PropertyP.norm_frameDeriv_twistForm_le (hc x hx).1 (hc x hx).2 i) _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [hC x hx i, le_abs_self C, abs_nonneg D]

omit [SigmaCompactSpace X] in
/-- **Conjugation carries one operator to another.** -/
private theorem carries_cutConjugate [SigmaCompactSpace X] (he : IsLocalFrameOn I E ∞ e univ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hw : ∀ x, (∀ᶠ y in 𝓝 x, ψ y = 0) ∨ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1)
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ∀ᶠ y in 𝓝 x, ψ y = 1) {C : ℝ}
    (hC : ∀ x ∉ K, ∀ i, ‖frameDeriv e i w x‖ ≤ C) {A B : Fin 4 → X → ℍ[ℝ]}
    (hAB : ∀ x ∉ K, ∀ i, B i x = PropertyP.gaugeTransform e (fun y => (w y)⁻¹) A i x)
    {β : X → FormSpace →L[ℝ] FormSpace}
    (hβ : ∀ x L v, β x (PropertyP.mapForm L v) = PropertyP.mapForm L (β x v))
    (hAi : ∀ x, ∀ v ∈ PropertyP.imaginaryForms,
      (deformationPotential he A x + β x) v ∈ PropertyP.imaginaryForms)
    (hBi : ∀ x, ∀ v ∈ PropertyP.imaginaryForms,
      (deformationPotential he B x + β x) v ∈ PropertyP.imaginaryForms)
    (hA : MemLp (imaginaryField fun x => deformationPotential he A x + β x) ∞ (frameVolume e))
    (hB : MemLp (imaginaryField fun x => deformationPotential he B x + β x) ∞ (frameVolume e))
    (hS : MemLp (cutConjugate ψ w) ∞ (frameVolume e)) :
    Carries (jetValue he (ImaginaryForm 4)) (jetValue he (ImaginaryForm 4))
      (fieldMulL (frameVolume e) _ hS)
      (diracOperator he imaginarySymbol (fieldMulL (frameVolume e) _ hA))
      (diracOperator he imaginarySymbol (fieldMulL (frameVolume e) _ hB))
      (fieldMulL (frameVolume e) _ hS) := by
  refine carries_of_isBoundedField
    (isBoundedField_cutConjugate he hψ hw hK hψK hC) hA hB (fun x i v => ?_) hK fun x hx v => ?_
  · refine toForm.injective ?_
    have h1 : deformationSymbol i (toForm (conjugate w x v)) =
        toForm (conjugate w x (imaginarySymbol i v)) := by
      rw [toForm_conjugate, toForm_conjugate, toForm_imaginarySymbol, valueSymbol_quaternion]
      exact PropertyP.deformationSymbol_mapForm _ i _
    rw [toForm_imaginarySymbol, valueSymbol_quaternion]
    simp only [cutConjugate, smul_apply, map_smul, h1]
  · have h1 : cutConjugate ψ w =ᶠ[𝓝 x] conjugate w := by
      filter_upwards [hψK x hx] with y hy
      rw [cutConjugate, hy, one_smul]
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 := (hw x).resolve_left fun h =>
      zero_ne_one (h.self_of_nhds.symm.trans (hψK x hx).self_of_nhds)
    have h3 : w x ≠ 0 := norm_ne_zero_iff.1 (h2.2 ▸ one_ne_zero)
    have h4 := PropertyP.deformation_twistForm_of_ne_zero he A h2.1 h3 (toForm v) 0
    have h5 : deformationPotential he (PropertyP.gaugeTransform e (fun y => (w y)⁻¹) A) x =
        deformationPotential he B x := by
      rw [PropertyP.deformationPotential_eq he B, PropertyP.deformationPotential_eq he
        (PropertyP.gaugeTransform e (fun y => (w y)⁻¹) A)]
      simp only [hAB x hx]
    refine toForm.injective ?_
    rw [h1.self_of_nhds]
    simp only [frameDeriv_eq_of_eventuallyEq h1]
    rw [h5] at h4
    simp only [Pi.zero_apply, map_zero, zero_add, Finset.sum_const_zero] at h4
    have h6 (P : X → FormSpace →L[ℝ] FormSpace) (a : ImaginaryForm 4)
        (h : P x (toForm a) ∈ PropertyP.imaginaryForms) :
        toForm (imaginaryField P x a) = P x (toForm a) := toForm_imaginaryPart h
    have h7 : β x (twistForm w x (toForm v)) = twistForm w x (β x (toForm v)) := hβ x _ _
    rw [map_add, map_sum, h6 _ _ (hBi x _ (conjugate w x v).2), toForm_conjugate,
      toForm_conjugate, h6 _ _ (hAi x _ v.2), add_apply, add_apply, map_add, ← h4, h7, ← add_assoc]
    simp only [toForm_imaginarySymbol, valueSymbol_quaternion,
      toForm_frameDeriv_conjugate h2.1 h3]

end Conjugation

section Model

open FarTopology.InstantonClosed InstantonFloer.Closed

variable {Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]} {u : X → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
private theorem contMDiffAt_inv {x : X} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x) (h0 : u x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (u y)⁻¹) x := by
  have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
    simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) h0)
  exact h1.comp_contMDiffAt hu

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The function `y / |y|` and its conjugate. -/
private theorem contMDiffAt_direction (hu : (∀ x, u x = ‖Λ x‖⁻¹ • Λ x) ∨
    ∀ x, u x = ‖Λ x‖⁻¹ • star (Λ x)) {x : X} (hx : Λ x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 := by
  have h1 (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => ‖Λ x‖⁻¹ • L (Λ x)) x :=
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul
      L.contDiff.contDiffAt).comp_contMDiffAt Λ.contMDiff.contMDiffAt
  have h2 : ‖Λ x‖⁻¹ * ‖Λ x‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  rcases hu with hu | hu
  · rw [show u = _ from funext hu]
    exact ⟨h1 (.id ℝ _), by rw [norm_smul, norm_inv, norm_norm, h2]⟩
  · rw [show u = _ from funext hu]
    exact ⟨h1 PropertyP.conjugation, by rw [norm_smul, norm_inv, norm_norm, norm_star, h2]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ X]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The logarithmic derivative of a function to the unit quaternions is imaginary. -/
private theorem re_inv_mul_frameDeriv {x : X} (hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (i : Fin 4) : ((u x)⁻¹ * frameDeriv e i u x).re = 0 := by
  have hx := h1.self_of_nhds
  have hinv : (u x)⁻¹ = star (u x) := inv_eq_of_mul_eq_one_left (by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hx]
    simp)
  have h := frameDeriv_fun_bilin e i (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hd hd
  have h0 : (fun y => (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (u y) (u y)) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) := h1.mono fun y hy => by
    show inner ℝ (u y) (u y) = 1
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h2 : inner ℝ (frameDeriv e i u x) (u x) + inner ℝ (u x) (frameDeriv e i u x) = 0 := by
    rw [frameDeriv_eq_of_eventuallyEq h0, frameDeriv_fun_const] at h
    exact h.symm
  rw [real_inner_comm, ← two_mul] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [Quaternion.inner_def, ← Quaternion.re_star, star_mul, star_star] at h3
  rw [hinv, PropertyP.re_mul_comm]
  exact h3

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I X] [SigmaCompactSpace X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- A connection which is the logarithmic derivative of `u` near infinity. -/
private theorem exists_isConnection (he : IsLocalFrameOn I E ∞ e univ)
    {O : Matrix (Fin 4) (Fin 4) ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hend : ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e i x) : ℍ[ℝ]) =
      ‖Λ x‖ • ∑ l, O i l • quaternionBasis l)
    (hu : (∀ x, u x = ‖Λ x‖⁻¹ • Λ x) ∨ ∀ x, u x = ‖Λ x‖⁻¹ • star (Λ x)) :
    ∃ (B : Fin 4 → X → ℍ[ℝ]) (C : ℝ),
      PropertyP.IsConnection I (1 : TrivialGroup X → ℍ[ℝ]) B ∧
      (∀ x i j k, |structureFunction he i j k x| ≤ C) ∧ (∀ i x, ‖B i x‖ ≤ C) ∧
      ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, B i x = (u x)⁻¹ * frameDeriv e i u x := by
  let φ : ContDiffBump (0 : ℍ[ℝ]) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let χ (x : X) : ℝ := 1 - φ (Λ x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := contMDiff_const.sub (φ.contDiff.comp_contMDiff Λ.contMDiff)
  have hχ1 (x : X) (hx : 1 ≤ ‖Λ x‖) : χ x = 1 := by
    have h1 : φ (Λ x) = 0 := φ.zero_of_le_dist (by
      rw [dist_zero_right]
      exact le_trans (by norm_num [φ]) hx)
    rw [show χ x = 1 - φ (Λ x) from rfl, h1, sub_zero]
  have hχ0 (x : X) (hx : Λ x = 0) : ∀ᶠ y in 𝓝 x, χ y = 0 := by
    have h1 : ∀ᶠ y in 𝓝 x, Λ y ∈ Metric.closedBall (0 : ℍ[ℝ]) (1 / 4) :=
      Λ.continuous.continuousAt.eventually
        (hx ▸ Metric.closedBall_mem_nhds (0 : ℍ[ℝ]) (by norm_num))
    filter_upwards [h1] with y hy
    rw [show χ y = 1 - φ (Λ y) from rfl, φ.one_of_mem_closedBall hy, sub_self]
  have hu0 {x : X} (hx : Λ x ≠ 0) : u x ≠ 0 :=
    norm_ne_zero_iff.1 ((contMDiffAt_direction hu hx).2 ▸ one_ne_zero)
  have hop {x : X} (hx : Λ x ≠ 0) : ∀ᶠ y in 𝓝 x, Λ y ≠ 0 :=
    Λ.continuous.continuousAt.eventually_ne hx
  let B (i : Fin 4) (x : X) : ℍ[ℝ] := χ x • ((u x)⁻¹ * frameDeriv e i u x)
  have hB : PropertyP.IsConnection I (1 : TrivialGroup X → ℍ[ℝ]) B := fun i => by
    refine ⟨fun x => ?_, fun x => ?_, isTwisted_trivialGroup _⟩
    · by_cases hx : Λ x = 0
      · refine contMDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
        filter_upwards [hχ0 x hx] with y hy
        show χ y • _ = (0 : ℍ[ℝ])
        rw [hy, zero_smul]
      · have h1 := (contMDiffAt_direction hu hx).1
        have h3 := contMDiffAt_frameDeriv
          ((contMDiff_totalSpace_of_isLocalFrameOn he i) x) h1
        exact (hχ x).smul (contDiff_mul.contDiffAt.comp_contMDiffAt
          ((contMDiffAt_inv h1 (hu0 hx)).prodMk_space h3))
    · by_cases hx : Λ x = 0
      · show (χ x • _ : ℍ[ℝ]).re = 0
        rw [(hχ0 x hx).self_of_nhds, zero_smul, Quaternion.re_zero]
      · show (χ x • ((u x)⁻¹ * frameDeriv e i u x)).re = 0
        rw [Quaternion.re_smul, re_inv_mul_frameDeriv
          ((contMDiffAt_direction hu hx).1.mdifferentiableAt (by simp))
          ((hop hx).mono fun y hy => (contMDiffAt_direction hu hy).2), smul_zero]
  have hB1 (x : X) (hx : 1 ≤ ‖Λ x‖) (i) : B i x = (u x)⁻¹ * frameDeriv e i u x := by
    show χ x • _ = _
    rw [hχ1 x hx, one_smul]
  let _ : MulAction (TrivialGroup X) RoundThree :=
    { smul := fun _ y => y
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨τ, R, j, h, hτ, hc, hj⟩ :=
    PropertyP.exists_isProductEnd_polar (G := TrivialGroup X) (e := e) Λ hO hend
  obtain ⟨C, hC⟩ := h.hasTranslations.exists_structureFunction_le he hc
  have hq := unitQuaternion_mem_gaugeGroup
  have hn (p) : ‖Λ (j p)‖ = Real.exp p.1 := by
    rw [hj, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hq.2, mul_one]
  obtain ⟨g, hg, hgu⟩ : ∃ g ∈ InstantonFloer.Closed.gaugeGroup RoundThree,
      ∀ p : ℝ × RoundThree, 0 < p.1 → u (j p) = g p.2 := by
    have h1 (p : ℝ × RoundThree) : ‖Λ (j p)‖⁻¹ • Λ (j p) = unitQuaternion p.2 := by
      rw [hn, hj, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    rcases hu with hu | hu
    · exact ⟨unitQuaternion, hq, fun p _ => (hu _).trans (h1 p)⟩
    · refine ⟨fun p => star (unitQuaternion p), star_mem_gaugeGroup hq, fun p _ => ?_⟩
      show _ = star (unitQuaternion p.2)
      rw [hu, ← h1, Quaternion.star_smul]
  have hg0 (y) : g y ≠ 0 := norm_ne_zero_iff.1 (hg.2 y ▸ one_ne_zero)
  have hb (i) : ∃ D, ∀ x, ‖B i x‖ ≤ D := by
    have h1 : Continuous fun y => ∑ l : Fin 3,
        R y l.succ i • PropertyP.gaugeTransform sphereModel.toFun g 0 l y := by
      refine continuous_finsetSum _ fun l _ => (h.contMDiff_turn l.succ i).continuous.smul ?_
      refine ((hg.1.continuous.inv₀ hg0).mul (continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn sphereModel.isFrame l).continuous hg.1
          (by simp))).congr fun y => ?_
      simp [PropertyP.gaugeTransform]
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
    obtain ⟨D', hD'⟩ := hc.exists_bound_of_continuousOn (hB i).1.continuous.continuousOn
    refine ⟨max D D', fun x => ?_⟩
    rcases le_or_gt (τ x) 1 with hx | hx
    · exact (hD' x hx).trans (le_max_right _ _)
    have hx0 : 0 < τ x := one_pos.trans hx
    obtain ⟨y, hy⟩ := h.exists_eq hx0
    have h2 : 1 ≤ ‖Λ x‖ := by
      rw [← hy, hn]
      exact Real.one_le_exp hx0.le
    have h3 := h.gaugeTransform_eq hg.1 hgu hx0 i
    have h4 : B i x = PropertyP.gaugeTransform e u 0 i x := by
      refine (hB1 x h2 i).trans ?_
      simp [PropertyP.gaugeTransform]
    rw [h4, h3]
    exact (hD _ (mem_univ _)).trans (le_max_left _ _)
  choose D hD using hb
  refine ⟨B, |C| + ∑ i, |D i|, hB, fun x i k l => (hC x i k l).trans ?_, fun i x =>
    (hD i x).trans ?_, hB1⟩
  · exact (le_abs_self C).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |D i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg C)))

/-- The deformation operator of a connection with a term of order zero, on forms with imaginary
values. -/
private theorem isFredholm_index_deformation {A : Fin 4 → X → ℍ[ℝ]}
    (ht : PropertyP.IsTwist e (1 : TrivialGroup X → ℍ[ℝ]))
    (hA : PropertyP.IsConnection I (1 : TrivialGroup X → ℍ[ℝ]) A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    {β : X → FormSpace →L[ℝ] FormSpace} (hβ : MemLp β ∞ (frameVolume e))
    (hβ' : PropertyP.IsTwistedField β (twistForm (1 : TrivialGroup X → ℍ[ℝ]))
      PropertyP.imaginaryForms (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms)
    (hP : MemLp (fun x => deformationPotential he A x + β x) ∞ (frameVolume e))
    (hPi : ∀ x, ∀ a ∈ PropertyP.imaginaryForms,
      (deformationPotential he A x + β x) a ∈ PropertyP.imaginaryForms)
    (hF : IsFredholm (PropertyP.deformationOperator ht hA hm +
      PropertyP.twistedField (frameVolume e) β hβ hβ' ∘L PropertyP.twistedValue
        (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms he)) :
    IsFredholm (diracOperator he imaginarySymbol (fieldMulL _ _ (memLp_imaginaryField hP))) ∧
      (diracOperator he imaginarySymbol
        (fieldMulL _ _ (memLp_imaginaryField hP))).toLinearMap.index =
      (PropertyP.deformationOperator ht hA hm + PropertyP.twistedField (frameVolume e) β hβ hβ' ∘L
        PropertyP.twistedValue (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms
          he).toLinearMap.index := by
  refine isFredholm_index_eq hP hPi (fun J => ?_) hF
  have h1 := PropertyP.coeFn_deformationOperator ht hA hm J
  have h2 := PropertyP.coeFn_twistedField hβ hβ' (PropertyP.twistedValue
    (twistForm (1 : TrivialGroup X → ℍ[ℝ])) PropertyP.imaginaryForms he J)
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [h1, h2, coeFn_jetValue he J.1] with x a1 a2 a3
  refine (congrArg₂ (· + ·) a1 (a2.trans (congrArg (β x) a3))).trans ?_
  rw [add_apply, ← add_assoc]

/-- The cut-off conjugation carries the operators of the model to one another. -/
private theorem carries_model (he : IsLocalFrameOn I E ∞ e univ) {w : X → ℍ[ℝ]} {ψ : X → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (h0 : ∀ᶠ x in 𝓝 (Λ.symm 0), ψ x = 0)
    (h1 : HasCompactSupport fun x => 1 - ψ x)
    (hw : ∀ x, Λ x ≠ 0 → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1) {C : ℝ}
    (hC : ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, ‖frameDeriv e i w x‖ ≤ C) {A B : Fin 4 → X → ℍ[ℝ]}
    (hAB : ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, B i x =
      PropertyP.gaugeTransform e (fun y => (w y)⁻¹) A i x)
    {β : X → FormSpace →L[ℝ] FormSpace}
    (hβ : ∀ x L v, β x (PropertyP.mapForm L v) = PropertyP.mapForm L (β x v))
    (hAi : ∀ x, ∀ v ∈ PropertyP.imaginaryForms,
      (deformationPotential he A x + β x) v ∈ PropertyP.imaginaryForms)
    (hBi : ∀ x, ∀ v ∈ PropertyP.imaginaryForms,
      (deformationPotential he B x + β x) v ∈ PropertyP.imaginaryForms)
    (hA : MemLp (imaginaryField fun x => deformationPotential he A x + β x) ∞ (frameVolume e))
    (hB : MemLp (imaginaryField fun x => deformationPotential he B x + β x) ∞ (frameVolume e)) :
    ∃ hS : MemLp (cutConjugate ψ w) ∞ (frameVolume e),
      Carries (jetValue he (ImaginaryForm 4)) (jetValue he (ImaginaryForm 4))
        (fieldMulL (frameVolume e) _ hS)
        (diracOperator he imaginarySymbol (fieldMulL (frameVolume e) _ hA))
        (diracOperator he imaginarySymbol (fieldMulL (frameVolume e) _ hB))
        (fieldMulL (frameVolume e) _ hS) := by
  have hK : IsCompact (Λ ⁻¹' Metric.closedBall 0 1 ∪ tsupport fun x => 1 - ψ x) :=
    (Λ.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)).union h1.isCompact
  have hψK (x) (hx : x ∉ Λ ⁻¹' Metric.closedBall 0 1 ∪ tsupport fun x => 1 - ψ x) :
      ∀ᶠ y in 𝓝 x, ψ y = 1 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (.inr h)] with y hy
    exact (sub_eq_zero.1 hy).symm
  have hΛ (x) (hx : x ∉ Λ ⁻¹' Metric.closedBall 0 1 ∪ tsupport fun x => 1 - ψ x) : 1 ≤ ‖Λ x‖ :=
    le_of_not_ge fun h => hx (.inl (mem_closedBall_zero_iff.2 h))
  have hw' (x) : (∀ᶠ y in 𝓝 x, ψ y = 0) ∨ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 := by
    by_cases hx : Λ x = 0
    · have h2 : Λ.symm 0 = x := hx ▸ Λ.symm_apply_apply x
      exact .inl (h2 ▸ h0)
    · exact .inr (hw x hx)
  have hb := isBoundedField_cutConjugate he hψ hw' hK hψK fun x hx => hC x (hΛ x hx)
  exact ⟨hb.memLp_top, carries_cutConjugate he hψ hw' hK hψK (fun x hx => hC x (hΛ x hx))
    (fun x hx => hAB x (hΛ x hx)) hβ hAi hBi hA hB hb.memLp_top⟩

/-- Conjugation does not depend on the norm. -/
private theorem conjugate_smul {X : Type*} {u : X → ℍ[ℝ]} {c : X → ℝ}
    (hc : ∀ x, c x = 0 → u x = 0) :
    conjugate (fun x => c x • u x) = conjugate u := by
  funext x
  refine ContinuousLinearMap.ext fun a => toForm.injective ?_
  rw [toForm_conjugate, toForm_conjugate]
  ext i : 1
  simp only [PropertyP.twistForm_apply]
  by_cases h : c x = 0
  · simp [h, hc x h]
  · rw [smul_inv₀, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ h,
      one_smul]

/-- **The operators of the model.** -/
theorem exists_pointModel (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]) {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hend : ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e i x) : ℍ[ℝ]) =
      ‖Λ x‖ • ∑ l, O i l • quaternionBasis l)
    {u : X → ℍ[ℝ]} {s : ℤ} (hu : (∀ x, u x = Λ x) ∧ s = 1 ∨ (∀ x, u x = star (Λ x)) ∧ s = -1)
    {ψ : X → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (h0 : ∀ᶠ x in 𝓝 (Λ.symm 0), ψ x = 0)
    (h1 : HasCompactSupport fun x => 1 - ψ x) :
    ∃ (β₀ β₁ : X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) (h₀ : MemLp β₀ ∞ (frameVolume e))
      (h₁ : MemLp β₁ ∞ (frameVolume e)) (hY : MemLp (cutConjugate ψ u) ∞ (frameVolume e))
      (hY' : MemLp (cutConjugate ψ fun x => (u x)⁻¹) ∞ (frameVolume e)),
      let D₀ := diracOperator he imaginarySymbol (fieldMulL (frameVolume e) β₀ h₀)
      let D₁ := diracOperator he imaginarySymbol (fieldMulL (frameVolume e) β₁ h₁)
      IsFredholm D₀ ∧ IsFredholm D₁ ∧ D₁.toLinearMap.index = D₀.toLinearMap.index + 8 * s ∧
        Carries (jetValue he (ImaginaryForm 4)) (jetValue he (ImaginaryForm 4))
          (fieldMulL (frameVolume e) _ hY) D₁ D₀ (fieldMulL (frameVolume e) _ hY) ∧
        Carries (jetValue he (ImaginaryForm 4)) (jetValue he (ImaginaryForm 4))
          (fieldMulL (frameVolume e) _ hY') D₀ D₁ (fieldMulL (frameVolume e) _ hY') := by
  have ht := isTwist_trivialGroup (I := I) e
  obtain ⟨β, hβ, hβ', hβc, hM⟩ :=
    PropertyP.exists_forall_index_deformationOperator_eq Λ he ht hO hend
  -- the function of norm one
  let w (x : X) : ℍ[ℝ] := ‖Λ x‖⁻¹ • u x
  have hw : (∀ x, w x = ‖Λ x‖⁻¹ • Λ x) ∧ s = 1 ∨ (∀ x, w x = ‖Λ x‖⁻¹ • star (Λ x)) ∧ s = -1 :=
    hu.imp (fun h => ⟨fun x => congrArg (‖Λ x‖⁻¹ • ·) (h.1 x), h.2⟩)
      fun h => ⟨fun x => congrArg (‖Λ x‖⁻¹ • ·) (h.1 x), h.2⟩
  have hw' := hw.imp (fun h => h.1) fun h => h.1
  obtain ⟨B, C, hB, hC, hBC, hBw⟩ := exists_isConnection he hO hend hw'
  have hA : PropertyP.IsConnection I (1 : TrivialGroup X → ℍ[ℝ]) (0 : Fin 4 → X → ℍ[ℝ]) :=
    PropertyP.isConnection_zero I
  have hmA := PropertyP.memLp_top_deformationPotential (he := he) (A := 0)
    (fun i => (hA i).1.continuous) hC (K := 0) fun i x => by simp
  have hmB := PropertyP.memLp_top_deformationPotential (he := he) (fun i => (hB i).1.continuous) hC
    hBC
  obtain ⟨hF, hF', hI⟩ := hM hA hB hmA hmB (u := w) (s := s) (fun x _ i => rfl)
    (fun x hx i => by
      refine (hBw x hx i).trans ?_
      simp [PropertyP.gaugeTransform]) hw
  have him {A : Fin 4 → X → ℍ[ℝ]} (hA : PropertyP.IsConnection I (1 : TrivialGroup X → ℍ[ℝ]) A)
      (x) (v) (hv : v ∈ PropertyP.imaginaryForms) :
      (deformationPotential he A x + β x) v ∈ PropertyP.imaginaryForms :=
    add_mem ((ht.isTwistedField_deformationPotential hA).mem x v hv) (hβ'.mem x v hv)
  have hP : MemLp (fun x => deformationPotential he 0 x + β x) ∞ (frameVolume e) :=
    memLp_add (V := FormSpace →L[ℝ] FormSpace) hmA hβ
  have hP' : MemLp (fun x => deformationPotential he B x + β x) ∞ (frameVolume e) :=
    memLp_add (V := FormSpace →L[ℝ] FormSpace) hmB hβ
  obtain ⟨e₀, i₀⟩ := isFredholm_index_deformation ht hA hmA hβ hβ' hP (him hA) hF
  obtain ⟨e₁, i₁⟩ := isFredholm_index_deformation ht hB hmB hβ hβ' hP' (him hB) hF'
  have hu0 (x) (hx : Λ x = 0) : u x = 0 := by
    rcases hu with h | h <;> simp [h.1, hx]
  have hcu : cutConjugate ψ u = cutConjugate ψ w := by
    funext x
    rw [cutConjugate, cutConjugate, conjugate_smul fun x hx => hu0 x (by simpa using hx)]
  have hcu' : (cutConjugate ψ fun x => (u x)⁻¹) = cutConjugate ψ fun x => (w x)⁻¹ := by
    funext x
    have h2 : (fun x => (w x)⁻¹) = fun x => ‖Λ x‖ • (u x)⁻¹ := funext fun x => by
      show (‖Λ x‖⁻¹ • u x)⁻¹ = _
      rw [smul_inv₀, inv_inv]
    rw [cutConjugate, cutConjugate, h2, conjugate_smul fun x hx => by
      rw [hu0 x (by simpa using hx), inv_zero]]
  have hd {x} (hx : 1 ≤ ‖Λ x‖) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x ∧ ‖w x‖ = 1 ∧ w x ≠ 0 := by
    have h2 := contMDiffAt_direction hw' (norm_pos_iff.1 (one_pos.trans_le hx))
    exact ⟨h2.1.mdifferentiableAt (by simp), h2.2, norm_ne_zero_iff.1 (h2.2 ▸ one_ne_zero)⟩
  have hwC (x) (hx : 1 ≤ ‖Λ x‖) (i) : ‖frameDeriv e i w x‖ ≤ C := by
    have h2 := hBC i x
    rwa [hBw x hx, norm_mul, norm_inv, (hd hx).2.1, inv_one, one_mul] at h2
  obtain ⟨hS, hS1⟩ := carries_model (w := w) he hψ h0 h1 (fun x hx => contMDiffAt_direction hw' hx)
    hwC (A := B) (B := 0) (fun x hx i => by
      have h2 := (hd hx).2.2
      rw [PropertyP.gaugeTransform, PropertyP.frameDeriv_inv (hd hx).1 h2, hBw x hx, inv_inv,
        mul_neg, mul_inv_cancel_left₀ h2, ← mul_assoc, mul_inv_cancel_left₀ h2, add_neg_cancel]
      rfl) hβc (him hB) (him hA) (memLp_imaginaryField hP') (memLp_imaginaryField hP)
  obtain ⟨hS', hS1'⟩ := carries_model (w := fun x => (w x)⁻¹) he hψ h0 h1 (fun x hx => by
      have h2 := contMDiffAt_direction hw' hx
      refine ⟨contMDiffAt_inv h2.1 (norm_ne_zero_iff.1 (h2.2 ▸ one_ne_zero)), ?_⟩
      rw [norm_inv, h2.2, inv_one]) (C := C) (fun x hx i => by
      rw [PropertyP.frameDeriv_inv (hd hx).1 (hd hx).2.2, norm_neg, norm_mul, norm_mul, norm_inv,
        (hd hx).2.1, inv_one, one_mul, mul_one]
      exact hwC x hx i) (A := 0) (B := B) (fun x hx i => by
      rw [hBw x hx]
      simp [PropertyP.gaugeTransform]) hβc (him hA) (him hB) (memLp_imaginaryField hP)
    (memLp_imaginaryField hP')
  rw [hcu, hcu']
  exact ⟨_, _, memLp_imaginaryField hP, memLp_imaginaryField hP', hS, hS', e₀, e₁,
    i₁.trans (hI.trans (congrArg (· + 8 * s) i₀.symm)), hS1, hS1'⟩

end Model

end FurtherProofs.InstantonKnot
