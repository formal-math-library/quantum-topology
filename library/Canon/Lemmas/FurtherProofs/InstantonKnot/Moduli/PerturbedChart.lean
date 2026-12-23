/-
Charts of the small solutions of a family with smooth perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SecondOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.StrongZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.OtherMetric

/-!
# The small solutions of a perturbed family near a regular solution

In a family of metrics and smooth perturbations on a closed four-manifold the equation of
anti-self-duality with gauge fixing is of class `C²` on one-forms of class `L²_1`, and it is smooth
on those of class `L²_2`.  Near a regular solution the small solutions of class `L²_1` are small in
`L²_2`.  So they are parametrised by a ball.

## Main results

* `FurtherProofs.InstantonKnot.IsRegularRestriction.exists_isZeroChart`: zeros of a map of class
  `C²` whose restriction to smaller spaces is smooth.
* `FurtherProofs.InstantonKnot.exists_isZeroChart_of_prod`: the same with parameters.
* `FurtherProofs.InstantonKnot.Family.exists_isZeroChart`: the small solutions near a regular one.
-/

open scoped Manifold ContDiff NNReal
open Set MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {X X' Y Y' : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [CompleteSpace X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] {i : X' →L[ℝ] X}
  {j : Y' →L[ℝ] Y} {D : X →L[ℝ] Y} {f : X → Y} {Φ : X' → Y'} {k : ℕ}

/-- **The small zeros near a regular zero** of a map of class `C²` are parametrised by a ball if its
restriction to smaller spaces is smooth. -/
theorem IsRegularRestriction.exists_isZeroChart
    (h : IsRegularRestriction i j D (fderiv ℝ Φ 0)) (hf : HasStrictFDerivAt f D 0)
    (hΦ : ContDiff ℝ ∞ Φ) (hfΦ : ∀ x, j (Φ x) = f (i x)) (h0 : f 0 = 0) (hs : Function.Surjective D)
    [FiniteDimensional ℝ D.ker] (hk : finrank ℝ D.ker = k) :
    ∃ r > 0, ∃ g : EuclideanSpace ℝ (Fin k) → X, IsZeroChart (fun x => f x = 0) univ r g := by
  have : FiniteDimensional ℝ (fderiv ℝ Φ 0).ker := h.kerEquiv.symm.finiteDimensional
  exact FurtherProofs.InstantonKnot.exists_isZeroChart hΦ h.injective_left
    (fun x => (map_eq_zero_iff j h.injective_right).symm.trans (Eq.congr_left (hfΦ x))) h0
    (fun U hU => (h.eventually_exists (.of_finiteDimensional _) hs hf
      (hΦ.contDiffAt.hasStrictFDerivAt (by simp)) hfΦ hU).mono
        fun x hx hx0 => (hx hx0).imp fun _ h => ⟨h.1, h.2.1⟩)
    (h.surjective hs) (h.kerEquiv.finrank_eq.trans hk) Filter.univ_mem

/-- The same for a map `f` on the pairs of a parameter and a vector, where `L` is the derivative of
`f` and is regular in the direction of the vectors. -/
theorem exists_isZeroChart_of_prod {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [CompleteSpace Λ] {f : Λ × X → Y} {Φ : Λ × X' → Y'} (hf : ContDiff ℝ 2 f) (hΦ : ContDiff ℝ ∞ Φ)
    (hfΦ : ∀ l x, j (Φ (l, x)) = f (l, i x)) (h0 : f 0 = 0) {L : Λ × X →L[ℝ] Y × Unit}
    (hL : ∀ v, fderiv ℝ f 0 v = (L v).1) (hs : Function.Surjective L)
    [FiniteDimensional ℝ L.ker] (hk : finrank ℝ L.ker = k) (hi : Function.Injective i)
    (hj : Function.Injective j) (hj' : DenseRange j)
    (h : ∀ x y, (L (0, x)).1 = j y → ∃ x', i x' = x) :
    ∃ r > 0, ∃ g : EuclideanSpace ℝ (Fin k) → Λ × X, IsZeroChart (fun x => f x = 0) univ r g := by
  let ι := (ContinuousLinearMap.id ℝ Λ).prodMap i
  have hfΦ' (x : Λ × X') : j (Φ x) = f (ι x) := hfΦ x.1 x.2
  have hD : (fderiv ℝ f 0).ker = L.ker := by
    ext v
    simp [hL, Prod.ext_iff]
  have : FiniteDimensional ℝ (fderiv ℝ f 0).ker := hD ▸ ‹FiniteDimensional ℝ L.ker›
  have h1 : HasStrictFDerivAt f (fderiv ℝ f 0) 0 := hf.contDiffAt.hasStrictFDerivAt (by simp)
  have h2 (x : Λ × X') : j (fderiv ℝ Φ 0 x) = fderiv ℝ f 0 (ι x) := by
    have h3 : HasFDerivAt f (fderiv ℝ f 0) (ι 0) := by
      rw [map_zero]
      exact h1.hasFDerivAt
    exact congrArg (fun L => L x) ((j.hasFDerivAt.comp (0 : Λ × X')
      (hΦ.differentiable (by simp) 0).hasFDerivAt).unique
        ((h3.comp (0 : Λ × X') ι.hasFDerivAt).congr_of_eventuallyEq (.of_forall hfΦ')))
  refine IsRegularRestriction.exists_isZeroChart (i := ι) (j := j)
    ⟨Function.injective_id.prodMap hi, hj, hj', h2, fun {x y} hxy => ?_⟩ h1 hΦ hfΦ' h0
    (fun y => (hs (y, ())).imp fun v hv => (hL v).trans (congrArg Prod.fst hv)) (hD ▸ hk)
  obtain ⟨x', hx'⟩ := h x.2 (y - fderiv ℝ Φ 0 (x.1, 0)) <| by
    rw [← hL, map_sub, h2, ← hxy, ← map_sub]
    exact congrArg _ (Prod.ext (sub_self _).symm (by simp [ι]))
  exact ⟨(x.1, x'), Prod.ext rfl hx'⟩

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {g g' : Λ → (M → ImaginaryForm 4) → M → FormSpace}

/-- The family `g` of operators is of class `C²` on one-forms of class `L²_1`, and on those of class
`L²_2` it is smooth, with values of class `L²_1`. -/
private def IsSmoothOn (F : QuaternionBundle T)
    (g : Λ → (M → ImaginaryForm 4) → M → FormSpace) : Prop :=
  ∃ (R : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume)
    (Ψ : Λ × F.imaginaryForms.secondJets → F.imaginaryValues.jets), ContDiff ℝ 2 R ∧
    ContDiff ℝ ∞ Ψ ∧
    (∀ l J, F.imaginaryValues.jetValue (Ψ (l, J)) = R (l, F.imaginaryForms.toJet J)) ∧
    ∀ (l : Λ) (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
      Represents (R (l, J)) (g l w)

namespace IsSmoothOn

private theorem congr (h : IsSmoothOn F g)
    (hg : ∀ l w, F.imaginaryForms.IsSmooth w → g l w = g' l w) : IsSmoothOn F g' :=
  h.imp fun _ hR => hR.imp fun _ hΨ => ⟨hΨ.1, hΨ.2.1, hΨ.2.2.1, fun l J w hJ =>
    hg l w hJ.isSmooth ▸ hΨ.2.2.2 l J w hJ⟩

private theorem add (h : IsSmoothOn F g) (h' : IsSmoothOn F g') :
    IsSmoothOn F fun l w => g l w + g' l w := by
  obtain ⟨R, Ψ, h1, h2, h3, h4⟩ := h
  obtain ⟨R', Ψ', h1', h2', h3', h4'⟩ := h'
  exact ⟨_, _, h1.add h1', h2.add h2', fun l J => (map_add _ _ _).trans
    (congrArg₂ (· + ·) (h3 l J) (h3' l J)), fun l J w hJ => (h4 l J w hJ).add (h4' l J w hJ)⟩

private theorem smul (h : IsSmoothOn F g) {c : Λ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsSmoothOn F fun l w => c l • g l w := by
  obtain ⟨R, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨fun x => c x.1 • R x, fun x => c x.1 • Ψ x,
    ((hc.of_le ENat.LEInfty.out).comp contDiff_fst).smul h1, (hc.comp contDiff_fst).smul h2,
    fun l J => (map_smul _ _ _).trans (congrArg (c l • ·) (h3 l J)),
    fun l J w hJ => (h4 l J w hJ).smul (c l)⟩

private theorem zero : IsSmoothOn F (0 : Λ → (M → ImaginaryForm 4) → M → FormSpace) :=
  ⟨0, 0, contDiff_const, contDiff_const, fun _ _ => map_zero _, fun _ _ _ _ => by
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
    exact (congrArg toForm hx).trans (map_zero toForm)⟩

private theorem sum {ι : Type*} (s : Finset ι)
    {g : ι → Λ → (M → ImaginaryForm 4) → M → FormSpace} (h : ∀ i, IsSmoothOn F (g i)) :
    IsSmoothOn F fun l w => ∑ i ∈ s, g i l w := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i).add ih

private theorem comp_add (h : IsSmoothOn F g) (l₀ : Λ) : IsSmoothOn F fun l => g (l₀ + l) := by
  obtain ⟨R, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨fun x => R (l₀ + x.1, x.2), fun x => Ψ (l₀ + x.1, x.2), by fun_prop, by fun_prop,
    fun l => h3 (l₀ + l), fun l => h4 (l₀ + l)⟩

end IsSmoothOn

variable [I.Boundaryless] [T2Space M] [CompactSpace M] {A : M → FormSpace} {C D k : ℝ≥0}

/-- Smooth perturbations. -/
private theorem isSmoothOn_term {Q : Perturbation F} (hQ : Q.IsSmoothTerm)
    (hA : F.IsConnection A) (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hC : F.imaginaryForms.IsEmbedded C) :
    IsSmoothOn F fun (_ : Λ) w => Q.toFun (A + fun y => toForm (w y)) := by
  obtain ⟨t, ht⟩ : ∃ t : F.imaginaryValues.jets,
      F.imaginaryValues.IsJet t.1 fun x => imaginaryPart (Q.toFun A x) :=
    (QuaternionBundle.isParallel_imaginaryPart_values.isSmooth (Q.isSmooth hA)).exists_isJet
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨Ψ, hΨ, h⟩ := hQ.exists_contDiff hA hk hC
  refine ⟨fun x => F.imaginaryValues.jetValue t + Q.jetMap hA hC x.2, fun x => t + Ψ x.2,
    contDiff_const.add ((Perturbation.contDiff_two_jetMap hA hC).comp contDiff_snd),
    contDiff_const.add (hΨ.comp contDiff_snd),
    fun l J => (map_add _ _ _).trans (congrArg (_ + ·) (h J)), fun l J w hJ => ?_⟩
  have h1 : Represents (F.imaginaryValues.jetValue t) (Q.toFun A) :=
    ht.fst_ae_eq.mono fun x hx => (congrArg toForm hx).trans
      (toForm_imaginaryPart fun i => Q.re_eq_zero x i hA)
  exact (h1.add (Perturbation.toForm_jetMap hA hC hJ)).mono fun x hx =>
    hx.trans (add_sub_cancel _ _)

/-- The equation of anti-self-duality with gauge fixing for the metrics of a family. -/
private theorem isSmoothOn_equation [FiniteDimensional ℝ Λ] (P : Family F Λ)
    (hA : F.theory.IsField A) (hb : F.imaginaryForms.IsBounded fun x => imaginaryPart (A x))
    (hC : F.imaginaryForms.IsEmbedded C) (hD : IsSobolevPiece I T.frame univ D) :
    IsSmoothOn F fun (l : Λ) w x => F.theory.equation (P.metric l) (A + fun y => toForm (w y)) x +
      F.theory.fixing (P.metric l) A (fun y => toForm (w y)) x := by
  obtain ⟨R, hR, hRw⟩ := P.exists_contDiff_equation hA hC
  have hG := P.isSmoothFamily_metric
  obtain ⟨β, h1, h2, h3⟩ := QuaternionBundle.exists_isFieldFamily_deformation hG isCompact_univ
    (fun _ x hx => absurd (mem_univ x) hx) (A := fun _ => A) hA.1.1.isSmoothFamily (fun _ => hA.1)
    hA.1 fun _ _ _ => rfl
  have h4 : F.imaginaryForms.IsFieldFamily F.imaginaryForms univ
      fun l x => changeForm ((P.metric l).toFun x) - .id ℝ _ :=
    ⟨isCompact_univ, fun _ x hx => absurd (mem_univ x) hx, fun hw =>
      ((F.isFieldFamily_changeForm hG).isSmoothFamily hw).sub hw.isSmoothFamily⟩
  have h5 : F.imaginaryValues.IsSmoothFamily univ
      fun l x => imaginaryPart (F.theory.equation (P.metric l) A x) :=
    QuaternionBundle.isParallel_imaginaryPart_values.isSmoothFamily
      (QuaternionBundle.isSmoothFamily_equation hG hA.1.1)
  obtain ⟨m, hm, hmw⟩ := MetricBundle.IsFieldFamily.exists_contDiff_quadratic hD
    F.isParallelPairing_imaginaryBracket h5 (K := univ) (fun _ x hx => absurd (mem_univ x) hx)
    h1 h2 h4
  refine ⟨R, fun x => QuaternionBundle.isParallelSymbol_imaginarySymbol.secondPolynomial
    F.isParallelPairing_imaginaryBracket hD hb x.2 + m x, hR.of_le ENat.LEInfty.out,
    ((IsParallelSymbol.contDiff_secondPolynomial ..).fun_comp contDiff_snd).add hm, fun l J => ?_, hRw⟩
  refine MetricBundle.secondJets_induction (P := fun J => F.imaginaryValues.jetValue
    (QuaternionBundle.isParallelSymbol_imaginarySymbol.secondPolynomial
      F.isParallelPairing_imaginaryBracket hD hb J + m (l, J)) = R (l, F.imaginaryForms.toJet J))
    (isClosed_eq ?_ (hR.continuous.comp (by fun_prop))) (fun J w _ hJ =>
      Represents.eq (g := fun x => F.theory.equation (P.metric l) (A + fun y => toForm (w y)) x +
        F.theory.fixing (P.metric l) A (fun y => toForm (w y)) x) ?_ (hRw l _ w hJ.fst)) J
  · exact F.imaginaryValues.jetValue.continuous.comp
      ((IsParallelSymbol.contDiff_secondPolynomial ..).continuous.add
        (hm.continuous.comp (by fun_prop)))
  · rw [map_add]
    have hw := hJ.fst.isSmooth
    have hw' := (QuaternionBundle.isConnection_toForm hw).1
    filter_upwards [IsParallelSymbol.coeFn_jetValue_secondPolynomial
        QuaternionBundle.isParallelSymbol_imaginarySymbol F.isParallelPairing_imaginaryBracket hD hb
        hJ, hmw l J w hJ,
      Lp.coeFn_add (F.imaginaryValues.jetValue
        (QuaternionBundle.isParallelSymbol_imaginarySymbol.secondPolynomial
          F.isParallelPairing_imaginaryBracket hD hb J)) (F.imaginaryValues.jetValue (m (l, J)))]
      with x e1 e2 e3
    have e4 : w x + (changeForm ((P.metric l).toFun x) - .id ℝ _) (w x) =
        changeForm ((P.metric l).toFun x) (w x) := add_sub_cancel _ _
    have e5 : (P.metric l).components (fun y => toForm (w y)) x =
        toForm (changeForm ((P.metric l).toFun x) (w x)) :=
      PiLp.ext fun i => (toForm_changeForm _ _ i).symm
    have e6 := F.deformation_toForm (hA.1.2 x) (hw.isDiffAt x)
    rw [e3, Pi.add_apply, e1, e2, QuaternionBundle.equation_add_fixing (P.metric l)
      (hA.1.1.isSmoothAt x) (hw'.isSmoothAt x), h3 l w x hw, e4, e5, e6,
      ← QuaternionBundle.toForm_imaginaryPart_equation _ hA.1, ← toForm_imaginaryBracket]
    simp only [← toForm.map_add, ← toForm.map_smul, imaginaryPart_toForm,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
    refine congrArg toForm ?_
    module

namespace Family

variable [FiniteDimensional ℝ Λ] {P : Family F Λ} {z : Λ × (M → FormSpace)}

/-- The equation with gauge fixing near a field. -/
private theorem isSmoothOn_sliceEquation (hP : P.fixedTerm.IsSmoothTerm)
    (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) (hz : F.theory.IsField z.2)
    (hC : F.imaginaryForms.IsEmbedded C) (hD : IsSobolevPiece I T.frame univ D) :
    IsSmoothOn F fun (l : Λ) w => (P.problem fun _ _ => ()).sliceEquation (z.1 + l, z.2)
      (0, fun y => toForm (w y)) := by
  obtain ⟨κ, hκ⟩ := hz.1.1.exists_orderSize_le 1
  have hb := hz.1.isSmooth_imaginaryPart.isBounded (HasCompactSupport.of_compactSpace _)
  have h (m : P.Index) := (isSmoothOn_term (Λ := Λ) (hP' m) hz.1 hκ hC).smul
    (P.contDiff_coefficient m)
  refine (((isSmoothOn_equation P hz hb hC hD).add ((isSmoothOn_term hP hz.1 hκ hC).add
    (IsSmoothOn.sum Finset.univ h))).comp_add z.1).congr fun l w _ => funext fun x => ?_
  refine Eq.trans ?_ ((P.problem fun _ _ => ()).sliceEquation_add z l _ x).symm
  exact (add_right_comm _ _ _).trans (congrArg (_ + · + _) (congrArg
    (P.fixedTerm.toFun (z.2 + fun y => toForm (w y)) x + ·) (Finset.sum_apply x _ _)))

variable {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}

omit [FiniteDimensional ℝ Λ] in
/-- **Regularity of order two** of the linearised problem in the direction of the forms. -/
private theorem exists_toJet_eq (hz : F.theory.IsField z.2)
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) {J : F.imaginaryForms.jets}
    {J' : F.imaginaryValues.jets} (h : (L (0, J)).1 = F.imaginaryValues.jetValue J') :
    ∃ K, F.imaginaryForms.toJet K = J := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation z.1
  exact Perturbation.exists_toJet_eq (P := Q) (G := P.metric z.1) hz.1
    (D := .fst ℝ _ _ ∘L L ∘L .inr ℝ _ _) (fun J w hJ => toForm_linearization hQ hz.1 hL hJ) h

/-- **The small solutions near a regular solution** of a family of metrics with smooth perturbations
are parametrised by a ball. -/
theorem exists_isZeroChart (hP : P.fixedTerm.IsSmoothTerm) (hP' : ∀ m, (P.localTerm m).IsSmoothTerm)
    (hz : (P.problem fun _ _ => ()).IsSolution z)
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) (hs : Function.Surjective L)
    [FiniteDimensional ℝ L.ker] {k : ℕ} (hk : finrank ℝ L.ker = k) :
    ∃ r > 0, ∃ j : EuclideanSpace ℝ (Fin k) → Λ × F.imaginaryForms.jets,
      IsZeroChart (fun x => ∃ w, P.IsSmallSolution z x w) univ r j := by
  obtain ⟨_, hS⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have hA := hz.isField
  obtain ⟨R, Ψ, hR, hΨ, hΨR, hRw⟩ := isSmoothOn_sliceEquation hP hP' hA hC hS
  have h1 := eq_zero_iff_isSmallSolution hA hC hR.continuous hRw
  have h2 := apply_eq_linearization hA.1.1 hRw (hR.differentiable (by simp) 0).hasFDerivAt hL
  have h3 := exists_isZeroChart_of_prod hR hΨ hΨR ((h1 0).2 ⟨0, isSmallSolution_zero hz⟩) h2 hs hk
    F.imaginaryForms.injective_toJet F.imaginaryValues.injective_jetValue
    F.imaginaryValues.denseRange_jetValue fun J J' => exists_toJet_eq hA hL
  rwa [funext fun x => propext (h1 x)] at h3

end Family

end FurtherProofs.InstantonKnot
