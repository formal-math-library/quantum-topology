/-
Regularity of order two of linearised equations for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Represents
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.TermDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Conditions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySubbundles
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AdjointBound

/-!
# Regularity of order two for another metric

The linearised equation of anti-self-duality with gauge fixing for another metric is an operator of
Dirac type on the one-forms in the frames of this metric.  So a one-form of class `L²_1` with an
image of class `L²_1` is of class `L²_2`, also for the given metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_toJet_eq`: regularity for operators of Dirac
  type in the frames of another metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_toForm`: the linearised equation in
  terms of one-forms with imaginary values.
* `FurtherProofs.InstantonKnot.Perturbation.exists_toJet_eq`: regularity for the linearised
  equation on a closed manifold.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

namespace MetricBundle

variable {n : ℕ} {T T₁ : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F₁ : MetricBundle T₁ V}
  {F' : MetricBundle T W} {F₁' : MetricBundle T₁ W} {Y : M → V ≃L[ℝ] V} {C C' : ℝ≥0}
  {γ : Fin n → V →L[ℝ] W} {P : V →ₗ[ℝ] V →ₗ[ℝ] W} {a : M → V} {τ : M → ℝ} {N N' : ℝ}

variable [BoundarylessManifold I M] [T2Space M]

/-- Sections of class `L²_2` for two metrics. -/
private theorem exists_secondJets_symm (hY : IsJetField F F₁ (fun x => (Y x : V →L[ℝ] V)) C)
    (hY' : IsSecondJetField F₁ F (fun x => ((Y x).symm : V →L[ℝ] V)) C) :
    ∃ Φ : F.jets →L[ℝ] F₁.jets, (∀ (J : F.jets) w, F.IsJet J.1 w →
        F₁.IsJet (Φ J).1 fun x => Y x (w x)) ∧
      ∀ (J : F.jets) (L : F₁.secondJets), F₁.toJet L = Φ J → ∃ L', F.toJet L' = J := by
  obtain ⟨Φ, -, -, h1, h2, -⟩ := hY.exists_jetEquiv hY'.toIsJetField
    (fun x p => (Y x).symm_apply_apply p) fun x p => (Y x).apply_symm_apply p
  obtain ⟨Φ', -, h3⟩ := hY'.exists_secondJetMap
  refine ⟨Φ, h1, fun J L hL => ⟨Φ' L, ?_⟩⟩
  have h4 (L : F₁.secondJets) : F.toJet (Φ' L) = Φ.symm (F₁.toJet L) := by
    refine secondJets_induction (P := fun L => F.toJet (Φ' L) = Φ.symm (F₁.toJet L))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun L w _ hw => ?_) L
    exact Subtype.ext ((h3 L w hw).fst.eq (h2 (F₁.toJet L) w hw.fst))
  rw [h4, hL]
  exact Φ.symm_apply_apply J

omit [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ V] in
/-- The images of sections which are bounded with their covariant derivatives. -/
private theorem isBounded_apply (ha : F.IsBounded a)
    (hY : IsJetField F F₁ (fun x => (Y x : V →L[ℝ] V)) C) : F₁.IsBounded fun x => Y x (a x) := by
  obtain ⟨B, hB⟩ := ha.exists_bound
  refine ⟨hY.isSmooth ha.isSmooth, C * (B + B), fun x => ⟨?_, ?_⟩⟩
  · refine ((Y x : V →L[ℝ] V).le_of_opNorm_le (hY.norm_le x) _).trans
      (mul_le_mul_of_nonneg_left ?_ C.2)
    exact (hB x).1.trans (le_add_of_nonneg_right ((norm_nonneg _).trans (hB x).1))
  · exact (hY.norm_gradient_le x ha.isSmooth).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hB x).2 (hB x).1) C.2)

/-- **Regularity of order two** for operators of Dirac type in the frames of another metric. -/
theorem exists_toJet_eq [SigmaCompactSpace M]
    (hY : IsJetField F F₁ (fun x => (Y x : V →L[ℝ] V)) C)
    (hY' : IsSecondJetField F₁ F (fun x => ((Y x).symm : V →L[ℝ] V)) C)
    (hF : IsJetField F' F₁' (fun _ => .id ℝ W) C') (hγ : IsParallelSymbol F₁ F₁' γ)
    (hγ' : PropertyP.IsDiracSymbol γ) (hP : IsParallelPairing F₁ F₁ F₁' P) (ha : F.IsBounded a)
    (hN : F₁.IsCurvatureBound N) (hN' : F₁.forms.IsCurvatureBound N')
    (hτ : IsSecondExhaustion T₁ τ) {D : F.jets →L[ℝ] Lp W 2 T.volume}
    (hD : ∀ (J : F.jets) w, F.IsJet J.1 w → D J =ᵐ[T.volume] fun x =>
      ∑ i, γ i (F₁.deriv i (fun y => Y y (w y)) x) + P (Y x (a x)) (Y x (w x)))
    {J : F.jets} {K : F'.jets} (hJK : D J = F'.jetValue K) : ∃ L : F.secondJets, F.toJet L = J := by
  replace ha := isBounded_apply ha hY
  obtain ⟨Φ, h1, h2⟩ := exists_secondJets_symm hY hY'
  obtain ⟨Ψ, -, -, h3⟩ := hF.exists_jetMap
  obtain ⟨ι, hι⟩ := PropertyP.exists_lpEquiv (W := W) hY.volume_le hY.one_le hY'.volume_le
    hY'.one_le
  have hac := (Measure.absolutelyContinuous_of_le_smul hY.volume_le).ae_le
  have h4 (J : F.jets) :
      F₁.diracOperator γ 0 (Φ J) + F₁'.jetValue (pairJets hP ha (Φ J)) = ι (D J) := by
    refine jets_induction (P := fun J => F₁.diracOperator γ 0 (Φ J) +
      F₁'.jetValue (pairJets hP ha (Φ J)) = ι (D J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J w _ hJ => Lp.ext ?_) J
    have h5 : F₁.jetValue (Φ J) =ᵐ[T₁.volume] fun x => Y x (w x) := (h1 J w hJ).fst_ae_eq
    filter_upwards [(h1 J w hJ).coeFn_diracOperator γ, coeFn_jetValue_pairJets hP ha (Φ J), h5,
      hι (D J), hac (hD J w hJ), Lp.coeFn_add (F₁.diracOperator γ 0 (Φ J))
        (F₁'.jetValue (pairJets hP ha (Φ J)))] with x h6 h7 h8 h9 h10 h11
    rw [h11, Pi.add_apply, h6, h7, h8, h9, h10]
  have h5 : ι (F'.jetValue K) = F₁'.jetValue (Ψ K) :=
    Lp.ext ((hι (F'.jetValue K)).trans (h3 K).symm)
  obtain ⟨L, hL, -⟩ := hγ.exists_secondJets hγ' hN hN' hτ (J := Φ J)
    (K := Ψ K - pairJets hP ha (Φ J)) (by rw [map_sub, ← h5, ← hJK, ← h4, add_sub_cancel_right])
  exact h2 J L hL

end MetricBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : T.Stretch} {A : M → FormSpace}
  {w : M → ImaginaryForm 4} {x : M}

namespace QuaternionBundle

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The linearised equation** in terms of one-forms with imaginary values. -/
theorem deformation_toForm (hA : ∀ i, (A x i).re = 0) (hw : F.imaginaryForms.IsDiffAt w x) :
    F.deformation A (fun y => toForm (w y)) x =
      toForm (∑ k, imaginarySymbol k (F.imaginaryForms.deriv k w x) +
        imaginaryBracket (imaginaryPart (A x)) (w x)) := by
  rw [deformation_eq, map_add, map_sum, toForm_imaginaryBracket, toForm_imaginaryPart hA]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
  exact (congrArg _ (isParallel_toForm.deriv hw k)).trans (toForm_imaginarySymbol k _).symm

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The values of the equations of class `L²_1` for another metric. -/
private theorem exists_isJetField_imaginaryValues (F : QuaternionBundle T) (G : T.Stretch) :
    ∃ C, MetricBundle.IsJetField F.imaginaryValues (F.stretch G).imaginaryValues
      (fun _ => ContinuousLinearMap.id ℝ _) C := by
  obtain ⟨C₀, h1, h2, -⟩ := G.exists_volume_le isCompact_univ fun x hx => absurd (mem_univ x) hx
  exact MetricBundle.exists_isJetField (S := G.toFun) (fun _ _ => rfl) G.stronglyMeasurable_apply
    (fun _ => G.exists_abs_le) (fun u hu => hu) h1 h2 isCompact_univ (B' := 1)
      (fun x _ => ContinuousLinearMap.norm_id_le) fun x hx => absurd (mem_univ x) hx

/-- Regularity without perturbations. -/
private theorem exists_toJet_eq (hA : F.IsConnection A)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : ∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
      Represents (D J) ((F.stretch G).deformation (G.components A)
        (G.components fun y => toForm (w y))))
    {J : F.imaginaryForms.jets} {J' : F.imaginaryValues.jets}
    (h : D J = F.imaginaryValues.jetValue J') : ∃ L, F.imaginaryForms.toJet L = J := by
  have hG := MetricFrame.isSmoothFamily_const (P := ℝ) G
  have h1 (x : M) (hx : x ∉ univ) : G.toFun x = 1 := absurd (mem_univ x) hx
  have hF := F.isFamilyEquiv_imaginaryForms hG fun _ => h1
  obtain ⟨C, hC⟩ := hF.exists_isSecondJetField hG isCompact_univ (fun _ => h1) 0
  obtain ⟨hY, hY'⟩ := hC.self_of_nhds
  obtain ⟨C', hF'⟩ := F.exists_isJetField_imaginaryValues G
  obtain ⟨N, hN⟩ := (F.stretch G).imaginaryForms.exists_isCurvatureBound
  obtain ⟨N', hN'⟩ := (F.stretch G).imaginaryForms.forms.exists_isCurvatureBound
  have hτ : IsSecondExhaustion (T.stretch G) fun _ => (0 : ℝ) := by
    obtain ⟨B, hB⟩ := ((MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_zero
      (F := MetricBundle.trivial (T.stretch G) ℝ))).isBounded
        (HasCompactSupport.of_compactSpace _)).exists_bound
    exact ⟨(T.stretch G).isExhaustion_zero, B, fun x => (hB x).2⟩
  refine MetricBundle.exists_toJet_eq hY.toIsJetField hY' hF'
    isParallelSymbol_imaginarySymbol isDiracSymbol_imaginarySymbol
    (F.stretch G).isParallelPairing_imaginaryBracket
    (hA.isSmooth_imaginaryPart.isBounded (HasCompactSupport.of_compactSpace _)) hN hN' hτ
    (fun J w hJ => (hD J w hJ).mono fun x hx => toForm.injective (hx.trans ?_)) h
  have h2 (a : M → ImaginaryForm 4) :
      (G.components fun y => toForm (a y)) = fun y => toForm (G.formMapEquiv y (a y)) :=
    funext fun y => ((G.toForm_formMap y (a y)).trans
      (G.componentMap_apply (fun y => toForm (a y)) y)).symm
  have h3 : imaginaryPart (G.components A x) = G.formMapEquiv x (imaginaryPart (A x)) := by
    have h4 : (fun y => toForm (imaginaryPart (A y))) = A :=
      funext fun y => toForm_imaginaryPart (hA.2 y)
    rw [← imaginaryPart_toForm (G.formMapEquiv x _), ← congrFun (h2 fun y => imaginaryPart (A y)) x,
      h4]
  rw [h2]
  exact (deformation_toForm (((F.isConnection_components G).2 hA).2 x)
    ((hY.isSmooth hJ.isSmooth).isDiffAt x)).trans
      (congrArg (fun b => toForm (_ + imaginaryBracket b _)) h3)

end QuaternionBundle

/-- **Regularity of order two** of the linearised equation for another metric on a closed
manifold. -/
theorem Perturbation.exists_toJet_eq [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {P : Perturbation F} (hA : F.IsConnection A)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : ∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
      Represents (D J) ((F.stretch G).deformation (G.components A)
        (G.components fun y => toForm (w y)) + P.deriv A fun y => toForm (w y)))
    {J : F.imaginaryForms.jets} {J' : F.imaginaryValues.jets}
    (h : D J = F.imaginaryValues.jetValue J') : ∃ L, F.imaginaryForms.toJet L = J := by
  obtain ⟨_, hS⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨k, hk⟩ := hA.1.exists_orderSize_le 1
  obtain ⟨b, hb⟩ := exists_derivJets (P := P) T.isExhaustion_zero hA hk hC
  refine QuaternionBundle.exists_toJet_eq (G := G) hA (D := D - P.valueDeriv hA hC ∘L
    F.imaginaryForms.jetValue) (J' := J' - b J) (fun J w hJ => ?_) ?_
  · exact ((hD J w hJ).sub (P.toForm_valueDeriv hA hC hJ)).mono fun x hx =>
      hx.trans (add_sub_cancel_right _ _)
  · rw [map_sub, ← h, hb]
    rfl

end FurtherProofs.InstantonKnot
