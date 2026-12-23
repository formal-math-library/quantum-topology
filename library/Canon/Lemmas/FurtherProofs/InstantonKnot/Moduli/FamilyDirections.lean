/-
The variations of a solution in a family of metrics and gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeFixing

/-!
# Variations of a solution in a family

On a closed four-manifold let a pair of a parameter and a one-form satisfy the linearised equation
of anti-self-duality at a solution, but perhaps not the gauge fixing condition.  If it is orthogonal
to the kernel of the linearised problem for the metric of the solution, then it is a gauge
direction: the parameter vanishes and the form is the covariant derivative of a section.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_linearization_eq_zero`: the parameter of such a pair
  is the parameter of an element of the kernel.
* `FurtherProofs.InstantonKnot.Family.exists_eq_covForm`: gauge directions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ} {c : Λ → (M → FormSpace) → Φ} {z : Λ × (M → FormSpace)}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

/-- The variations of the parameter do not change the gauge fixing condition. -/
private theorem linearization_apply_parameter (hL : (P.problem c).IsLinearization z L)
    (hA : F.IsConnection z.2) (l : Λ) : ∀ᵐ x ∂T.volume, toForm ((L (l, 0)).1 x) 0 = 0 := by
  filter_upwards [(hL l 0 0 .zero).1] with x hx
  refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    hx).unique ((hasDerivAt_const (0 : ℝ) (F.theory.fixing (P.metric z.1) z.2 0 x 0))
      |>.congr_of_eventuallyEq (.of_forall fun s => ?_))
  have h1 : (s • fun x => F.theory.inclusion ((0 : M → ImaginaryForm 4) x)) = 0 :=
    funext fun x => by simp
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation (z.1 + s • l)
  have h2 : P.term (z.1 + s • l) (z.2 + 0) x 0 = 0 := by
    rw [← hQ, add_zero]
    exact Q.apply_zero x hA
  show (0 : ℍ[ℝ]) + P.term (z.1 + s • l) (z.2 + s • _) x 0 +
    F.theory.fixing (P.metric z.1) z.2 (s • _) x 0 = _
  rw [h1, h2, add_zero, zero_add]

variable [BoundarylessManifold I M]

/-- **Gauge directions** satisfy the linearised equation at a solution. -/
private theorem linearization_apply_covForm [T2Space M] (hz : (P.problem c).IsSolution z)
    (hL : (P.problem c).IsLinearization z L) {ξ : M → ℍ[ℝ]} (hξ : F.IsTest ξ)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hw : (fun x => toForm (w x)) = F.covForm z.2 ξ) :
    ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (0, J)).1 x) i.succ = 0 := by
  have hA := hz.isField.1
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation z.1
  filter_upwards [toForm_linearization hQ hA hL hJ] with x hx i
  rw [hx, hw, ← covForm_components, PiLp.add_apply,
    deformation_covForm ((F.isConnection_components (P.metric z.1)).2 hA |>.1.isDiffAt x)
      (hξ.isSmooth.isSmoothAt x), Q.deriv_covForm hA hξ, hQ]
  have h1 : (F.stretch (P.metric z.1)).selfDualCurvature ((P.metric z.1).components z.2) i x +
      P.term z.1 z.2 x i.succ = 0 :=
    congrArg (fun a : FormSpace => a i.succ) (congrFun hz.equation_eq_zero x)
  rw [eq_neg_of_add_eq_zero_left h1, Ring.lie_def, Ring.lie_def, neg_mul, mul_neg]
  abel

variable [T2Space M] [CompactSpace M]

/-- **The kernel of the linearised problem** contains the coclosed forms with parameters which
satisfy the linearised equation. -/
private theorem linearization_eq_zero (hA : F.IsConnection z.2)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) {l : Λ} {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hw : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (l, J)).1 x) i.succ = 0)
    (hc : (F.stretch (P.metric z.1)).IsCoclosed ((P.metric z.1).components z.2)
      ((P.metric z.1).components fun x => toForm (w x))) : L (l, J) = 0 := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation z.1
  have ha := isConnection_toForm hJ.isSmooth
  have h1 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  have h2 : L (l, J) = L (l, 0) + L (0, J) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine Prod.ext (Lp.ext ?_) rfl
  filter_upwards [linearization_apply_parameter hL hA l, toForm_linearization hQ hA hL hJ, hw,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume, Lp.coeFn_add (L (l, 0)).1 (L (0, J)).1,
    Perturbation.ae_majorant_ne_top (P := Q) ha.1 h1] with x a1 a2 a3 a4 a5 a6
  rw [Prod.fst_zero, a4, Pi.zero_apply]
  refine toForm.injective (PiLp.ext (Fin.cases ?_ fun i => (a3 i).trans ?_))
  · rw [h2, Prod.fst_add, a5, Pi.add_apply, map_add, PiLp.add_apply, a1, a2, PiLp.add_apply,
      (isCoclosed_iff ((F.isConnection_components _).2 hA) ((F.isConnection_components _).2 ha)).1
        hc x, map_zero, zero_add, zero_add]
    exact Perturbation.apply_deriv_eq_zero hA ha x (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
      (fun B hB => Q.apply_zero x hB) a6
  · rw [map_zero]
    rfl

/-- **Gauge fixing** for the metric of the parameter `l`. -/
private theorem exists_isCoclosed_sub (l : Λ) {A a : M → FormSpace} (hA : F.IsConnection A)
    {C : ℝ≥0} (hC : F.HasGap A C) (ha : F.IsConnection a) : ∃ ξ, F.IsTest ξ ∧
      (F.stretch (P.metric l)).IsCoclosed ((P.metric l).components A)
        ((P.metric l).components (a - F.covForm A ξ)) := by
  obtain ⟨D, hD⟩ := MetricBundle.exists_eventually_isJetField_forms P.isSmoothFamily_metric
    P.isCompact_core (fun l x hx => P.metric_eq_one l hx) l F.toMetricBundle
  obtain ⟨hY, hZ⟩ := hD.self_of_nhds
  set G := P.metric l
  have hA' := (F.isConnection_components G).2 hA
  have ha' := (F.isConnection_components G).2 ha
  have hC' : (F.stretch G).HasGap (G.components A) (D * (C * (D * D))) := fun φ hφ => by
    refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _).trans
      ((mul_le_mul_right ((hC φ ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩).trans
        (mul_le_mul_right (eLpNorm_covForm_le_of_stretch hZ φ) _)) _).trans_eq ?_)
    push_cast
    ring
  obtain ⟨ξ, hξ, hj, hdiv⟩ := exists_covDivergence_eq_zero hA' hC' ha'
    (ha'.1.memLp 2 (.of_compactSpace _))
  have hξ' : F.IsTest ξ := ⟨hξ, .of_compactSpace _, hj.re_eq_zero⟩
  refine ⟨ξ, hξ', (isCoclosed_iff hA' ((F.isConnection_components G).2
    (ha.sub (hA.covForm hξ'.isSmooth hξ'.re_eq_zero)))).2 fun x => (congrArg
      (fun a => (F.stretch G).covDivergence (G.components A) a x) ?_).trans (hdiv x)⟩
  rw [covForm_components, eq_sub_iff_add_eq, ← G.components_add, sub_add_cancel]

omit [T2Space M] in
/-- Coclosed forms are orthogonal to gauge directions. -/
private theorem inner_embedding_eq_zero {l : Λ} {A : M → FormSpace} {J K : F.imaginaryForms.jets}
    {w v : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hK : F.imaginaryForms.IsJet K.1 v) (hc : (F.stretch (P.metric l)).IsCoclosed
      ((P.metric l).components A) ((P.metric l).components fun x => toForm (w x)))
    {ξ : M → ℍ[ℝ]} (hξ : F.IsTest ξ) (hv : (fun x => toForm (v x)) = F.covForm A ξ) :
    ⟪P.spaces.embedding l (F.imaginaryForms.jetValue J),
      P.spaces.embedding l (F.imaginaryForms.jetValue K)⟫ = 0 := by
  refine (F.inner_embedding P.isSmoothFamily_metric P.isCompact_core
    (fun l x hx => P.metric_eq_one l hx) l _ _).trans (Eq.trans (integral_congr_ae ?_)
      (hc ξ ⟨hξ.isSmooth, hξ.hasCompactSupport, hξ.re_eq_zero⟩))
  set G := P.metric l
  have h1 : (T.stretch G).volume ≪ T.volume := by
    rw [G.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [h1.ae_le hJ.fst_ae_eq, h1.ae_le hK.fst_ae_eq] with x a1 a2
  rw [← toForm.inner_map_map, G.toForm_formMap, G.toForm_formMap, covForm_components, ← hv,
    ← G.componentMap_apply, ← G.componentMap_apply]
  exact congrArg₂ (fun a b => ⟪G.componentMap ℍ[ℝ] x (toForm a), G.componentMap ℍ[ℝ] x (toForm b)⟫)
    a1 a2

/-- A variation which satisfies the linearised equation is in the kernel of the linearised problem,
up to a gauge direction. -/
private theorem exists_linearization_sub_eq_zero (hz : (P.problem fun _ _ => ()).IsSolution z)
    {C : ℝ≥0} (hC : F.HasGap z.2 C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) {l : Λ} {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hw : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (l, J)).1 x) i.succ = 0) :
    ∃ (ξ : M → ℍ[ℝ]) (K : F.imaginaryForms.jets) (v : M → ImaginaryForm 4), F.IsTest ξ ∧
      F.imaginaryForms.IsJet K.1 v ∧ (fun x => toForm (v x)) = F.covForm z.2 ξ ∧
      (F.stretch (P.metric z.1)).IsCoclosed ((P.metric z.1).components z.2)
        ((P.metric z.1).components fun x => toForm (w x - v x)) ∧ L (l, J - K) = 0 := by
  have hA := hz.isField.1
  obtain ⟨ξ, hξ, hc⟩ := exists_isCoclosed_sub (P := P) z.1 hA hC (isConnection_toForm hJ.isSmooth)
  have hb := hA.covForm hξ.isSmooth hξ.re_eq_zero
  obtain ⟨K, hK⟩ := hb.isSmooth_imaginaryPart.exists_isJet (.of_compactSpace _)
  set v : M → ImaginaryForm 4 := fun x => imaginaryPart (F.covForm z.2 ξ x)
  have hv : (fun x => toForm (v x)) = F.covForm z.2 ξ :=
    funext fun x => toForm_imaginaryPart (hb.2 x)
  rw [← hv, show (fun x => toForm (w x)) - (fun x => toForm (v x)) =
    fun x => toForm (w x - v x) from funext fun x => (map_sub _ _ _).symm] at hc
  refine ⟨ξ, K, v, hξ, hK, hv, hc, linearization_eq_zero hA hL (hJ.sub hK) ?_ hc⟩
  have h2 : L (l, J - K) = L (l, J) - L (0, K) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  filter_upwards [hw, linearization_apply_covForm hz hL hξ hK hv,
    Lp.coeFn_sub (L (l, J)).1 (L (0, K)).1] with x a1 a2 a3 i
  rw [h2, Prod.fst_sub, a3, Pi.sub_apply, map_sub, PiLp.sub_apply, a1, a2, sub_zero]

/-- **The parameter of a variation** which satisfies the linearised equation is that of an element
of the kernel of the linearised problem. -/
theorem exists_linearization_eq_zero (hz : (P.problem fun _ _ => ()).IsSolution z) {C : ℝ≥0}
    (hC : F.HasGap z.2 C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) {l : Λ} {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hw : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (l, J)).1 x) i.succ = 0) :
    ∃ J', L (l, J') = 0 :=
  let ⟨_, K, _, _, _, _, _, h⟩ := exists_linearization_sub_eq_zero hz hC hL hJ hw
  ⟨J - K, h⟩

variable [FiniteDimensional ℝ Λ]

/-- **Variations of a solution which are orthogonal to the kernel** of the linearised problem and
satisfy the linearised equation are gauge directions. -/
theorem exists_eq_covForm (hz : (P.problem fun _ _ => ()).IsSolution z) {C : ℝ≥0}
    (hC : F.HasGap z.2 C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) {l : Λ} {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hw : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (l, J)).1 x) i.succ = 0)
    (h0 : ∀ y, L y = 0 → P.product z.1 (y.1, F.imaginaryForms.jetValue y.2)
      (l, F.imaginaryForms.jetValue J) = 0) :
    l = 0 ∧ ∃ ξ : M → ℍ[ℝ], F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧
      (fun x => toForm (w x)) = F.covForm z.2 ξ := by
  obtain ⟨ξ, K, v, hξ, hK, hv, hc, h1⟩ := exists_linearization_sub_eq_zero hz hC hL hJ hw
  have hJK : F.imaginaryForms.IsJet (J - K).1 fun x => w x - v x := hJ.sub hK
  -- the element of the kernel is orthogonal to the gauge direction
  have h2 : ⟪toEuclidean l, toEuclidean l⟫ +
      ⟪P.spaces.embedding z.1 (F.imaginaryForms.jetValue (J - K)),
        P.spaces.embedding z.1 (F.imaginaryForms.jetValue J)⟫ = 0 := h0 _ h1
  have h3 : F.imaginaryForms.jetValue J =
      F.imaginaryForms.jetValue (J - K) + F.imaginaryForms.jetValue K := by
    rw [← map_add, sub_add_cancel]
  rw [h3, map_add, inner_add_right, inner_embedding_eq_zero hJK hK hc hξ hv, add_zero,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero] at h2
  refine ⟨toEuclidean.injective (h2.1.trans (map_zero _).symm), ξ, hξ.isSmooth, hξ.re_eq_zero, ?_⟩
  have h4 : J - K = 0 := F.imaginaryForms.injective_jetValue
    ((P.spaces.injective_embedding z.1 (h2.2.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [h4] at hJK
  rw [← hv]
  exact funext fun x => congrArg toForm (sub_eq_zero.1 (congrFun (hJK.section_eq .zero) x))

end FurtherProofs.InstantonKnot.Family
