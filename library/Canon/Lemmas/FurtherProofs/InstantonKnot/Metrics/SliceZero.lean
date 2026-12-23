/-
Zeros of class `L²_1` of the equation with gauge fixing for another metric are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero.Core

/-!
# Smooth zeros for another metric

Let a Riemannian metric be changed on a compact set.  The perturbed equation of anti-self-duality
with gauge fixing for the new metric is a map on the one-forms of class `L²_1`, and its zeros are
smooth.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_jetEquiv_formMap`: one-forms of class
  `L²_1` for another metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isJet_of_equation`: smoothness.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace formBracket selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Lp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a a' b b' : Lp (ImaginaryForm 4) 2 μ}
  {c : X → FormSpace}

/-- Differences of functions. -/
private theorem sub_eq_sub_of_ae (h : ∀ᵐ x ∂μ, toForm (a x) = c x + toForm (b x))
    (h' : ∀ᵐ x ∂μ, toForm (a' x) = c x + toForm (b' x)) : a - a' = b - b' := by
  refine Lp.ext ?_
  filter_upwards [h, h', Lp.coeFn_sub a a', Lp.coeFn_sub b b'] with x h1 h2 h3 h4
  refine toForm.injective ?_
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, toForm.map_sub, toForm.map_sub, h1, h2,
    add_sub_add_left_eq_sub]

/-- The value of a function which differs from another one by a given function. -/
private theorem ae_eq_of_sub_eq (h : ∀ᵐ x ∂μ, toForm (a' x) = c x + toForm (b' x))
    (h' : a - a' = b - b') (ha : a = 0) : ∀ᵐ x ∂μ, toForm (b x) = -c x := by
  have h1 : b = b' - a' := by rw [← sub_add_cancel b b', ← h', ha, zero_sub, neg_add_eq_sub]
  filter_upwards [h, Lp.coeFn_sub b' a'] with x h2 h3
  rw [h1, h3, Pi.sub_apply, toForm.map_sub, h2, sub_add_cancel_right]

end Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

namespace MetricBundle.IsJetField

/-- Fields of linear maps on one-forms with imaginary values. -/
theorem imaginaryForms {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {Y : M → FormSpace →L[ℝ] FormSpace}
    {Z : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} {C : ℝ≥0}
    (h : IsJetField F.forms F'.forms Y C) (hZ : ∀ x a, toForm (Z x a) = Y x (toForm a)) :
    IsJetField F.imaginaryForms F'.imaginaryForms Z C := by
  have hn {T : MetricFrame I M 4} (F : QuaternionBundle T) (w : M → ImaginaryForm 4) (x : M) :
      ‖F.imaginaryForms.gradient w x‖ = ‖F.forms.gradient (fun y => toForm (w y)) x‖ :=
    MetricBundle.norm_gradient_restrict F.isInvariant_imaginary.forms w x
  refine ⟨h.volume_le, h.one_le, fun {w} hw => ?_, fun x => ?_, fun {w} x hw => ?_⟩
  · have h1 := QuaternionBundle.isParallel_imaginaryPart.isSmooth
      (h.isSmooth (QuaternionBundle.isParallel_toForm.isSmooth hw))
    simpa [← hZ] using h1
  · refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun a => ?_
    rw [← toForm.norm_map, hZ, ← toForm.norm_map a]
    exact (Y x).le_of_opNorm_le (h.norm_le x) _
  · rw [hn, hn, ← toForm.norm_map]
    simp only [hZ]
    exact h.norm_gradient_le x (QuaternionBundle.isParallel_toForm.isSmooth hw)

end MetricBundle.IsJetField

variable {T : MetricFrame I M 4} {G : T.Stretch} {K : Set M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The way back is inverse to the change of the components. -/
theorem MetricFrame.Stretch.formMap_formMap_inv (x : M) (a : ImaginaryForm 4) :
    G.formMap x (G.inv.formMap x a) = a := toForm.injective <| by
  rw [toForm_formMap, toForm_formMap, G.inv.componentMap_apply fun _ => toForm a,
    G.componentMap_apply, G.components_components_inv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
theorem MetricFrame.Stretch.formMap_inv_formMap (x : M) (a : ImaginaryForm 4) :
    G.inv.formMap x (G.formMap x a) = a := toForm.injective <| by
  rw [toForm_formMap, toForm_formMap, G.componentMap_apply fun _ => toForm a,
    G.inv.componentMap_apply, G.components_inv]

namespace QuaternionBundle

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] (F : QuaternionBundle T)
  (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1)
include hK h1

/-- One-forms with imaginary values for two metrics. -/
theorem exists_isJetField_formMap :
    (∃ C, MetricBundle.IsJetField F.imaginaryForms (F.stretch G).imaginaryForms G.formMap C) ∧
      ∃ C, MetricBundle.IsJetField (F.stretch G).imaginaryForms F.imaginaryForms G.inv.formMap C :=
  (F.toMetricBundle.exists_isJetField_forms hK h1).imp
    (Exists.imp fun _ h => h.imaginaryForms (F := F) (F' := F.stretch G) G.toForm_formMap)
    (Exists.imp fun _ h => h.imaginaryForms (F := F.stretch G) (F' := F) G.inv.toForm_formMap)

/-- **One-forms of class `L²_1` for another metric.** -/
theorem exists_jetEquiv_formMap :
    ∃ e : F.imaginaryForms.jets ≃L[ℝ] (F.stretch G).imaginaryForms.jets,
    (∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      (F.stretch G).imaginaryForms.IsJet (e J).1 fun x => G.formMap x (w x)) ∧
    ∀ (J : (F.stretch G).imaginaryForms.jets) (w : M → ImaginaryForm 4),
      (F.stretch G).imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (e.symm J).1 fun x => G.inv.formMap x (w x) := by
  obtain ⟨⟨C, h⟩, C', h'⟩ := F.exists_isJetField_formMap hK h1
  obtain ⟨e, -, -, h2, h3, -⟩ := h.exists_jetEquiv h' G.formMap_inv_formMap G.formMap_formMap_inv
  exact ⟨e, h2, h3⟩

variable {F} in
/-- **Zeros of the equation with gauge fixing are smooth**, for each metric. -/
theorem exists_isJet_of_equation {P : Perturbation F} {A : M → FormSpace} (hA : F.theory.IsField A)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {R : F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume} (hR : Continuous R)
    (hRw : ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      ∀ᵐ x ∂T.volume, toForm (R J x) = F.theory.equation G (A + fun y => toForm (w y)) x +
        P.toFun (A + fun y => toForm (w y)) x + F.theory.fixing G A (fun y => toForm (w y)) x)
    {J : F.imaginaryForms.jets} (hJ : R J = 0) : ∃ w, F.imaginaryForms.IsJet J.1 w ∧ ∀ x,
      F.theory.equation G (A + fun y => toForm (w y)) x + P.toFun (A + fun y => toForm (w y)) x +
        F.theory.fixing G A (fun y => toForm (w y)) x = 0 := by
  obtain _ | _ := isEmpty_or_nonempty M
  · exact ⟨0, ⟨MetricBundle.isSmooth_zero, ae_of_all _ isEmptyElim, ae_of_all _ isEmptyElim⟩,
      isEmptyElim⟩
  obtain ⟨⟨B, hB⟩, B', hB'⟩ := F.exists_isJetField_formMap hK h1
  obtain ⟨e, he, he'⟩ := F.exists_jetEquiv_formMap hK h1
  have hC' := hB.isEmbedded hB' G.formMap_inv_formMap G.formMap_formMap_inv hC
  obtain ⟨v, -, hv⟩ := PropertyP.exists_lpMap (W := ImaginaryForm 4) hB.volume_le hB.one_le
    (B := fun _ => ContinuousLinearMap.id ℝ (ImaginaryForm 4)) aestronglyMeasurable_const (b := 1)
      fun _ => ContinuousLinearMap.norm_id_le
  have hac := hB.absolutelyContinuous
  have hA₁ := (F.isConnection_components G).2 hA.1
  have hb₁ : ∃ K, ∀ x, ‖G.components A x‖ ≤ K := by
    obtain ⟨D, hD⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h1
    obtain ⟨N, hN⟩ := hA.2
    refine ⟨D * N, fun x => ?_⟩
    have h2 : ‖G.components A x‖ ≤ D * ‖A x‖ := by
      have h3 := hD A x
      simp only [enorm_eq_nnnorm] at h3
      exact_mod_cast h3
    exact h2.trans (by gcongr; exact hN x)
  set S := (P.stretch hK h1).sliceMap hA₁ hb₁ hC' with hS
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun J =>
    (Perturbation.hasFDerivAt_sliceMap hA₁ hb₁ hC' J).continuousAt
  have hval {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
      (hJ : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂(T.stretch G).volume,
        toForm (v (R J) x) = F.theory.equation G A x + P.toFun A x + toForm (S (e J) x) := by
    filter_upwards [hac.ae_le (hRw J w hJ), hv (R J), Perturbation.toForm_sliceMap
      (P := P.stretch hK h1) hA₁ hb₁ hC' (he J w hJ)] with x h2 h3 h4
    have h5 := equation_add_fixing G (hA.1.1.isSmoothAt x)
      ((isConnection_toForm hJ.isSmooth).1.isSmoothAt x)
    have h6 : (fun y => toForm (G.formMap y (w y))) = G.components fun y => toForm (w y) :=
      funext fun y => (G.toForm_formMap y (w y)).trans
        (G.componentMap_apply (fun y => toForm (w y)) y)
    have h7 : toForm (G.formMap x (w x)) = G.components (fun y => toForm (w y)) x := congrFun h6 x
    rw [h6, h7, ← G.components_add, Perturbation.stretch_toFun, Perturbation.stretch_toFun] at h4
    rw [h3, h4, ContinuousLinearMap.id_apply, h2, add_right_comm, h5]
    abel
  have key (J : F.imaginaryForms.jets) : v (R J) - v (R 0) = S (e J) - S (e 0) :=
    MetricBundle.jets_induction (P := fun J => v (R J) - v (R 0) = S (e J) - S (e 0))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ =>
        sub_eq_sub_of_ae (hval hJ) (hval (J := 0) .zero)) J
  have h2 : (F.stretch G).values.IsSmooth
      (-(F.theory.equation G A + (P.stretch hK h1).toFun (G.components A))) :=
    MetricBundle.IsSmooth.neg (MetricBundle.IsSmooth.add
      ((F.stretch G).isSmooth_selfDualCurvature hA₁.1) ((P.stretch hK h1).isSmooth hA₁))
  obtain ⟨w, hw, hw0⟩ := Perturbation.exists_isJet_of_sliceMap (P := P.stretch hK h1)
    T.finrank_eq hA₁ hb₁ hC' (J := e J) h2 (by
      rw [Perturbation.stretch_toFun]
      exact ae_eq_of_sub_eq (hval (J := 0) .zero) (key J) (by rw [hJ, map_zero]))
  have h3 := he' _ w hw
  rw [e.symm_apply_apply] at h3
  have h4 : G.components (fun y => toForm (G.inv.formMap y (w y))) = fun y => toForm (w y) :=
    funext fun y => by
      rw [← G.componentMap_apply, ← G.toForm_formMap, G.formMap_formMap_inv]
  refine ⟨_, h3, fun x => ?_⟩
  have h5 := equation_add_fixing G (hA.1.1.isSmoothAt x)
    ((isConnection_toForm h3.isSmooth).1.isSmoothAt x)
  have h6 := hw0 x
  rw [← congrFun h4 x, ← h4, ← G.components_add, Perturbation.stretch_toFun] at h6
  rw [add_right_comm, h5, add_assoc (F.theory.equation G A x), add_assoc, h6]
  simp

end QuaternionBundle

end FurtherProofs.InstantonKnot
