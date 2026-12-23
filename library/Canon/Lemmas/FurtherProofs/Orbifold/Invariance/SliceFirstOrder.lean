/-
The kernel of the linearised equation and the orbits of the gauge group, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Rebase
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SlowCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Divergence
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Unique

/-!
# Orbits of the gauge group to first order over orbifolds

The kernel of the linearised equation of anti-self-duality with gauge fixing consists of coclosed
forms for the metric of the parameter.  So to first order their inner products with the differences
of near solutions are constant on the orbits of the gauge group.

## Main results

* `FurtherProofs.Orbifold.Problem.IsLinearization.isCoclosed`: the kernel.
* `FurtherProofs.Orbifold.Problem.SolutionSpace.eventually_inner_le`: inner products with the
  kernel on orbits.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryPart scalarPart_apply toForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Problem

open InstantonKnot.MetricFrame (entryMap)
open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem F.theory Λ Φ} {l₀ : Λ} {A : M → FormSpace}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

/-- The first component of the linearised problem is the gauge fixing. -/
private theorem ae_linearization_zero (hterm : ∀ l B, F.IsConnection B → ∀ x, P.term l B x 0 = 0)
    (hA : F.IsConnection A) (hL : P.IsLinearization (l₀, A) L) (l : Λ) {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) :
    ∀ᵐ x ∂T.volume, toForm ((L (l, J)).1 x) 0 = (F.stretch (P.metric l₀)).deformation
      ((P.metric l₀).components A) ((P.metric l₀).components fun y => toForm (w y)) x 0 := by
  have ha := isConnection_toForm hJ.isSmooth
  filter_upwards [(hL l J w hJ).1] with x hx
  have h2 : HasDerivAt (fun s : ℝ => P.sliceEquation (l₀, A) (s • (l, fun x => toForm (w x))) x 0)
      (toForm ((L (l, J)).1 x) 0) 0 :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 : FormSpace →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hx
  have h3 (s : ℝ) : P.sliceEquation (l₀, A) (s • (l, fun x => toForm (w x))) x 0 =
      s • (F.stretch (P.metric l₀)).deformation ((P.metric l₀).components A)
        ((P.metric l₀).components fun y => toForm (w y)) x 0 := by
    have h4 : F.theory.fixing (P.metric l₀) A (s • fun x => toForm (w x)) x 0 =
        s • (F.stretch (P.metric l₀)).deformation ((P.metric l₀).components A)
          ((P.metric l₀).components fun y => toForm (w y)) x 0 := by
      rw [fixing_eq, scalarPart_apply, MetricFrame.Stretch.components_smul, deformation_const_smul]
      · rfl
      · exact ((F.isConnection_components (P.metric l₀)).2 ha).1.isDiffAt x
    exact (congrArg₂ (· + ·) ((zero_add _).trans (hterm _ _ (hA.add (ha.const_smul s)) x)) h4).trans
      (zero_add _)
  simp only [h3] at h2
  exact h2.unique (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const _)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- Inner products for another metric. -/
private theorem inner_formMap (G : T.Stretch) (x : M) (a b : ImaginaryForm 4) :
    ⟪G.formMap x a, G.formMap x b⟫ =
      ⟪G.componentMap ℍ[ℝ] x (toForm a), G.componentMap ℍ[ℝ] x (toForm b)⟫ := by
  rw [← toForm.inner_map_map, G.toForm_formMap, G.toForm_formMap]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The components of a measurable form. -/
private theorem aestronglyMeasurable_components (G : T.Stretch) {a : M → FormSpace} {μ : Measure M}
    (ha : AEStronglyMeasurable a μ) : AEStronglyMeasurable (G.components a) μ := by
  refine (Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
    Finset.univ.aestronglyMeasurable_fun_sum fun j _ =>
      (G.stronglyMeasurable_apply i j).aestronglyMeasurable.smul
        ((entryMap ℍ[ℝ] i j).continuous.comp_aestronglyMeasurable ha)).congr
          (ae_of_all _ fun x => ?_)
  rw [← G.componentMap_apply, G.componentMap_eq_sum]
  simp

variable (hG : MetricFrame.IsSmoothFamily P.metric) {K : Set M} (hK : IsCompact K)
  (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1)
include hG hK h1

/-- **The kernel of the linearised problem** consists of coclosed forms for the metric of the
parameter. -/
theorem IsLinearization.isCoclosed [T2Space M]
    (hterm : ∀ l B, F.IsConnection B → ∀ x, P.term l B x 0 = 0) (hA : F.IsConnection A)
    (hL : P.IsLinearization (l₀, A) L) {k : Λ × F.imaginaryForms.jets} (hk : L k = 0) :
    (F.stretch (P.metric l₀)).IsCoclosed ((P.metric l₀).components A)
      ((P.metric l₀).components fun x => toForm (F.imaginaryForms.jetValue k.2 x)) := by
  intro φ hφ
  set G := P.metric l₀ with hGl
  have hφ' : F.IsTest φ := ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩
  have hβ : MemLp (F.covForm A φ) 2 T.volume :=
    hφ'.memLp_covForm (fun K hK => hA.1.memLp_restrict _ hK) 2
  have hβ' (x : M) : toForm (imaginaryPart (F.covForm A φ x)) = F.covForm A φ x :=
    toForm_imaginaryPart (re_covForm A (hφ'.isSmooth.isDiffAt x) hφ'.re_eq_zero)
  have hg : MemLp (fun x => imaginaryPart (F.covForm A φ x)) 2 T.volume :=
    imaginaryPart.comp_memLp' hβ
  set B : ImaginaryForm 4 →L[ℝ] ℍ[ℝ] :=
    PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0 ∘L toForm.toContinuousLinearMap
  have hp : MemLp (fun x => (G.toFun x).det⁻¹ • ContinuousLinearMap.adjoint B (φ x)) 2
      T.volume := by
    obtain ⟨C, hC⟩ := (hφ.hasCompactSupport.isCompact).exists_bound_of_continuousOn
      (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').continuousOn
    refine ((ContinuousLinearMap.adjoint B).comp_memLp' (hφ'.memLp 2)).of_le_mul (c := C)
      ((G.continuous_det.inv₀ fun x => (G.det_pos x).ne').aestronglyMeasurable.smul
        ((ContinuousLinearMap.adjoint B).comp_memLp' (hφ'.memLp 2)).1) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    by_cases hx : x ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hv : (T.stretch G).volume ≪ T.volume := by
    rw [G.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  have hi {f : Lp (ImaginaryForm 4) 2 T.volume} {a : M → FormSpace}
      (hf : ∀ᵐ x ∂T.volume, toForm (f x) = a x) :
      ⟪(F.sliceSpaces hG hK h1).embedding l₀ f,
        (F.sliceSpaces hG hK h1).embedding l₀ (hg.toLp _)⟫ =
          ∫ x, ⟪G.components a x, (F.stretch G).covForm (G.components A) φ x⟫
            ∂(T.stretch G).volume := by
    rw [F.inner_embedding]
    refine integral_congr_ae ?_
    filter_upwards [hv.ae_le hf, hv.ae_le hg.coeFn_toLp] with x h2 h3
    rw [← hGl, inner_formMap, h2, h3, hβ', G.componentMap_apply, G.componentMap_apply,
      covForm_components]
  have key (J : F.imaginaryForms.jets) :
      ⟪(F.sliceSpaces hG hK h1).embedding l₀ (F.imaginaryForms.jetValue J),
        (F.sliceSpaces hG hK h1).embedding l₀ (hg.toLp _)⟫ = -⟪hp.toLp _, (L (k.1, J)).1⟫ := by
    refine MetricBundle.jets_induction (F := F.imaginaryForms) (P := fun J =>
      ⟪(F.sliceSpaces hG hK h1).embedding l₀ (F.imaginaryForms.jetValue J),
        (F.sliceSpaces hG hK h1).embedding l₀ (hg.toLp _)⟫ = -⟪hp.toLp _, (L (k.1, J)).1⟫)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
    have ha := (F.isConnection_components G).2 (isConnection_toForm hJ.isSmooth)
    have h2 := integral_inner_covForm ((F.isConnection_components G).2 hA) ha.1 hφ.isSmooth
      hφ.hasCompactSupport
    have hm : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
      G.continuous_det.measurable.inv.ennreal_ofReal
    refine (hi (hJ.fst_ae_eq.mono fun x hx => congrArg toForm hx)).trans ?_
    rw [h2, G.volume_stretch, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [ae_linearization_zero hterm hA hL k.1 hJ, hp.coeFn_toLp] with x h3 h4
    rw [h4, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ← h3,
      ENNReal.toReal_ofReal (inv_pos.2 (G.det_pos x)).le, real_inner_comm]
    rfl
  rw [← hi (ae_of_all _ fun x => rfl), key k.2, Prod.mk.eta, hk, Prod.fst_zero, inner_zero_right,
    neg_zero]

/-- **To first order the inner product with the kernel is constant on orbits.** -/
theorem SolutionSpace.eventually_inner_le [T2Space M] {S : Set (Λ × (M → FormSpace))}
    [P.IsInvariant S] {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
    (hterm : ∀ l B, F.IsConnection B → ∀ x, P.term l B x 0 = 0) (z : P.SolutionSpace S) {C : ℝ≥0}
    (hC : F.HasGap z.field C) (hL : P.IsLinearization (z.parameter, z.field) L)
    {k : Λ × F.imaginaryForms.jets} (hk : L k = 0) {c : ℝ≥0} (hc : 0 < c) :
    ∀ᶠ p : P.SolutionSpace S × P.SolutionSpace S in 𝓝 (z, z),
      (∃ g : F.boundedGaugeGroup, g • p.1 = p.2) →
        ENNReal.ofReal |⟪(F.sliceSpaces hG hK h1).embedding z.parameter
          (F.imaginaryForms.jetValue k.2), (F.sliceSpaces hG hK h1).embedding z.parameter
            (F.theory.difference z.field p.1.field - F.theory.difference z.field p.2.field)⟫| ≤
          c * (edist p.1 z + edist p.2 z) := by
  obtain ⟨D, hD⟩ :=
    MetricBundle.exists_eventually_isJetField_forms hG hK h1 z.parameter F.toMetricBundle
  obtain ⟨hY, hZ⟩ := hD.self_of_nhds
  have hz := z.isSolution.isField.1
  have hD1 := hY.one_le
  set G := P.metric z.parameter with hGl
  have hcomp (a : M → FormSpace) :
      eLpNorm (G.components a) 2 (T.stretch G).volume ≤ (D * D : ℝ≥0) * eLpNorm a 2 T.volume := by
    rw [ENNReal.coe_mul, mul_assoc]
    refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hD1 one_le_two _).trans
      (mul_le_mul_right (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2) _)
    rw [← G.componentMap_apply]
    exact (G.componentMap ℍ[ℝ] x).le_of_opNorm_le (hY.norm_le x) _
  have hC' : (F.stretch G).HasGap (G.components z.field) (D * (C * (D * D))) := fun φ hφ => by
    refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hD1 one_le_two _).trans
      ((mul_le_mul_right ((hC φ ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩).trans
        (mul_le_mul_right (eLpNorm_covForm_le_of_stretch hZ φ) _)) _).trans_eq ?_)
    push_cast
    ring
  have hv : (T.stretch G).volume ≪ T.volume := by
    rw [G.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  have hcomp' {a : M → FormSpace} (ha : MemLp a 2 T.volume) :
      MemLp (G.components a) 2 (T.stretch G).volume :=
    ⟨(aestronglyMeasurable_components G ha.1).mono_ac hv,
      (hcomp a).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ha.2)⟩
  obtain ⟨δ, hδ0, hδ⟩ := exists_abs_integral_inner_sub_le (F := F.stretch G)
    (hχ.stretch hK (h1 z.parameter))
    ((F.isConnection_components G).2 hz).1.stronglyMeasurable.aestronglyMeasurable hC'
    (hL.isCoclosed hG hK h1 hterm hz hk)
    (hcomp' (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp k.2.1.fst))) (c := c / (D * D))
    (by positivity)
  have hn (y : P.SolutionSpace S) : eLpNorm (y.field - z.field) 2 T.volume ≤ edist y z := by
    rw [SolutionSpace.edist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hy (y : P.SolutionSpace S) := y.isSolution.isField.1.sub hz
  have hm {y : P.SolutionSpace S} (h : edist y z ≠ ⊤) : MemLp (y.field - z.field) 2 T.volume :=
    ⟨(hy y).1.stronglyMeasurable.aestronglyMeasurable, (hn y).trans_lt h.lt_top⟩
  have hdiff {y : P.SolutionSpace S} (h : edist y z ≠ ⊤) :
      ∀ᵐ x ∂T.volume, toForm (F.theory.difference z.field y.field x) = (y.field - z.field) x := by
    have h5 := imaginaryPart.comp_memLp' (hm h)
    have h6 : (fun x => toForm (h5.toLp _ x)) =ᵐ[T.volume] y.field - z.field := by
      filter_upwards [h5.coeFn_toLp] with x hx
      rw [hx]
      exact toForm_imaginaryPart ((hy y).2 x)
    rw [F.theory.difference_eq h6]
    exact h6
  have h3 : Tendsto (fun p : P.SolutionSpace S × P.SolutionSpace S => edist p.1 z + edist p.2 z)
      (𝓝 (z, z)) (𝓝 0) :=
    ((continuous_fst.edist continuous_const).add (continuous_snd.edist continuous_const)).tendsto'
      _ _ (by simp)
  filter_upwards [h3.eventually_lt_const (ENNReal.coe_pos.2 (show 0 < δ / (D * D) by positivity))]
    with p hp hg
  have h4 : edist p.1 z ≠ ⊤ ∧ edist p.2 z ≠ ⊤ :=
    ENNReal.add_ne_top.1 (hp.trans ENNReal.coe_lt_top).ne
  have h5 (y : P.SolutionSpace S) (hy : edist y z ≤ edist p.1 z + edist p.2 z) :
      eLpNorm (G.components (y.field - z.field)) 2 (T.stretch G).volume ≤ δ := by
    refine (hcomp _).trans ((mul_le_mul_right ((hn y).trans (hy.trans hp.le)) _).trans ?_)
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ (by positivity)]
  have h7 := hδ (G.components (p.2.field - z.field)) (G.components (p.1.field - z.field))
    ((F.isConnection_components G).2 (hy p.2)).2 ((F.isConnection_components G).2 (hy p.1)).2
    (hcomp' (hm h4.2)) (hcomp' (hm h4.1)) (h5 _ le_add_self) (h5 _ le_self_add) (by
      rw [← G.components_add, ← G.components_add, add_sub_cancel, add_sub_cancel]
      exact (isGaugeEquivalent_components G).2 (SolutionSpace.exists_smul_eq_iff.1 hg).2.symm)
  have h8 : ⟪(F.sliceSpaces hG hK h1).embedding z.parameter (F.imaginaryForms.jetValue k.2),
      (F.sliceSpaces hG hK h1).embedding z.parameter (F.theory.difference z.field p.1.field -
        F.theory.difference z.field p.2.field)⟫ =
      ∫ x, ⟪G.components (fun x => toForm (F.imaginaryForms.jetValue k.2 x)) x,
        G.components (p.1.field - z.field) x - G.components (p.2.field - z.field) x⟫
          ∂(T.stretch G).volume := by
    rw [F.inner_embedding]
    refine integral_congr_ae ?_
    filter_upwards [hv.ae_le (hdiff h4.1), hv.ae_le (hdiff h4.2),
      hv.ae_le (Lp.coeFn_sub (F.theory.difference z.field p.1.field)
        (F.theory.difference z.field p.2.field))] with x h8 h9 h10
    rw [← hGl, inner_formMap, h10, Pi.sub_apply, map_sub, h8, h9, map_sub, G.componentMap_apply,
      G.componentMap_apply,
      ← G.componentMap_apply fun x => toForm (F.imaginaryForms.jetValue k.2 x)]
  have h9 : ENNReal.ofReal (c / (D * D)) = (c / (D * D) : ℝ≥0) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_mul]
  have h10 (y : P.SolutionSpace S) := (hcomp (y.field - z.field)).trans (mul_le_mul_right (hn y) _)
  rw [h8]
  refine (ENNReal.ofReal_le_ofReal h7).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hcomp' (hm h4.2)).2.ne,
    ENNReal.ofReal_toReal (hcomp' (hm h4.1)).2.ne, h9]
  refine (mul_le_mul_right (add_le_add (h10 _) (h10 _)) _).trans_eq ?_
  rw [← mul_add, ← mul_assoc, ← ENNReal.coe_mul, div_mul_cancel₀ _ (by positivity), add_comm]

end FurtherProofs.Orbifold.Problem
