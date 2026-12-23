/-
Zeros of the equation with gauge fixing over an orbifold are smooth if two metrics are used.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughTransform

/-!
# Smooth zeros for two metrics of an orbifold

The equation of anti-self-duality for one metric, together with the gauge fixing for another one, is
a map on the one-forms of class `L²_1`.  Its small zeros are smooth.  Their size depends only on the
constants of the estimates for the metric of the equation.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IntertwinesUpTo.stretch`: perturbations for another
  metric are nearly equivariant.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSliceBound.exists_isJet_of_equation`:
  smoothness.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (ConvergesLocally FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm convergesInMean_of_le_smul re_toForm toForm zeroRadius)
open OrbifoldSpace

/-- Convergent sequences of functions. -/
private theorem convergesInMean_of_tendsto {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f : ℕ → Lp V 2 μ} {g : Lp V 2 μ} (h : Tendsto f atTop (𝓝 g)) :
    ConvergesInMean 2 μ (fun n => f n) g :=
  ⟨fun n => Lp.memLp (f n), Lp.memLp g, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  [I.Boundaryless] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {A : X → FormSpace}
  {G G₀ : T.Stretch} {K : Set X} {D L : ℝ≥0} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
  (hY : MetricBundle.IsJetField F.forms (F.stretch G).forms (G.componentMap ℍ[ℝ]) D)
  (hZ : MetricBundle.IsJetField (F.stretch G).forms F.forms (G.inv.componentMap ℍ[ℝ]) D)
  {Q : Perturbation F}

include hY hZ in
/-- **Perturbations for another metric** are nearly equivariant. -/
theorem Perturbation.IntertwinesUpTo.stretch (hQ : Q.IntertwinesUpTo L) {C : ℝ≥0}
    (hC : D * (L * (D * D)) ≤ C) : (Q.stretch hK h).IntertwinesUpTo C := fun A B f hA hB hf => by
  have h1 : F.defect (G.inv.components A) (G.inv.components B) f =
      G.inv.components ((F.stretch G).defect A B f) := by
    funext x
    ext i : 1
    have h2 : ∑ j, G.inv.toFun x i j • (F.stretch G).deriv j f x = F.deriv i f x := by
      have h3 := congrFun (G.components_inv (F.gradient f)) x
      rw [← F.gradient_stretch G] at h3
      exact congrArg (fun a : FormSpace => a i) h3
    simp only [QuaternionBundle.defect_apply, G.inv.components_apply, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  have h2 : eLpNorm (G.inv.components ((F.stretch G).defect A B f)) 2 T.volume ≤
      D * (D * eLpNorm ((F.stretch G).defect A B f) 2 (T.stretch G).volume) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := (F.stretch G).defect A B f) (c := D)
      (ae_of_all _ fun x => ?_) 2).trans ?_
    · rw [← G.inv.componentMap_apply]
      exact (G.inv.componentMap ℍ[ℝ] x).le_of_opNorm_le (hZ.norm_le x) _
    · rw [ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hZ.volume_le hZ.one_le
        one_le_two _) _
  have hcon {A : X → FormSpace} (hA : (F.stretch G).IsConnection A) :
      F.IsConnection (G.inv.components A) :=
    (F.isConnection_components G).1 (by rwa [G.components_components_inv])
  have h3 := hQ _ _ f (hcon hA) (hcon hB) hf
  rw [h1] at h3
  refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _).trans
    ((mul_le_mul_right (h3.trans (mul_le_mul_right h2 _)) _).trans
      (le_of_eq_of_le ?_ (mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _)))
  push_cast
  ring

/-- **The gauge fixing passes to limits.** -/
private theorem isCoclosed_of_tendsto (hA : F.IsConnection A) {N : ℕ → F.imaginaryForms.jets}
    {w : ℕ → X → ImaginaryForm 4} (hN : ∀ n, F.imaginaryForms.IsJet (N n).1 (w n))
    {J : F.imaginaryForms.jets} (hJ : Tendsto N atTop (𝓝 J))
    (h0 : ConvergesInMean 2 T.volume (fun n x => F.deformation A (fun y => toForm (w n y)) x 0) 0) :
    F.IsCoclosed A fun x => toForm (F.imaginaryForms.jetValue J x) := fun φ hφ => by
  have h1 : ConvergesInMean 2 T.volume (fun n x => toForm (w n x))
      fun x => toForm (F.imaginaryForms.jetValue J x) :=
    ((convergesInMean_of_tendsto ((F.imaginaryForms.jetValue.continuous.tendsto J).comp hJ)).clm
      toForm.toContinuousLinearMap).congr (fun n => (hN n).fst_ae_eq.mono fun x hx =>
        congrArg toForm hx) .rfl
  have h2 := (h1.tendsto_integral_inner (.const (hφ.memLp_covForm
    (fun K hK => hA.1.memLp_restrict ∞ hK) 2))).2.2
  have h3 := (h0.tendsto_integral_inner (.const
    (hφ.isSmooth.memLp (p := 2) hφ.hasCompactSupport))).2.2.neg
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, neg_zero] at h3
  refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
  exact (QuaternionBundle.integral_inner_covForm hA
    (QuaternionBundle.isConnection_toForm (hN n).isSmooth).1 hφ.isSmooth hφ.hasCompactSupport).symm

include hK in
/-- A form of class `L²_1` in the slice for another metric is smooth if it leads to a transform of a
smooth connection. -/
private theorem exists_isJet_of_isWeakTransform [Nonempty X] (h₀ : ∀ x ∉ K, G₀.toFun x = 1)
    (hA : F.IsConnection A) {B : X → FormSpace} (hB : F.IsConnection B) {u : X → ℍ[ℝ]}
    {J : F.imaginaryForms.jets}
    (hu : F.IsWeakTransform B A (fun x => toForm (F.imaginaryForms.jetValue J x)) u) {S : ℝ≥0}
    (hS : F.imaginaryForms.IsEmbedded S) {N : ℕ → F.imaginaryForms.jets}
    {w : ℕ → X → ImaginaryForm 4} (hN : ∀ n, F.imaginaryForms.IsJet (N n).1 (w n))
    (hJ : Tendsto N atTop (𝓝 J)) (h0 : ConvergesInMean 2 T.volume (fun n x =>
      (F.stretch G₀).deformation (G₀.components A) (G₀.components fun y => toForm (w n y)) x 0) 0) :
    ∃ w, F.imaginaryForms.IsJet J.1 w := by
  have := sigmaCompactSpace_quotient I X
  obtain ⟨⟨c, hc⟩, c', hc'⟩ := F.exists_isJetField_formMap hK h₀
  obtain ⟨e, -, -, h1, h2, h3⟩ := hc.exists_jetEquiv hc' G₀.formMap_inv_formMap
    G₀.formMap_formMap_inv
  have hcomp (a : X → ImaginaryForm 4) : G₀.components (fun y => toForm (a y)) =
      fun x => toForm (G₀.formMap x (a x)) :=
    funext fun x => by rw [G₀.toForm_formMap, G₀.componentMap_apply fun y => toForm (a y)]
  have h4 : (fun x => toForm ((F.stretch G₀).imaginaryForms.jetValue (e J) x))
      =ᵐ[(T.stretch G₀).volume] G₀.components fun x => toForm (F.imaginaryForms.jetValue J x) := by
    filter_upwards [h3 J] with x hx
    rw [hx, hcomp]
  have h5 := (isCoclosed_of_tendsto ((F.isConnection_components G₀).2 hA)
    (fun n => h1 _ _ (hN n)) ((e.continuous.tendsto J).comp hJ) (by
      simpa only [hcomp] using convergesInMean_of_le_smul hc.one_le hc.volume_le h0)).congr h4
  obtain ⟨w₀, hw₀, -⟩ := (hu.stretch hK h₀).exists_isJet_of_isCoclosed T.finrank_eq
    ((F.isConnection_components G₀).2 hB) ((F.isConnection_components G₀).2 hA) h5
    (hc.isEmbedded hc' G₀.formMap_inv_formMap G₀.formMap_formMap_inv hS) h4
  have h6 := h2 _ w₀ hw₀
  rw [e.symm_apply_apply] at h6
  exact ⟨_, h6⟩

namespace QuaternionBundle

variable {C : ℝ≥0} (hC : (F.stretch G).IsSliceBound (G.components A) C)
include hK h hY hZ hC

/-- Rough solutions of the equation for another metric have smooth transforms. -/
private theorem exists_isWeakTransform_of_tendsto [Nonempty X] (hQ : Q.IntertwinesUpTo L)
    (hL : D * (L * (D * D)) ≤ C) {χ : ℕ → X → ℝ} (hχ : T.IsSlowCutoff χ) {τ : X → ℝ}
    (hτ : T.IsExhaustion τ) (hA : F.IsConnection A)
    (hQA : D * eLpNorm (fun x => F.theory.equation G A x + Q.toFun A x) 2 T.volume ≤ zeroRadius C)
    {N : ℕ → F.imaginaryForms.jets} {w : ℕ → X → ImaginaryForm 4}
    (hN : ∀ n, F.imaginaryForms.IsJet (N n).1 (w n)) {J : F.imaginaryForms.jets}
    (hJ : Tendsto N atTop (𝓝 J)) (h0 : ConvergesInMean 2 T.volume (fun n x =>
      F.theory.equation G (A + fun y => toForm (w n y)) x +
        Q.toFun (A + fun y => toForm (w n y)) x) 0) (hJn : 4 * D ^ 2 * ‖J‖ ≤ zeroRadius C) :
    ∃ B u, F.IsConnection B ∧
      F.IsWeakTransform B A (fun x => toForm (F.imaginaryForms.jetValue J x)) u := by
  have := sigmaCompactSpace_quotient I X
  have hA' := (F.isConnection_components G).2 hA
  obtain ⟨e, he, -, hej, -, hev⟩ := (hY.imaginaryForms (F := F) (F' := F.stretch G)
    G.toForm_formMap).exists_jetEquiv (hZ.imaginaryForms (F := F.stretch G) (F' := F)
      G.inv.toForm_formMap) G.formMap_inv_formMap G.formMap_formMap_inv
  have hcomp (a : X → ImaginaryForm 4) : G.components (A + fun y => toForm (a y)) =
      fun x => G.components A x + toForm (G.formMap x (a x)) := by
    rw [G.components_add]
    refine funext fun x => congrArg (G.components A x + ·) ?_
    rw [G.toForm_formMap, G.componentMap_apply fun y => toForm (a y)]
  have hsol : (Q.stretch hK h).IsLimitSolution fun x =>
      G.components A x + toForm ((F.stretch G).imaginaryForms.jetValue (e J) x) := by
    refine Perturbation.isLimitSolution_of_convergesLocally
      (a := fun n => G.components (A + fun y => toForm (w n y)))
      (fun n => (F.isConnection_components G).2 (hA.add (isConnection_toForm (hN n).isSmooth)))
      (fun B hB => ?_) (ConvergesLocally.of_two ((convergesInMean_of_le_smul hY.one_le hY.volume_le
        h0).congr (fun n => ae_of_all _ fun x => ?_) .rfl).convergesLocally)
    · simp only [hcomp]
      exact (ConvergesInMean.const (hA'.1.memLp_restrict 2 hB)).add
        ((((convergesInMean_of_tendsto (((F.stretch G).imaginaryForms.jetValue.continuous.comp
          e.continuous).tendsto J |>.comp hJ)).clm toForm.toContinuousLinearMap).congr
            (fun n => (hej _ _ (hN n)).fst_ae_eq.mono fun x hx => congrArg toForm hx)
              .rfl).convergesLocally B hB)
    · exact congrArg (F.theory.equation G _ x + ·) (congrFun (Q.stretch_toFun hK h _) x).symm
  have hP : eLpNorm ((Q.stretch hK h).equation (G.components A)) 2 (T.stretch G).volume ≤
      zeroRadius C := by
    refine le_trans (le_of_eq_of_le ?_ (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le
      one_le_two _)) hQA
    exact congrArg (eLpNorm · 2 _) (funext fun x =>
      congrArg (F.theory.equation G A x + ·) (congrFun (Q.stretch_toFun hK h A) x))
  have hen : ‖e J‖ₑ ≤ zeroRadius C := by
    rw [enorm_eq_nnnorm]
    exact_mod_cast (he J).trans hJn
  obtain ⟨v, u, hv, hu⟩ := hsol.exists_isWeakTransform T.finrank_eq (hχ.stretch hK h)
    (hτ.stretch hK h) hA' hC (hQ.stretch hK h hY hZ hL) hP hen
  have hB : F.IsConnection (A + G.inv.components v) :=
    hA.add ((F.isConnection_components G).1 (by rwa [G.components_components_inv]))
  set b : X → ImaginaryForm 4 := fun x =>
    G.inv.formMap x ((F.stretch G).imaginaryForms.jetValue (e J) x) with hb
  have h1 : F.IsWeakTransform (A + fun x => toForm (b x)) A (G.inv.components v) u :=
    .of_stretch hK h (by
      rw [hcomp]
      simpa only [hb, G.formMap_formMap_inv] using hu)
  have h2 : F.imaginaryForms.jetValue J =ᵐ[T.volume] b := by
    filter_upwards [hZ.absolutelyContinuous.ae_le (hev J)] with x hx
    exact ((congrArg (G.inv.formMap x) hx).trans (G.formMap_inv_formMap x _)).symm
  have h3 : F.IsWeakTransform (A + G.inv.components v) A (fun x => toForm (b x))
      fun x => star (u x) :=
    { memLp := toForm.toContinuousLinearMap.comp_memLp' ((Lp.memLp _).ae_eq h2)
      re_eq_zero x i := re_toForm _ i
      isWeakGauge := h1.isWeakGauge.symm (fun x i => by simp [hA.2 x i, re_toForm]) hB.2 }
  exact ⟨_, _, hB, h3.congr (h2.symm.mono fun x hx => congrArg toForm hx) fun x i => re_toForm _ i⟩

/-- **Small zeros of the equation with gauge fixing are smooth**, if the metric of the equation is
`G` and that of the gauge fixing is `G₀`. -/
theorem IsSliceBound.exists_isJet_of_equation (hQ : Q.IntertwinesUpTo L)
    (hL : D * (L * (D * D)) ≤ C) {χ : ℕ → X → ℝ} (hχ : T.IsSlowCutoff χ) {τ : X → ℝ}
    (hτ : T.IsExhaustion τ) (hA : F.IsConnection A)
    (hQA : D * eLpNorm (fun x => F.theory.equation G A x + Q.toFun A x) 2 T.volume ≤ zeroRadius C)
    (h₀ : ∀ x ∉ K, G₀.toFun x = 1) {S : ℝ≥0} (hS : F.imaginaryForms.IsEmbedded S)
    {R : F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume} {J : F.imaginaryForms.jets}
    (hR : ContinuousAt R J)
    (hRw : ∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      ∀ᵐ x ∂T.volume, toForm (R J x) = F.theory.equation G (A + fun y => toForm (w y)) x +
        Q.toFun (A + fun y => toForm (w y)) x + F.theory.fixing G₀ A (fun y => toForm (w y)) x)
    (hJ : R J = 0) (hJn : 4 * D ^ 2 * ‖J‖ ≤ zeroRadius C) : ∃ w, F.imaginaryForms.IsJet J.1 w := by
  obtain _ | _ := isEmpty_or_nonempty X
  · exact ⟨0, MetricBundle.isSmooth_zero, ae_of_all _ isEmptyElim, ae_of_all _ isEmptyElim⟩
  obtain ⟨N, hN, hlim⟩ := mem_closure_iff_seq_limit.1
    (MetricBundle.denseRange_smoothJet (F := F.imaginaryForms) J)
  choose w hw using hN
  have hN (n : ℕ) : F.imaginaryForms.IsJet (N n).1 (w n).1 :=
    hw n ▸ MetricBundle.isJet_smoothJet (w n)
  have h0 (n : ℕ) (x : X) : Q.toFun (A + fun y => toForm ((w n).1 y)) x 0 = 0 :=
    Q.apply_zero x (hA.add (isConnection_toForm (hN n).isSmooth))
  have hR0 : ConvergesInMean 2 T.volume (fun n x => toForm (R (N n) x)) 0 :=
    ((convergesInMean_of_tendsto (hR.tendsto.comp hlim)).clm toForm.toContinuousLinearMap).congr
      (fun _ => .rfl) (by
        rw [hJ]
        filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
        exact (congrArg toForm hx).trans (map_zero _))
  obtain ⟨B, u, hB, hu⟩ := exists_isWeakTransform_of_tendsto hK h hY hZ hC hQ hL hχ hτ hA hQA hN
    hlim ((hR0.clm PropertyP.selfDualPart).congr (fun n => (hRw _ _ (hN n)).mono fun x hx => by
      refine (congrArg PropertyP.selfDualPart hx).trans (PiLp.ext fun i => ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ((zero_add _).trans (h0 n x)).symm
      · exact add_zero _) (ae_of_all _ fun x => map_zero _)) hJn
  exact exists_isJet_of_isWeakTransform hK h₀ hA hB hu hS hN hlim
    ((hR0.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)).congr
      (fun n => (hRw _ _ (hN n)).mono fun x hx => by
        refine (congrArg (fun a : FormSpace => a 0) hx).trans (Eq.trans ?_
          (deformation_apply_zero _ _ _).symm)
        exact (congrArg (· + _) ((zero_add _).trans (h0 n x))).trans (zero_add _))
      (ae_of_all _ fun x => map_zero _))

end QuaternionBundle

end FurtherProofs.Orbifold
