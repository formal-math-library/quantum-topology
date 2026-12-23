/-
The linearised equation at gauge transforms of a solution, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FormAction

/-!
# The linearised problem at gauge transforms over orbifolds

A gauge transformation carries a solution of a problem to a solution and the linearised problem at
the first one to the linearised problem at the second.

## Main definitions

* `FurtherProofs.Orbifold.Problem.IsGaugeInvariant P`: the terms and the conditions of the
  problem are invariant.
* `FurtherProofs.Orbifold.Problem.conjugateVariation`,
  `FurtherProofs.Orbifold.Problem.conjugateValue`: the actions on the two sides of the
  linearised problem.

## Main results

* `FurtherProofs.Orbifold.Problem.IsLinearization.gaugeTransform`: the linearised problem at
  a transform.
* `FurtherProofs.Orbifold.Problem.IsRegular.of_isGaugeEquivalent`: regular solutions.
* `FurtherProofs.Orbifold.Family.isGaugeInvariant_problem`: families of perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm conjugate conjugate_conjugate_inv toForm toForm_conjugate)
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {u : M → ℍ[ℝ]}
  {A a : M → FormSpace} {x : M}

namespace QuaternionBundle

/-- The components of a conjugate. -/
theorem components_twistForm (G : T.Stretch) (u : M → ℍ[ℝ]) (a : M → FormSpace) (x : M) :
    G.components (fun y => twistForm u y (a y)) x = twistForm u x (G.components a x) := by
  ext i : 1
  simp only [MetricFrame.Stretch.components_apply, twistForm_apply, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

/-- The transform of a sum. -/
theorem gaugeTransform_inv_add [I.Boundaryless] (hu : u ∈ F.gaugeGroup) (A a : M → FormSpace) :
    F.gaugeTransform (fun y => (u y)⁻¹) (A + a) =
      F.gaugeTransform (fun y => (u y)⁻¹) A + fun y => twistForm u y (a y) := by
  funext x
  ext i : 1
  rw [gaugeTransform_inv_apply hu, Pi.add_apply, Pi.add_apply, PiLp.add_apply, PiLp.add_apply,
    gaugeTransform_inv_apply hu, twistForm_apply]
  noncomm_ring

/-- **The equation at a transform.** -/
theorem equation_gaugeTransform [I.Boundaryless] [T2Space M] (G : T.Stretch)
    (hu : u ∈ F.gaugeGroup) (hA : F.IsConnection A) (x : M) :
    F.theory.equation G (F.gaugeTransform (fun y => (u y)⁻¹) A) x =
      twistForm u x (F.theory.equation G A x) := by
  have := FiniteDimensional.complete ℝ E
  have hv : (fun y => (u y)⁻¹) ∈ (F.stretch G).gaugeGroup := inv_mem_gaugeGroup hu
  have h1 := (F.isConnection_components G).2 hA
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · show (0 : ℍ[ℝ]) = u x * 0 * (u x)⁻¹
    rw [mul_zero, zero_mul]
  · show (F.stretch G).selfDualCurvature (G.components _) i x =
      u x * (F.stretch G).selfDualCurvature (G.components A) i x * (u x)⁻¹
    rw [← gaugeTransform_components, selfDualCurvature_gaugeTransform (h1.1.isDiffAt x)
      (hv.1.isSmoothAt x) (ne_zero_of_mem_gaugeGroup hv x), inv_inv]

/-- **The gauge fixing at a transform**, for each metric. -/
theorem fixing_gaugeTransform [I.Boundaryless] (G : T.Stretch) (hu : u ∈ F.gaugeGroup)
    (A : M → FormSpace) (ha : F.forms.IsSmooth a) (x : M) :
    F.theory.fixing G (F.gaugeTransform (fun y => (u y)⁻¹) A) (fun y => twistForm u y (a y)) x =
      twistForm u x (F.theory.fixing G A a x) := by
  have := FiniteDimensional.complete ℝ E
  have hu' : u ∈ (F.stretch G).gaugeGroup := hu
  have h1 := (F.toMetricBundle.isSmooth_components G).2 ha
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · show (F.stretch G).deformation (G.components _) (G.components _) x 0 =
      u x * (F.stretch G).deformation (G.components A) (G.components a) x 0 * (u x)⁻¹
    rw [← gaugeTransform_components, funext (components_twistForm G u a),
      deformation_gaugeTransform_zero hu' _ (h1.isDiffAt x)]
  · show (0 : ℍ[ℝ]) = u x * 0 * (u x)⁻¹
    rw [mul_zero, zero_mul]

end QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

open FurtherProofs.Orbifold.QuaternionBundle

/-- Conditions do not change if the variation is transformed as well. -/
theorem Theory.IsCondition.apply_gaugeTransform [T2Space M] [I.Boundaryless]
    {C : Λ → (M → FormSpace) → Φ} (hC : F.theory.IsCondition C) (hA : F.theory.IsField A)
    (g : F.boundedGaugeGroup) (l : Λ) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) :
    C l (F.gaugeTransform (fun y => (g.1.1 y)⁻¹) A + fun x => toForm (conjugate g.1.1 x (w x))) =
      C l (A + fun x => toForm (w x)) := by
  obtain ⟨c, hc, h⟩ := hC.exists_contDiff hA
  obtain ⟨c', hc', h'⟩ := hC.exists_contDiff (isField_gaugeTransform g⁻¹ hA)
  suffices hs : ∀ J, c' (l, conjugateJets g J) = c (l, J) from
    (h' l _ _ (isJet_conjugateJets g hJ)).trans ((hs J).trans (h l J w hJ).symm)
  refine MetricBundle.jets_induction (isClosed_eq ?_ ?_) fun J w hw hJ => ?_
  · exact hc'.continuous.comp (continuous_const.prodMk (conjugateJets g).continuous)
  · exact hc.continuous.comp (continuous_const.prodMk continuous_id)
  · rw [← h l J w hJ, ← h' l _ _ (isJet_conjugateJets g hJ)]
    refine (hC.eq_of_isGaugeEquivalent l ⟨hA.1.add (isConnection_toForm hJ.isSmooth), ?_⟩
      ⟨_, inv_mem_gaugeGroup g.1.2, ?_⟩).symm
    · obtain ⟨K, hK⟩ := hA.2
      obtain ⟨K', hK'⟩ := hw.norm.exists_bound_of_continuous hJ.isSmooth.continuous_norm
      refine ⟨K + K', fun x => norm_add_le_of_le (hK x) ?_⟩
      rw [toForm.norm_map, ← norm_norm]
      exact hK' x
    · exact (gaugeTransform_inv_add g.1.2 _ _).trans
        (congrArg _ (funext fun x => (toForm_conjugate _ _ _).symm))

namespace Problem

/-- The terms and the conditions of the problem are invariant under gauge transformations. -/
structure IsGaugeInvariant [I.Boundaryless] (P : Problem F.theory Λ Φ) : Prop where
  term_gaugeTransform (l : Λ) {A : M → FormSpace} {u : M → ℍ[ℝ]} (x : M) : F.IsConnection A →
    u ∈ F.gaugeGroup → P.term l (F.gaugeTransform u A) x =
      twistForm (fun y => (u y)⁻¹) x (P.term l A x)
  isCondition : F.theory.IsCondition P.condition

variable [I.Boundaryless] {P : Problem F.theory Λ Φ}

/-- **The equation with gauge fixing at a transform.** -/
theorem IsGaugeInvariant.sliceEquation_gaugeTransform [T2Space M] (hP : P.IsGaugeInvariant)
    (hu : u ∈ F.gaugeGroup) (hA : F.IsConnection A) (ha : F.IsConnection a) (l₀ l : Λ) (x : M) :
    P.sliceEquation (l₀, F.gaugeTransform (fun y => (u y)⁻¹) A)
        (l, fun y => twistForm u y (a y)) x =
      twistForm u x (P.sliceEquation (l₀, A) (l, a) x) := by
  have h2 := gaugeTransform_inv_add hu A a
  have h3 := hP.term_gaugeTransform (l₀ + l) x (hA.add ha) (inv_mem_gaugeGroup hu)
  simp only [inv_inv] at h3
  rw [sliceEquation, sliceEquation, fixing_gaugeTransform _ hu A ha.1, map_add, equation,
    equation, map_add]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [← h2, equation_gaugeTransform _ hu (hA.add ha), h3]

/-- The derivative of the equation with gauge fixing at a transform. -/
private theorem hasDerivAt_sliceEquation [T2Space M] (hP : P.IsGaugeInvariant)
    (hu : u ∈ F.gaugeGroup) (hA : F.IsConnection A) (ha : F.IsConnection a) {l₀ l : Λ} {x : M}
    {v : FormSpace}
    (h : HasDerivAt (fun s : ℝ => P.sliceEquation (l₀, A) (s • (l, a)) x) v 0) :
    HasDerivAt (fun s : ℝ => P.sliceEquation (l₀, F.gaugeTransform (fun y => (u y)⁻¹) A)
      (s • (l, fun y => twistForm u y (a y))) x) (twistForm u x v) 0 := by
  refine ((twistForm u x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  have h1 := hP.sliceEquation_gaugeTransform hu hA (ha.const_smul s) l₀ (s • l) x
  have h2 : s • (l, fun y => twistForm u y (a y)) = (s • l, fun y => twistForm u y (s • a y)) :=
    Prod.ext rfl (funext fun y => ((twistForm u y).map_smul s (a y)).symm)
  exact (congrArg (fun p => P.sliceEquation _ p x) h2).trans h1

variable (Λ) in
/-- The action of a gauge transformation on the parameters and the variations. -/
def conjugateVariation [T2Space M] (g : F.boundedGaugeGroup) :
    (Λ × F.imaginaryForms.jets) ≃L[ℝ] Λ × F.imaginaryForms.jets :=
  (ContinuousLinearEquiv.refl ℝ Λ).prodCongr (conjugateJets g)

variable (Φ) in
/-- The action of a gauge transformation on the values of the equation and of the conditions. -/
def conjugateValue (g : F.gaugeGroup) :
    (Lp (ImaginaryForm 4) 2 T.volume × Φ) ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ :=
  (conjugateLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)

/-- **The linearised problem at a transform.** -/
theorem IsLinearization.gaugeTransform [T2Space M] (hP : P.IsGaugeInvariant) {l₀ : Λ}
    (hA : F.theory.IsField A) (g : F.boundedGaugeGroup)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (h : P.IsLinearization (l₀, A) L) :
    P.IsLinearization (l₀, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A)
      ((conjugateValue Φ g.1).toContinuousLinearMap ∘L L ∘L
        (conjugateVariation Λ g).symm.toContinuousLinearMap) := by
  have key (l : Λ) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
      (hJ : F.imaginaryForms.IsJet J.1 w) {a : M → FormSpace}
      (ha : a = fun x => twistForm g.1.1 x (toForm (w x))) :
      (∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.sliceEquation
        (l₀, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) (s • (l, a)) x)
        (toForm (conjugateLp g.1 (L (l, J)).1 x)) 0) ∧
      HasDerivAt (fun s : ℝ => P.condition (l₀ + s • l)
        (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A + s • a)) (L (l, J)).2 0 := by
    subst ha
    constructor
    · filter_upwards [(h l J w hJ).1, coeFn_conjugateLp g.1 (L (l, J)).1] with x hx hx'
      rw [hx', toForm_conjugate]
      exact hasDerivAt_sliceEquation hP g.1.2 hA.1 (isConnection_toForm hJ.isSmooth) hx
    · refine (h l J w hJ).2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      have h1 := hP.isCondition.apply_gaugeTransform hA g (l₀ + s • l) (J := s • J) (hJ.smul s)
      have h2 : (s • fun x => twistForm g.1.1 x (toForm (w x))) =
          fun x => toForm (conjugate g.1.1 x (s • w x)) := funext fun x => by
        rw [toForm_conjugate, toForm.map_smul, (twistForm g.1.1 x).map_smul]
        rfl
      have h3 : (s • fun x => toForm (w x)) = fun x => toForm (s • w x) := funext fun x =>
        (toForm.map_smul _ _).symm
      exact (congrArg (fun p => P.condition _ (_ + p)) h2).trans
        (h1.trans (congrArg (fun p => P.condition _ (_ + p)) h3.symm))
  intro l J w hJ
  refine key l (isJet_conjugateJets_symm g hJ) (funext fun x => ?_)
  rw [← toForm_conjugate]
  exact congrArg toForm (conjugate_conjugate_inv (ne_zero_of_mem_gaugeGroup g.1.2) _).symm

/-- **Gauge transforms of regular solutions are regular.** -/
theorem IsRegular.of_isGaugeEquivalent [T2Space M] (hP : P.IsGaugeInvariant) {l : Λ}
    {A B : M → FormSpace} (hA : F.theory.IsField A) (hB : F.theory.IsField B)
    (h : F.IsGaugeEquivalent A B) (hr : P.IsRegular (l, A)) : P.IsRegular (l, B) := by
  obtain ⟨g, rfl⟩ := exists_boundedGaugeGroup hA hB h
  obtain ⟨L, hL, hi⟩ := hr
  have h1 := hL.gaugeTransform hP hA g⁻¹
  refine ⟨_, ?_, (ContinuousLinearMap.isInvertible_equiv.comp (hi.comp
    ContinuousLinearMap.isInvertible_equiv) : ContinuousLinearMap.IsInvertible
      ((conjugateValue Φ (g⁻¹).1).toContinuousLinearMap ∘L L ∘L
        (conjugateVariation Λ g⁻¹).symm.toContinuousLinearMap))⟩
  have h2 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
  rwa [h2] at h1

/-- Transforms of solutions are solutions. -/
theorem IsGaugeInvariant.isInvariant [T2Space M] (hP : P.IsGaugeInvariant)
    {K : Set (Λ × (M → FormSpace))} (hK : ∀ z ∈ K, ∀ A, F.IsGaugeEquivalent z.2 A → (z.1, A) ∈ K) :
    P.IsInvariant K where
  mem_solutions {z B} hz hB h := by
    refine ⟨⟨hB, ?_, ?_⟩, hK z hz.2 B h⟩
    · obtain ⟨u, hu, rfl⟩ := h
      funext x
      have h1 := equation_gaugeTransform (P.metric z.1) (inv_mem_gaugeGroup hu) hz.1.isField.1 x
      simp only [inv_inv] at h1
      have h2 := congrFun hz.1.equation_eq_zero x
      rw [equation] at h2 ⊢
      rw [h1, hP.term_gaugeTransform z.1 x hz.1.isField.1 hu, ← map_add, h2]
      exact map_zero _
    · exact (hP.isCondition.eq_of_isGaugeEquivalent z.1 hz.1.isField h).symm.trans
        hz.1.condition_eq_zero

/-- The invariance of levels of a condition. -/
theorem IsGaugeInvariant.level (hP : P.IsGaugeInvariant) {c : Λ → (M → FormSpace) → ℝ}
    (hc : F.theory.IsCondition c) (a : ℝ) : (P.level c a).IsGaugeInvariant where
  term_gaugeTransform := hP.term_gaugeTransform
  isCondition := hP.isCondition.prodMk (hc.comp (f := fun p => p.2 - a) (by fun_prop))

end Problem

/-- **The problem of a family of perturbations is invariant** under gauge transformations. -/
theorem Family.isGaugeInvariant_problem [T2Space M] [I.Boundaryless] (P : Family F Λ)
    {C : Λ → (M → FormSpace) → Φ} (hC : F.theory.IsCondition C) :
    (P.problem C).IsGaugeInvariant where
  term_gaugeTransform l A u x hA hu := by
    ext i : 1
    rw [twistForm_apply, inv_inv]
    exact P.term_gaugeTransform hA hu x i
  isCondition := hC

end FurtherProofs.Orbifold
