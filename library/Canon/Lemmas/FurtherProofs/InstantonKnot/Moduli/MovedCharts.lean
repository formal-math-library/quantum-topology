/-
Gauge transforms of parametrisations of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SliceChart

/-!
# Gauge transforms of parametrisations of solutions

A gauge transformation carries the small solutions of the equation with gauge fixing at a connection
to those at its transform.  So it carries parametrisations with gauge fixing to such ones.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSliceMap.gaugeTransform`: the equation with gauge fixing
  at a transform.
* `FurtherProofs.InstantonKnot.IsSliceChart.smul`: transforms of parametrisations.
* `FurtherProofs.InstantonKnot.Perturbation.orbitDensity_smul`: their densities.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Function Module Filter Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Images of parametrised zeros under an isomorphism. -/
theorem IsZeroChart.comp_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Z : X → Prop} {Z' : Y → Prop} {r : ℝ} {k : ℕ}
    {j : EuclideanSpace ℝ (Fin k) → X} (h : IsZeroChart Z univ r j) (e : X ≃L[ℝ] Y)
    (he : ∀ x, Z' (e x) ↔ Z x) : IsZeroChart Z' univ r (e ∘ j) where
  apply_zero := by rw [comp_apply, h.apply_zero, map_zero]
  contDiffOn := e.contDiff.comp_contDiffOn h.contDiffOn
  injOn := e.injective.comp_injOn h.injOn
  mem _ := mem_univ _
  apply hs := (he _).2 (h.apply hs)
  injective_fderiv {s} hs := by
    rw [e.comp_fderiv]
    exact e.injective.comp (h.injective_fderiv hs)
  eventually_mem_image {U} hU := by
    have h1 : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
    filter_upwards [h1.eventually (h.eventually_mem_image hU)] with y hy hZ
    obtain ⟨s, hs, hsy⟩ := hy ((he _).1 (by rwa [e.apply_symm_apply]))
    exact ⟨s, hs, by rw [comp_apply, hsy, e.apply_symm_apply]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

open QuaternionBundle PropertyP

/-- **The equation with gauge fixing at a transform.** -/
theorem Problem.IsSliceMap.gaugeTransform {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} (hP : P.IsGaugeInvariant)
    {l₀ : Λ} {A : M → FormSpace} (hA : F.theory.IsField A) (g : F.boundedGaugeGroup)
    {S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (h : P.IsSliceMap (l₀, A) S) :
    P.IsSliceMap (l₀, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A)
      (conjugateValue Φ g.1 ∘ S ∘ (conjugateVariation Λ g).symm) where
  continuous := (conjugateValue Φ g.1).continuous.comp
    (h.continuous.comp (conjugateVariation Λ g).symm.continuous)
  apply_eq l J w hJ := by
    have h1 := isJet_conjugateJets_symm g hJ
    have h2 (x : M) : conjugate g.1.1 x (conjugate (g⁻¹).1.1 x (w x)) = w x :=
      conjugate_conjugate_inv (ne_zero_of_mem_gaugeGroup g.1.2) _
    obtain ⟨h3, h4⟩ := h.apply_eq l h1
    refine ⟨?_, h4.trans ((hP.isCondition.apply_gaugeTransform hA g (l₀ + l) h1).symm.trans
      (congrArg (fun a => P.condition (l₀ + l) (_ + a)) (funext fun x => congrArg toForm (h2 x))))⟩
    filter_upwards [h3, coeFn_conjugateLp g.1 (S (l, (conjugateJets g).symm J)).1] with x hx hx'
    have h5 := hP.sliceEquation_gaugeTransform g.1.2 hA.1 (isConnection_toForm h1.isSmooth) l₀ l x
    simp only [← toForm_conjugate, h2] at h5
    exact (congrArg toForm hx').trans ((toForm_conjugate _ _ _).trans
      ((congrArg (twistForm g.1.1 x) hx).trans h5.symm))

variable {P : Perturbation F} {K : Set (Unit × (M → FormSpace))}
  [P.problem.IsInvariant K] {k : ℕ} {r : ℝ} {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}
  {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K}

/-- **Gauge transforms of parametrisations** with gauge fixing. -/
theorem IsSliceChart.smul (h : IsSliceChart r j γ) (g : F.boundedGaugeGroup) :
    IsSliceChart r (conjugateJets g ∘ j) fun s => g • γ s where
  exists_isZeroChart := by
    obtain ⟨C, hC, h1⟩ := h.exists_isZeroChart
    refine ⟨C, hC, h1.comp_equiv _ fun J => ?_⟩
    have hP := (P.family Unit).isGaugeInvariant_problem
      (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))
    have h2 := (P.isSliceMap_sliceMap (γ 0).isSolution hC).gaugeTransform hP
      (γ 0).isSolution.isField g
    have h3 := congrFun (h2.eq (P.isSliceMap_sliceMap (g • γ 0).isSolution hC))
      ((), conjugateJets g J)
    have h4 : (Problem.conjugateVariation Unit g).symm ((), conjugateJets g J) = ((), J) :=
      (Problem.conjugateVariation Unit g).symm_apply_apply ((), J)
    have h5 := (congrArg (fun v : Unit × F.imaginaryForms.jets => conjugateLp g.1
      (P.sliceMap (γ 0).isSolution.isField.1 (γ 0).isSolution.isField.2 hC v.2)) h4).symm.trans
        (congrArg Prod.fst h3)
    exact (Eq.congr_left h5.symm).trans (conjugateLp g.1).map_eq_zero_iff
  isTranslate s hs := by
    obtain ⟨w, hw, h1⟩ := h.isTranslate s hs
    refine ⟨_, isJet_conjugateJets g hw, Prod.ext rfl ?_⟩
    have h2 : (γ s).field = (γ 0).field + fun x => toForm (w x) := congrArg Prod.snd h1
    refine (congrArg (F.gaugeTransform fun x => (g.1.1 x)⁻¹) h2).trans
      ((gaugeTransform_inv_add g.1.2 _ _).trans (congrArg _ (funext fun x => ?_)))
    exact (toForm_conjugate _ _ _).symm

variable [SigmaCompactSpace M]

/-- **Gauge transforms of parametrisations** have the same density. -/
theorem Perturbation.orbitDensity_smul
    (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (g : F.boundedGaugeGroup) {s : EuclideanSpace ℝ (Fin k)}
    (hγ : ContinuousAt γ s) : orbitDensity (Problem.coordinates k) (fun u => g • γ u) s =
      orbitDensity (Problem.coordinates k) γ s := by
  obtain ⟨R, hR⟩ := exists_coordinates_smul_eq hreg hC g (γ s)
  have h1 : (fun u => Problem.coordinates k (g • γ s) (g • γ u)) =ᶠ[𝓝 s]
      fun u => R (Problem.coordinates k (γ s) (γ u)) := hγ.eventually hR
  have h2 : |(R : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det| = 1 :=
    (LinearMap.normDet_eq_abs_det _).symm.trans R.toLinearIsometry.normDet_eq_one
  have h3 := R.toContinuousLinearEquiv.comp_fderiv
    (f := fun u => Problem.coordinates k (γ s) (γ u)) (x := s)
  have h4 (A B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
      (A ∘L B).det = A.det * B.det := LinearMap.det_comp _ _
  rw [orbitDensity, orbitDensity, h1.fderiv_eq]
  refine (congrArg (|·.det|) h3).trans ?_
  rw [h4, abs_mul]
  exact (congrArg (· * _) h2).trans (one_mul _)

end FurtherProofs.InstantonKnot
