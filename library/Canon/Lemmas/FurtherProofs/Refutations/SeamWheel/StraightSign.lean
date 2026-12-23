/-
Configuration integrals in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightLocal

/-!
# Signs of configuration integrals

A configuration integral that lives in one product of charts has the sign of its coefficient in
straight coordinates.  If the form of the edges is a sum of pull-backs of volume forms, an edge in
these coordinates is the sum of the volume forms of the maps read there.

## Main results

* `FurtherProofs.configurationIntegral_sign`: **the sign of the integral.**
* `FurtherProofs.straightValue_edge`: **an edge in straight coordinates.**

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Function MeasureTheory Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {x₀ : Fin k → P.M}
  {y₀ : Fin m → P.N}

/-- A product of factors in straight coordinates. -/
theorem wedgeValue_straightList (hincl : G.incl = P.incl) (L : List (PointFactor n k m P.M P.N))
    {v : ConfigurationVector n k m} (hv : v ∈ straightRegion P x₀ y₀) {q : ℕ}
    (w : Fin q → ConfigurationVector n k m) : wedgeValue (straightList x₀ y₀ G L v) w =
      wedgeValue (L.map fun j => (⟨j.degree, j.value G (straightBulk P x₀ v)
        (straightBoundary P y₀ v)⟩ : HomForm (ConfigurationVector n k m)))
          (straightTangent P x₀ y₀ v ∘ w) := by
  rw [← wedgeValue_map_comp, List.map_map]
  exact congrArg (wedgeValue · w) (List.map_congr_left fun j _ =>
    congrArg (Sigma.mk j.degree) (straightValue_eq hincl hv j).symm)

open Classical in
/-- **The sign of a configuration integral** that lives in one product of charts. -/
theorem configurationIntegral_sign (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    {L : List (PointFactor n k m P.M P.N)} (hL : ∀ j ∈ L, j.IsRegular)
    (hsupp : ∀ x y, Injective (configurationPoint P.incl x y) →
      ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
        (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) →
          ∀ w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m,
            wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
              HomForm (ConfigurationVector n k m))) w = 0)
    {κ : ℝ} (h : ∀ v ∈ straightInterior P x₀ y₀, 0 ≤ κ * (straightSign P x₀ y₀ v *
      wedgeValue (straightList x₀ y₀ G L v) (configurationBasis n k m))) :
    ∃ r : ℝ, configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
          HomForm (ConfigurationVector n k m))) w : ℂ)) = r ∧ 0 ≤ κ * r ∧
      ((∃ v ∈ straightInterior P x₀ y₀, 0 < κ * (straightSign P x₀ y₀ v *
        wedgeValue (straightList x₀ y₀ G L v) (configurationBasis n k m))) → 0 < κ * r) := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  -- the integrand, cut off where points coincide
  set F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ := fun x y w =>
    if Injective (configurationPoint P.incl x y) then
      (wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k m))) w : ℂ) else 0
  have hF : IsTopForm F := fun x y => by
    by_cases hxy : Injective (configurationPoint P.incl x y)
    · obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (L.map fun j =>
        (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector n k m))) (k * (n + 1) + m * n)
      exact ⟨Complex.ofRealLI.toLinearMap.compAlternatingMap Ω, fun w =>
        (if_pos hxy).trans (congrArg (fun r : ℝ => (r : ℂ)) (hΩ w).symm)⟩
    · exact ⟨0, fun w => if_neg hxy⟩
  have hne {x : Fin k → P.M} {y : Fin m → P.N} (hx : Injective x) (hy : Injective y)
      (hi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) : Injective (configurationPoint P.incl x y) :=
    hx.sumElim ((injective_incl P).comp hy) fun v b e =>
      ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi v)
        (e ▸ isBoundaryPoint_incl P (y b))
  obtain ⟨hint, hF'⟩ := configurationIntegral_congr (oM := P.orientation)
    (oN := P.boundaryOrientation) (F := fun x y w => (wedgeValue (L.map fun j =>
      (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector n k m))) w : ℂ)) (F' := F)
    fun x y hx hy hi w => (if_pos (hne hx hy hi)).symm
  have h1 := isConfigurationIntegrable_regular hincl heta L hL 1
  simp only [one_mul] at h1
  replace hint := hint.1 h1
  have hsupp' : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F x y w = 0 := fun x y hxy w => by
    by_cases h' : Injective (configurationPoint P.incl x y)
    · exact (if_pos h').trans (congrArg (fun r : ℝ => (r : ℂ)) (hsupp x y h' hxy w))
    · exact if_neg h'
  rw [hF']
  set f : ConfigurationVector n k m → ℝ := fun v => straightSign P x₀ y₀ v *
    wedgeValue (straightList x₀ y₀ G L v) (configurationBasis n k m)
  have hf : ∀ v ∈ straightInterior P x₀ y₀, straightCoefficient P x₀ y₀ F v = (f v : ℂ) :=
    fun v hv => by
      rw [straightCoefficient, Complex.ofReal_mul,
        show F _ _ _ = _ from if_pos (injective_configurationPoint hv)]
      exact congrArg (_ * ·) (congrArg (fun r : ℝ => (r : ℂ))
        (wedgeValue_straightList hincl L hv.1.1 _).symm)
  have hS : MeasurableSet (straightInterior P x₀ y₀) := isOpen_straightInterior.measurableSet
  have hnull := ae_straightTarget_eq_straightInterior (P := P) (x₀ := x₀) (y₀ := y₀)
  have hfint : IntegrableOn f (straightInterior P x₀ y₀) := by
    have h1 := (integrableOn_congr_set_ae hnull).1
      ((isConfigurationIntegrable_iff_straight hF hsupp').1 hint)
    exact ((integrableOn_congr_fun hf hS).1 h1).re
  have hval : configurationIntegral P.orientation P.boundaryOrientation F =
      ((∫ v in straightInterior P x₀ y₀, f v : ℝ) : ℂ) := by
    rw [configurationIntegral_eq_straight hF hsupp' hint, setIntegral_congr_set hnull,
      setIntegral_congr_fun hS hf]
    exact integral_ofReal
  have hcont : ContinuousOn f (straightInterior P x₀ y₀) := by
    refine (continuousOn_straightSign.mono fun v hv => hv.1.1).mul
      (continuousOn_wedgeValue L (fun j => j.degree) (fun v j => straightValue P x₀ y₀ G v j)
        (fun j hj => ?_) _ continuousOn_const)
    have h1 := continuousOn_straightValue_comp (R := straightInterior P x₀ y₀) (Bl := fun v => v)
      heta contDiff_id (fun v hv => hv.1.1) (hL j hj) fun p p' hp v hv =>
        (injective_configurationPoint hv).ne (PointFactor.ne_of_pointPair (hL j hj) hp)
    refine h1.congr fun v _ => ContinuousAlternatingMap.ext fun u => ?_
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_fun_id]
    rfl
  refine ⟨_, hval, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact setIntegral_nonneg hS h
  · rintro ⟨v, hv, hpos⟩
    rw [← integral_const_mul]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hS).2
      (Eventually.of_forall h)) (hfint.const_mul κ)).2 ?_
    have hopen : IsOpen (Function.support (fun v => κ * f v) ∩ straightInterior P x₀ y₀) := by
      rw [inter_comm]
      exact (continuousOn_const.mul hcont).isOpen_inter_preimage isOpen_straightInterior
        isOpen_compl_singleton
    exact hopen.measure_pos volume ⟨v, hpos.ne', hv⟩

variable (P x₀ y₀) in
/-- The point of a configuration with given straight coordinates. -/
abbrev straightPoint (v : ConfigurationVector n k m) : Fin k ⊕ Fin m → P.M :=
  configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v)

/-- The differential of a point in straight coordinates off the boundary. -/
theorem hasMFDerivAt_straightPoint {v : ConfigurationVector n k m}
    (hv : v ∈ straightInterior P x₀ y₀) (p : Fin k ⊕ Fin m) :
    HasMFDerivAt 𝓘(ℝ, ConfigurationVector n k m) (𝓡∂ (n + 1))
      (fun u => straightPoint P x₀ y₀ u p) v
      ((configurationPointDeriv P.incl (straightBoundary P y₀ v) p).comp
        (straightTangent P x₀ y₀ v)) := by
  rcases p with i | b
  · exact hasMFDerivAt_straightBulk hv.1.1 (hv.2 i)
  · exact (HasMFDerivAt.comp (f := fun u => straightBoundary P y₀ u b) (g := P.incl) v
      ((P.smooth_incl _).mdifferentiableAt (by simp)).hasMFDerivAt
        (hasMFDerivAt_straightBoundary hv.1.1 b)).congr_mfderiv rfl

theorem coordinateDet_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ} (π : V →L[ℝ] (Fin p → ℝ)) (A : W →L[ℝ] V) :
    (coordinateDet π).compContinuousLinearMap A = coordinateDet (π.comp A) :=
  rfl

/-- The differential of a map of two points in straight coordinates. -/
theorem exists_hasFDerivAt_straightPoints {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : P.M × P.M → V} {v : ConfigurationVector n k m} (hv : v ∈ straightInterior P x₀ y₀)
    {p p' : Fin k ⊕ Fin m}
    (hg : MDifferentiableAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) g
      (straightPoint P x₀ y₀ v p, straightPoint P x₀ y₀ v p')) :
    ∃ L : ConfigurationVector n k m →L[ℝ] V,
      HasFDerivAt (fun u => g (straightPoint P x₀ y₀ u p, straightPoint P x₀ y₀ u p')) L v ∧
      ∀ w, L w = mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) g
        (straightPoint P x₀ y₀ v p, straightPoint P x₀ y₀ v p')
          (configurationPointDeriv P.incl (straightBoundary P y₀ v) p (straightTangent P x₀ y₀ v w),
            configurationPointDeriv P.incl (straightBoundary P y₀ v) p'
              (straightTangent P x₀ y₀ v w)) :=
  ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 (hg.hasMFDerivAt.comp v
    ((hasMFDerivAt_straightPoint hv p).prodMk (hasMFDerivAt_straightPoint hv p'))), fun _ => rfl⟩

/-- **An edge in straight coordinates.** -/
theorem straightValue_edge (hincl : G.incl = P.incl) {ι : Type*} [Fintype ι]
    {g : ι → P.M × P.M → Fin n → ℝ}
    (heta : ∀ x : P.M × P.M, x.1 ≠ x.2 →
      (∀ i, ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Fin n → ℝ) ∞ (g i) x) ∧
      G.eta x = ∑ i, coordinateDet (V := EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)))
          (mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Fin n → ℝ) (g i) x))
    {v : ConfigurationVector n k m} (hv : v ∈ straightInterior P x₀ y₀) {p p' : Fin k ⊕ Fin m}
    (hp : p ≠ p') : straightValue P x₀ y₀ G v (PointFactor.edge p p') =
      ∑ i, coordinateDet (fderiv ℝ (fun u =>
        g i (straightPoint P x₀ y₀ u p, straightPoint P x₀ y₀ u p')) v) := by
  obtain ⟨hg, he⟩ := heta (straightPoint P x₀ y₀ v p, straightPoint P x₀ y₀ v p')
    ((injective_configurationPoint hv).ne hp)
  choose L hL hLw using fun i =>
    exists_hasFDerivAt_straightPoints hv ((hg i).mdifferentiableAt (by simp))
  rw [← straightValue_eq hincl hv.1.1]
  refine ContinuousAlternatingMap.ext fun (w : Fin n → ConfigurationVector n k m) => ?_
  have h1 : (∑ i, coordinateDet (fderiv ℝ (fun u =>
      g i (straightPoint P x₀ y₀ u p, straightPoint P x₀ y₀ u p')) v)) w =
        ∑ i, coordinateDet (L i) w := by
    rw [ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [(hL i).fderiv]
  refine Eq.trans ?_ h1.symm
  show (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
    from G.eta (configurationPoint G.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p,
      configurationPoint G.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p'))
        (fun j => (configurationPointDeriv G.incl (straightBoundary P y₀ v) p
          (straightTangent P x₀ y₀ v (w j)),
            configurationPointDeriv G.incl (straightBoundary P y₀ v) p'
              (straightTangent P x₀ y₀ v (w j)))) = _
  rw [hincl]
  refine (congrArg (fun X : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    [⋀^Fin n]→L[ℝ] ℝ => X fun j => (configurationPointDeriv P.incl (straightBoundary P y₀ v) p
      (straightTangent P x₀ y₀ v (w j)), configurationPointDeriv P.incl (straightBoundary P y₀ v) p'
        (straightTangent P x₀ y₀ v (w j)))) he).trans ?_
  refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (AngularForm.detForm (Pi.basisFun ℝ (Fin n))) (funext fun j => (hLw i (w j)).symm)

end FurtherProofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
