/-
The classes of flat circle connections on the torus as a manifold.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.FlatVariation
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Charts
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Periods
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The moduli space of flat circle connections on the torus

As the bundle is a product, the constants act trivially on the lines, and the periods identify the
classes `M_*` of flat connections of the circle bundle on the torus with the torus.  For the manifold
structure carried over, smooth families have smooth classes, the translates are local smooth representatives, and
the differential of the projection is the map of periods: onto, with the exact variations as its
kernel on the closed ones.

## Main definitions

* `FurtherTheory.ChernSimons.TorusModuli.classHomeomorph`: the homeomorphism with the torus.

## Main results

* `FurtherTheory.ChernSimons.TorusModuli.base_clauses`: the quotient manifold.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Real Topology
open Manifold (FlatTorus)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

open _root_.ChernSimons _root_.ChernSimons.CircleTorus

attribute [local instance] torusAction

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

variable (D : UniversalData (𝓡 1) Circle ξ lam)

/-- Every flat connection of the torus is in `𝒜♭_*`. -/
theorem mem_flatStar {A : torusBundle.Connection}
    (h : A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth) :
    A ∈ flatStar D torusBundle :=
  ⟨h, hasSmallestStabiliser A, fun φ hφ =>
    actsTrivially_of_section D (s := fun x : FlatTorus 2 => (x, (1 : Circle)))
      (contMDiff_id.prodMk contMDiff_const) (fun _ => rfl) ((hasSmallestStabiliser A φ).1 hφ) A⟩

/-- The translate as a point of `𝒜♭_*`. -/
def starModel (p : Plane) : flatStar D torusBundle :=
  ⟨model p, mem_flatStar D (model_mem_flatConnections p)⟩

variable {D} in
/-- The periods of a class, modulo one. -/
def classPeriods : StarModuli D torusBundle → FlatTorus 2 :=
  Quot.lift (fun A : flatStar D torusBundle => FlatTorus.proj (periods A.1))
    fun _ _ ⟨_, h⟩ => (proj_periods_of_isPullback h).symm

variable {D} in
/-- The periods of the class of a connection. -/
theorem classPeriods_mk (A : flatStar D torusBundle) :
    classPeriods (StarModuli.mk D torusBundle A) = FlatTorus.proj (periods A.1) := rfl

/-- The classes correspond to the points of the torus. -/
theorem bijective_classPeriods : Function.Bijective (classPeriods (D := D)) := by
  refine ⟨fun x y h => ?_, fun t => ?_⟩
  · induction x using Quot.ind with
    | _ A => induction y using Quot.ind with
      | _ B =>
        obtain ⟨φ, hφ⟩ := exists_isPullback B.2.1 A.2.1 (Eq.symm h)
        exact Quot.sound ⟨φ, hφ⟩
  · refine ⟨StarModuli.mk D torusBundle (starModel D (FlatTorus.lift t)), ?_⟩
    rw [classPeriods_mk]
    exact (congrArg FlatTorus.proj (periods_model _)).trans (FlatTorus.proj_lift t)

/-- The topology of the periods. -/
@[implicit_reducible]
def classTopology : TopologicalSpace (StarModuli D torusBundle) :=
  TopologicalSpace.induced classPeriods inferInstance

/-- The classes are homeomorphic to the torus. -/
def classHomeomorph :
    letI := classTopology D
    StarModuli D torusBundle ≃ₜ FlatTorus 2 :=
  letI := classTopology D
  (Equiv.ofBijective _ (bijective_classPeriods D)).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The charts of the classes. -/
@[implicit_reducible]
def classCharts :
    letI := classTopology D
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (StarModuli D torusBundle) :=
  letI := classTopology D
  charts (classHomeomorph D)

/-- They form a smooth atlas. -/
theorem isManifold_classCharts :
    letI := classTopology D
    letI := classCharts D
    IsManifold (𝓡 2) ∞ (StarModuli D torusBundle) :=
  letI := classTopology D
  isManifold_charts (classHomeomorph D)

/-- The periods read on the axes, as functions of the parameter. -/
theorem contDiff_coeff_axis {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : V → torusBundle.Connection} (hγ : torusBundle.IsSmoothFamily γ) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : V × ℝ => coeff (γ p.1) (p.2 • axis i) (axis i) := by
  have hflat : torusBundle.IsSmoothFamily fun _ : V => flatConnection :=
    flatConnection.2.contMDiff.comp contMDiff_snd
  have h : ContDiff ℝ ∞ fun p : V × ℝ => ((p.1, p.2 • axis i) : V × Plane) :=
    contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  exact contDiff_const.mul
    (((contDiff_coefficient hγ i).comp h).sub ((contDiff_coefficient hflat i).comp h))

/-- The periods of a smooth family are smooth. -/
theorem contDiff_periods {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : V → torusBundle.Connection} (hγ : torusBundle.IsSmoothFamily γ) :
    ContDiff ℝ ∞ fun v => periods (γ v) :=
  (contDiff_piLp 2).2 fun i => contDiff_const.mul (contDiff_intervalIntegral_of_contDiff
    (ψ := fun v s => coeff (γ v) (s • axis i) (axis i)) (contDiff_coeff_axis hγ i))

/-- The derivative of the periods along a curve are the periods of its variation. -/
theorem fderiv_periods {γ : ℝ → torusBundle.Connection} (hγ : torusBundle.IsSmoothFamily γ)
    {a : torusBundle.Variation} (ha : torusBundle.HasVariation γ 0 1 a) :
    fderiv ℝ (fun t => periods (γ t)) 0 (1 : ℝ) = varPeriods a := by
  refine PiLp.ext fun i => ?_
  set g : ℝ × ℝ → ℝ := fun p => coeff (γ p.1) (p.2 • axis i) (axis i) with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_coeff_axis hγ i
  set L : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s =>
    (fderiv ℝ g (t, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) with hLdef
  have hL : ∀ t s, HasFDerivAt (fun t' => g (t', s)) (L t s) t := fun t s =>
    HasFDerivAt.comp (f := fun t' : ℝ => (t', s)) t (hg.differentiable (by simp) (t, s)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t s)
  have hLc : Continuous (Function.uncurry L) :=
    (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  have hint := hasFDerivWithinAt_intervalIntegral_of_convex (ψ := fun t s => g (t, s)) (D := L)
    (K := univ) convex_univ (fun t _ => (hg.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    (fun t _ s _ => (hL t s).hasFDerivWithinAt) hLc.continuousOn (mem_univ (0 : ℝ))
  have hval : ∀ s, L 0 s 1 = varCoeff a (s • axis i) (axis i) := fun s => by
    have h1 := (hL 0 s).hasDerivAt
    have h2 : HasDerivAt (fun t => g (t, s)) (varCoeff a (s • axis i) (axis i)) 0 := by
      have h3 := ((hasDerivAt_coefficient ha i (FlatTorus.proj (s • axis i))).sub_const
        (coefficient flatConnection i (FlatTorus.proj (s • axis i)))).const_mul
          CircleLevel.expSpeed⁻¹
      simp only [zero_add, smul_eq_mul, mul_one] at h3
      exact h3
    exact h1.unique h2
  have hp := ((contDiff_periods hγ).differentiable (by simp) 0).hasFDerivAt
  have hpi := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp 0 hp)
  have hq : HasFDerivAt (fun t => periods (γ t) i)
      ((2 * π)⁻¹ • ∫ s in (0 : ℝ)..1, L 0 s) 0 :=
    (hasFDerivWithinAt_univ.1 hint).const_mul (2 * π)⁻¹
  show (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (fderiv ℝ (fun t => periods (γ t)) 0 1) = _
  refine (congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) (hpi.unique hq)).trans ?_
  have hii : IntervalIntegrable (fun s => L 0 s) MeasureTheory.volume 0 1 :=
    (hLc.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).intervalIntegrable 0 1
  rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply hii]
  simp only [hval, smul_eq_mul]
  rfl

/-- **The quotient manifold**: smooth families have smooth classes, the translates are local smooth
representatives, and the differential of the projection is the map of periods. -/
theorem base_clauses :
    letI := classTopology D
    letI := classCharts D
    haveI := isManifold_classCharts D
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → flatStar D torusBundle), torusBundle.IsSmoothFamily (fun v => (γ v).1) →
        ContMDiff 𝓘(ℝ, V) (𝓡 2) ∞ fun v => StarModuli.mk D torusBundle (γ v)) ∧
      (∀ m, ∃ (U : Set (StarModuli D torusBundle))
          (s : StarModuli D torusBundle → flatStar D torusBundle),
        IsOpen U ∧ m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D torusBundle (s x) = x) ∧
        ContMDiffOn ((𝓡 2).prod torusBundle.IQ.tangent) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
          (fun z : StarModuli D torusBundle × TangentBundle torusBundle.IQ torusBundle.bundle.E =>
            @id (EuclideanSpace ℝ (Fin 1)) ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)) ∧
      (∀ γ : ℝ → flatStar D torusBundle, torusBundle.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
        torusBundle.HasVariation (fun t => (γ t).1) 0 1 a →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => StarModuli.mk D torusBundle (γ t)) 0 (1 : ℝ) =
            varPeriods a) ∧
      ∀ A : flatStar D torusBundle,
        (∀ v : EuclideanSpace ℝ (Fin 2), ∃ a : torusBundle.Variation,
          a.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth
            A.1.1 ∧ varPeriods a = v) ∧
        ∀ a : torusBundle.Variation,
          a.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth
            A.1.1 → (varPeriods a = 0 ↔ torusBundle.IsExactVariation A.1 a) := by
  let _ := classTopology D
  let _ := classCharts D
  have := isManifold_classCharts D
  set e := classHomeomorph D
  have hmk : ∀ A, StarModuli.mk D torusBundle A = e.symm (FlatTorus.proj (periods A.1)) :=
    fun A => (e.symm_apply_apply _).symm
  refine ⟨fun V _ _ _ γ hγ => ?_, fun m => ?_, fun γ hγ a ha => ?_, fun A => ⟨fun v => ?_,
    fun a ha => varPeriods_eq_zero_iff ha⟩⟩
  · simp only [hmk]
    exact (contMDiff_charts_symm e).comp
      ((FlatTorus.contMDiff_proj ∞).comp (contDiff_periods hγ).contMDiff)
  · refine ⟨e ⁻¹' (extChartAt (𝓡 2) (e m)).source,
      fun x => starModel D (extChartAt (𝓡 2) (e m) (e x)),
      e.continuous.isOpen_preimage _ (isOpen_extChartAt_source _), mem_extChartAt_source _,
      fun x hx => ?_, ?_⟩
    · refine e.injective ((classPeriods_mk _).trans ?_)
      exact (congrArg FlatTorus.proj (periods_model _)).trans (FlatTorus.proj_extChartAt _ hx)
    · have hq : ContMDiffOn (𝓡 2) 𝓘(ℝ, Plane) ∞ (fun x => extChartAt (𝓡 2) (e m) (e x))
          (e ⁻¹' (extChartAt (𝓡 2) (e m)).source) :=
        ((contMDiffOn_extChartAt (n := ∞)).mono (by simp)).comp
          (contMDiff_charts e).contMDiffOn fun x hx => hx
      exact ContMDiff.comp_contMDiffOn
        (f := fun z : StarModuli D torusBundle ×
            TangentBundle torusBundle.IQ torusBundle.bundle.E =>
          ((extChartAt (𝓡 2) (e m) (e z.1), z.2) :
            Plane × TangentBundle torusBundle.IQ torusBundle.bundle.E))
        isSmoothFamily_model
        ((hq.comp contMDiffOn_fst fun z hz => hz.1).prodMk contMDiffOn_snd)
  · have hd : HasFDerivAt (fun t => periods (γ t).1)
        (fderiv ℝ (fun t => periods (γ t).1) 0) 0 :=
      ((contDiff_periods hγ).differentiable (by simp) 0).hasFDerivAt
    have hp : HasMFDerivAt 𝓘(ℝ, Plane) (𝓡 2) FlatTorus.proj (periods (γ 0).1)
        (ContinuousLinearMap.id ℝ Plane) := by
      have := ((FlatTorus.contMDiff_proj (d := 2) 1 (periods (γ 0).1)).mdifferentiableAt
        one_ne_zero).hasMFDerivAt
      rwa [FlatTorus.mfderiv_proj] at this
    have h := (hasMFDerivAt_charts_symm e (FlatTorus.proj (periods (γ 0).1))).comp (0 : ℝ)
      (hp.comp (0 : ℝ) hd.hasMFDerivAt)
    rw [show (fun t => StarModuli.mk D torusBundle (γ t)) =
      e.symm ∘ FlatTorus.proj ∘ fun t => periods (γ t).1 from funext fun t => hmk (γ t), h.mfderiv]
    exact fderiv_periods hγ ha
  · have hline : torusBundle.IsSmoothFamily fun t : ℝ => model (periods A.1 + t • v) :=
      isSmoothFamily_model.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    obtain ⟨L, hL, -⟩ := SurfaceBundle.exists_hasVariation
      (γ := fun t : ℝ => model (periods A.1 + t • v)) hline
    refine ⟨L 0 1, ⟨(L 0 1).2, fun q x y => ?_⟩, ?_⟩
    · have h := (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hline
        (fun t => model_mem_flatConnections _) (hL 0 1)).2 q x y
      simp only [PrincipalBundle.covariantExtDerivOneForm, CircleLevel.lie_eq_zero] at h ⊢
      exact h
    · rw [← fderiv_periods hline (hL 0 1)]
      simp only [periods_model]
      have hd : HasFDerivAt (fun t : ℝ => periods A.1 + t • v)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add _
      rw [hd.fderiv]
      simp

end FurtherTheory.ChernSimons.TorusModuli
