/-
The line bundle with connection over the classes of flat connections.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.Analysis.RadialPrimitive
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentForm
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentFrames
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# The prequantum line bundle over the classes

The coefficients of the unit sections of parametrisations are unit frames of a line bundle over
the classes of flat connections, their forms define a unitary connection whose parallel sections
are the transports, and its curvature is given by the descended two-form.

## Main results

* `ChernSimons.StarModuli.LineData.hasDerivAt_transition`: the derivative of a transition
  function along a curve.
* `ChernSimons.StarModuli.exists_lineBundle`: the bundle with connection.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.StarModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]
  {L : ∀ A' A : flatStar D P, D.line (P.field A'.1).surface.orientation (P.field A'.1).connection
      →ₗ[ℂ] D.line (P.field A.1).surface.orientation (P.field A.1).connection}

variable (D P) in
/-- A parametrisation with a unit section over it of known transport. -/
structure Frame (n : ℕ) [TopologicalSpace (StarModuli D P)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
    [IsManifold (𝓡 n) ∞ (StarModuli D P)] where
  /-- The parametrisation. -/
  param : Parametrisation D P n
  /-- The section. -/
  sec : ∀ v, D.line (P.field (param.family v).1).surface.orientation (P.field (param.family
      v).1).connection
  /-- Its form. -/
  theta : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ
  /-- It has unit norm. -/
  isUnit : ∀ v, IsUnitVector D (sec v)
  /-- The form is smooth. -/
  contDiff_theta : ContDiff ℝ ∞ theta
  /-- The transports of the section. -/
  law : ∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c → ∀ a b T,
    IsTransport D P (fun t => (param.family (c t)).1) a b T →
      T (sec (c a)) = Complex.exp (-Complex.I *
        ((∫ t in a..b, theta (c t) (deriv c t) : ℝ) : ℂ)) • sec (c b)

/-- The form of a frame, as a one-form on the parameters. -/
def Frame.oneForm (f : Frame D P n) :
    (v : EuclideanSpace ℝ (Fin n)) → TangentSpace (𝓡 n) v [⋀^Fin 1]→L[ℝ] ℝ := fun v =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin n)) ℝ (0 : Fin 1) (f.theta v)

theorem Frame.oneForm_apply (f : Frame D P n) (v : EuclideanSpace ℝ (Fin n))
    (x : TangentSpace (𝓡 n) v) :
    f.oneForm v ![x] = f.theta v (@id (EuclideanSpace ℝ (Fin n)) x) :=
  rfl

theorem Frame.contDiff_oneForm (f : Frame D P n) : ContDiff ℝ ∞
    (show EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ from f.oneForm) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (0 : Fin 1)).contDiff.comp f.contDiff_theta

/-- The connection form of a frame on the classes. -/
def Frame.form (f : Frame D P n) :
    (x : StarModuli D P) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 n) (𝓡 n) f.param.coord f.oneForm

theorem Frame.form_apply (f : Frame D P n) (x : StarModuli D P) (v : TangentSpace (𝓡 n) x) :
    f.form x ![v] = f.theta (f.param.coord x)
      (@id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f.param.coord x v)) := by
  refine (Manifold.pullback_apply (I := 𝓡 n) (I' := 𝓡 n) f.param.coord f.oneForm x ![v]).trans ?_
  refine Eq.trans (congrArg (f.oneForm (f.param.coord x)) ?_) (f.oneForm_apply _ _)
  funext i
  fin_cases i
  rfl

namespace LineData

variable (hL : LineData D P L)

include hL

/-- The value of a frame at a class. -/
def frameValue (f : Frame D P n) (x : StarModuli D P) : ℂ :=
  hL.coeff (f.param.family (f.param.coord x)) (f.sec (f.param.coord x))

theorem norm_frameValue (f : Frame D P n) (x : StarModuli D P) : ‖hL.frameValue f x‖ = 1 := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ :=
    exists_classifying_cycle D (P.field (f.param.family (f.param.coord x)).1)
  exact (hL.norm_coeff _ _ F y).trans (f.isUnit _ F y)

/-- The transition function of two frames. -/
def transition (f f' : Frame D P n) (x : StarModuli D P) : ℂ :=
  conj (hL.frameValue f x) * hL.frameValue f' x

/-- A transition function, through the transport of the second frame along a curve. -/
theorem transition_eq (f f' : Frame D P n) {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ ∞ c) {t₀ t : ℝ}
    {T : D.line (P.field (f'.param.family (c t₀)).1).surface.orientation (P.field (f'.param.family
        (c t₀)).1).connection →ₗ[ℂ]
      D.line (P.field (f'.param.family (c t)).1).surface.orientation (P.field (f'.param.family (c
          t)).1).connection}
    (hT : IsTransport D P (fun t => (f'.param.family (c t)).1) t₀ t T) :
    hL.transition f f' (f'.param.point (c t)) =
      conj (hL.coeff (f.param.family (f.param.coord (f'.param.point (c t))))
        (f.sec (f.param.coord (f'.param.point (c t))))) *
        hL.coeff (f'.param.family (c t)) (T (f'.sec (c t₀))) *
          Complex.exp (Complex.I *
            ((∫ u in t₀..t, f'.theta (c u) (deriv c u) : ℝ) : ℂ)) := by
  rw [f'.law c hc t₀ t T hT, map_smul, smul_eq_mul]
  have he : hL.frameValue f' (f'.param.point (c t)) =
      hL.coeff (f'.param.family (c t)) (f'.sec (c t)) := by
    rw [frameValue, show f'.param.coord (f'.param.point (c t)) = c t from f'.param.coord_mk _]
  rw [transition, he, frameValue]
  generalize (∫ u in t₀..t, f'.theta (c u) (deriv c u) : ℝ) = J
  generalize conj (hL.coeff (f.param.family (f.param.coord (f'.param.point (c t))))
    (f.sec (f.param.coord (f'.param.point (c t))))) = z
  generalize hL.coeff (f'.param.family (c t)) (f'.sec (c t)) = z'
  have h1 : Complex.exp (-Complex.I * (J : ℂ)) * Complex.exp (Complex.I * (J : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  linear_combination -(z * z') * h1

/-- The derivative of a transition function along a curve of parameters of the second frame. -/
theorem hasDerivAt_transition
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    (f f' : Frame D P n) {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc : ContDiff ℝ ∞ c) {t₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : HasDerivAt c u t₀)
    (ht₀ : f'.param.point (c t₀) ∈ f.param.domain) :
    HasDerivAt (fun t => hL.transition f f' (f'.param.point (c t)))
      (Complex.I * ((f'.theta (c t₀) u -
        f.theta (f.param.coord (f'.param.point (c t₀))) (@id (EuclideanSpace ℝ (Fin n))
          (mfderiv (𝓡 n) (𝓡 n) f.param.coord (f'.param.point (c t₀))
            (mfderiv (𝓡 n) (𝓡 n) f'.param.point (c t₀) u))) : ℝ) : ℂ) *
        hL.transition f f' (f'.param.point (c t₀))) t₀ := by
  obtain rfl : deriv c t₀ = u := hu.deriv
  have hγ : P.IsSmoothFamily fun t => (f'.param.family (c t)).1 := f'.param.isSmooth.comp hc
  choose T hT _ using hL.exists_transport _ hγ t₀
  have hK := hL.hasDerivAt_coeff_transport f.param hmk f.isUnit f.contDiff_theta.continuous f.law
    (γ := fun t => f'.param.family (c t)) hγ t₀ (f'.sec (c t₀)) T hT (t₀ := t₀) ht₀
  let J : ℝ → ℝ := fun t => ∫ u in t₀..t, f'.theta (c u) (deriv c u)
  have hval : ∀ t, hL.transition f f' (f'.param.point (c t)) =
      conj (hL.coeff (f.param.family (f.param.coord (f'.param.point (c t))))
        (f.sec (f.param.coord (f'.param.point (c t))))) *
        hL.coeff (f'.param.family (c t)) (T t (f'.sec (c t₀))) *
          Complex.exp (Complex.I * (J t : ℂ)) := fun t => hL.transition_eq f f' hc (hT t)
  have hint : Continuous fun u => f'.theta (c u) (deriv c u) :=
    (f'.contDiff_theta.continuous.comp hc.continuous).clm_apply (hc.continuous_deriv (by simp))
  have hJ : HasDerivAt (fun t => (J t : ℂ)) ((f'.theta (c t₀) (deriv c t₀) : ℝ) : ℂ) t₀ :=
    (hint.integral_hasStrictDerivAt t₀ t₀).hasDerivAt.ofReal_comp
  have hd := (hK.fun_mul (hJ.const_mul Complex.I).cexp).congr_of_eventuallyEq
    (Eventually.of_forall hval)
  have hJ0 : J t₀ = 0 := by simp [J]
  have hexp : Complex.exp (Complex.I * (J t₀ : ℂ)) = 1 := by
    rw [hJ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hv0 := hval t₀
  have hchain : @id (EuclideanSpace ℝ (Fin n))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (f'.param.family (c t))) t₀ (1 : ℝ)) =
      @id (EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) f'.param.point (c t₀) (deriv c t₀)) := by
    have h := mfderiv_comp_apply t₀
      (f'.param.contMDiff_mk.contMDiffAt.mdifferentiableAt (by simp))
      (hc.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (1 : ℝ)
    refine h.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) f'.param.point (c t₀)) ?_)
    exact (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans fderiv_apply_one_eq_deriv
  refine hd.congr_deriv ?_
  have key : ∀ (a a' b : ℝ) (z z' e : ℂ), a = a' → e = 1 → z' = z * e →
      -Complex.I * (a : ℂ) * z * e + z * (e * (Complex.I * (b : ℂ))) =
        Complex.I * ((b - a' : ℝ) : ℂ) * z' := by
    rintro a _ b z _ _ rfl rfl rfl
    rw [Complex.ofReal_sub]
    ring
  exact key _ _ _ _ _ _ (congrArg (fun X : EuclideanSpace ℝ (Fin n) =>
    f.theta (f.param.coord (f'.param.point (c t₀))) (@id (EuclideanSpace ℝ (Fin n))
      (mfderiv (𝓡 n) (𝓡 n) f.param.coord (f'.param.point (c t₀)) X))) hchain) hexp hv0

/-- Transition functions are smooth, with the derivative given by the forms. -/
theorem contMDiffOn_transition
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    (f f' : Frame D P n) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (hL.transition f f') (f.param.domain ∩ f'.param.domain) := by
  intro x hx
  obtain ⟨v₀, rfl⟩ := hx.2
  have hO : f'.param.point ⁻¹' f.param.domain ∈ 𝓝 v₀ :=
    f'.param.contMDiff_mk.continuous.continuousAt.preimage_mem_nhds (f.param.mem_nhds hx.1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
  let U := OpenPartialHomeomorph.univBall v₀ r
  have hU : ContDiff ℝ ∞ U := OpenPartialHomeomorph.contDiff_univBall
  have hUm : ∀ z, f'.param.point (U z) ∈ f.param.domain := fun z => hball (by
    have := U.map_source (show z ∈ U.source by simp [U])
    simpa [U, OpenPartialHomeomorph.univBall_target _ hr] using this)
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    f.param.coord (f'.param.point (U z))
  have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1
    (f.param.contMDiffOn_coord.comp_contMDiff (f'.param.contMDiff_mk.comp hU.contMDiff) hUm)
  let δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun z =>
    (f'.theta (U z)).comp (fderiv ℝ U z) - (f.theta (φ z)).comp (fderiv ℝ φ z)
  have hδ : ContDiff ℝ ∞ δ :=
    ((f'.contDiff_theta.comp hU).clm_comp (hU.fderiv_right (by simp))).sub
      ((f.contDiff_theta.comp hφ).clm_comp (hφ.fderiv_right (by simp)))
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun z => hL.transition f f' (f'.param.point (U z))
  have hline : ∀ z t, HasDerivAt (fun t : ℝ => g (t • z))
      (Complex.I * ((δ (t • z) z : ℝ) : ℂ) * g (t • z)) t := fun z t => by
    have hcs : ContDiff ℝ ∞ fun t : ℝ => U (t • z) :=
      hU.comp (contDiff_id.smul contDiff_const)
    have hd : HasDerivAt (fun t : ℝ => U (t • z)) (fderiv ℝ U (t • z) z) t := by
      have := ((hasDerivAt_id t).smul_const z)
      rw [one_smul] at this
      exact ((hU.differentiable (by simp)) (t • z)).hasFDerivAt.comp_hasDerivAt t this
    refine (hL.hasDerivAt_transition hmk f f' hcs hd (hUm _)).congr_deriv ?_
    have h2 : fderiv ℝ φ (t • z) z = @id (EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) f.param.coord (f'.param.point (U (t • z)))
          (mfderiv (𝓡 n) (𝓡 n) f'.param.point (U (t • z)) (fderiv ℝ U (t • z) z))) := by
      rw [← mfderiv_eq_fderiv, ← mfderiv_eq_fderiv (f := U)]
      refine (mfderiv_comp_apply (t • z) ((f.param.contMDiffOn_coord.contMDiffAt
        (f.param.mem_nhds (hUm _))).mdifferentiableAt (by simp))
        ((f'.param.contMDiff_mk.comp hU.contMDiff).contMDiffAt.mdifferentiableAt (by simp)) z
        ).trans ?_
      exact congrArg _ (mfderiv_comp_apply (t • z)
        (f'.param.contMDiff_mk.contMDiffAt.mdifferentiableAt (by simp))
        (hU.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) z)
    simp only [δ, φ, g, sub_apply, ContinuousLinearMap.comp_apply, h2]
  have hform : ∀ z, g z = g 0 * Complex.exp (Complex.I *
      ((∫ t in (0 : ℝ)..1, δ (t • z) z : ℝ) : ℂ)) := fun z => by
    let J : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, δ (u • z) z
    have hc : Continuous fun u : ℝ => δ (u • z) z :=
      (hδ.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
    have hh : ∀ t, HasDerivAt (fun t : ℝ => g (t • z) * Complex.exp (-Complex.I * (J t : ℂ))) 0 t :=
      fun t => by
        refine ((hline z t).fun_mul
          (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.ofReal_comp).const_mul
            (-Complex.I)).cexp).congr_deriv ?_
        ring
    have h := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt) (fun t => (hh t).deriv)
      1 0
    simp only [one_smul, zero_smul, J, intervalIntegral.integral_same, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one] at h
    rw [← h, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hint : ContDiff ℝ ∞ fun z => ∫ t in (0 : ℝ)..1, δ (t • z) z :=
    contDiff_intervalIntegral_of_contDiff
      ((hδ.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst)
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = _ from funext hform]
    exact contDiff_const.mul
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hint)).cexp
  have hcoord : f'.param.coord (f'.param.point v₀) = v₀ := f'.param.coord_mk v₀
  have hsymm : ContDiffAt ℝ ∞ U.symm (f'.param.coord (f'.param.point v₀)) := by
    rw [hcoord]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.ball_mem_nhds v₀ hr)
  have hnear : hL.transition f f' =ᶠ[𝓝 (f'.param.point v₀)]
      fun y => g (U.symm (f'.param.coord y)) := by
    have hc : ContinuousAt f'.param.coord (f'.param.point v₀) :=
      (f'.param.contMDiffOn_coord.contMDiffAt (f'.param.mem_nhds hx.2)).continuousAt
    filter_upwards [f'.param.mem_nhds hx.2,
      hc.preimage_mem_nhds (by rw [hcoord]; exact Metric.ball_mem_nhds v₀ hr)] with y hy hyb
    show _ = hL.transition f f' (f'.param.point (U (U.symm (f'.param.coord y))))
    rw [U.right_inv (by simpa [U, OpenPartialHomeomorph.univBall_target _ hr] using hyb),
      f'.param.point_coord hy]
  exact ((((hg.contDiffAt.comp _ hsymm).contMDiffAt).comp _
    (f'.param.contMDiffOn_coord.contMDiffAt (f'.param.mem_nhds hx.2))).congr_of_eventuallyEq
      hnear).contMDiffWithinAt

/-- The derivative of a transition function. -/
theorem mfderiv_transition
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    (f f' : Frame D P n) {x : StarModuli D P} (hx : x ∈ f.param.domain ∩ f'.param.domain)
    (v : TangentSpace (𝓡 n) x) :
    (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (hL.transition f f') x v : ℂ) =
      Complex.I * ((f'.form x ![v] - f.form x ![v] : ℝ) : ℂ) * hL.transition f f' x := by
  obtain ⟨v₀, rfl⟩ := hx.2
  let u : EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) f'.param.coord (f'.param.point v₀) v
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t => v₀ + t • u
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc0 : c 0 = v₀ := by simp [c]
  have hcd : HasDerivAt c u 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
  have hd := hL.hasDerivAt_transition hmk f f' hc hcd (by rw [hc0]; exact hx.1)
  rw [hc0] at hd
  have hmd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (hL.transition f f') (f'.param.point v₀) :=
    ((hL.contMDiffOn_transition hmk f f').contMDiffAt
      ((f.param.isOpen_range.inter f'.param.isOpen_range).mem_nhds hx)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 n) (𝓡 n) f'.param.point v₀ :=
    f'.param.contMDiff_mk.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : HasDerivAt (fun t => hL.transition f f' (f'.param.point (c t)))
      (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (hL.transition f f') (f'.param.point v₀)
        (mfderiv (𝓡 n) (𝓡 n) f'.param.point v₀ u) : ℂ) 0 := by
    have hm : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ)
        (fun w => hL.transition f f' (f'.param.point w)) v₀ := hmd.comp v₀ hp
    have h1 : DifferentiableAt ℝ (fun w => hL.transition f f' (f'.param.point w)) v₀ :=
      mdifferentiableAt_iff_differentiableAt.1 hm
    have h2 := h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcd hc0.symm
    refine h2.congr_deriv ?_
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply v₀ hmd hp u
  have key := hcomp.unique hd
  have hu : @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f'.param.point v₀ u) =
      @id (EuclideanSpace ℝ (Fin n)) v := f'.param.mfderiv_point_coord v₀ v
  rw [Frame.form_apply, Frame.form_apply,
    show f'.param.coord (f'.param.point v₀) = v₀ from f'.param.coord_mk v₀]
  have e1 : mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (hL.transition f f') (f'.param.point v₀)
      (mfderiv (𝓡 n) (𝓡 n) f'.param.point v₀ u) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (hL.transition f f') (f'.param.point v₀) v := congrArg _ hu
  have e2 : mfderiv (𝓡 n) (𝓡 n) f.param.coord (f'.param.point v₀)
      (mfderiv (𝓡 n) (𝓡 n) f'.param.point v₀ u) =
      mfderiv (𝓡 n) (𝓡 n) f.param.coord (f'.param.point v₀) v := congrArg _ hu
  rw [e1] at key
  rw [key, e2]
  rfl

omit [TopologicalSpace (StarModuli D P)] in
/-- A transport from a time to itself is the identity. -/
theorem transport_self {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {a : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
        (γ a)).surface.orientation (P.field (γ a)).connection}
    (hT : IsTransport D P γ a a T) : T = LinearMap.id := by
  obtain ⟨T₀, hT₀, hiso⟩ := hL.exists_transport _ hγ a a
  have h : T₀ = T₀.comp T := hL.transport_comp γ hγ a a a T T₀ T₀ hT hT₀ hT₀
  exact LinearMap.ext fun s => hiso.bijective.1 (LinearMap.congr_fun h s).symm

omit [TopologicalSpace (StarModuli D P)] in
/-- Transports between given times agree. -/
theorem transport_unique {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {a b : ℝ}
    {T T' : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (hT : IsTransport D P γ a b T) (hT' : IsTransport D P γ a b T') : T' = T := by
  obtain ⟨T₀, hT₀, -⟩ := hL.exists_transport _ hγ a a
  have h := hL.transport_comp γ hγ a a b T₀ T T' hT₀ hT hT'
  rwa [hL.transport_self hγ hT₀, LinearMap.comp_id] at h

end LineData

/-- The line bundle with unitary connection on the classes: the coefficients are norm preserving
and invariant under the lifts, transports are parallel, and the curvature is `2πi` times the
descended form. -/
theorem exists_lineBundle (hL : LineData D P L)
    (hsec : ∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
      m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ))
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    (hlift : ∀ (A' A : flatStar D P) (φ : P.Gauge)
      (Ψ : D.line (P.field A'.1).surface.orientation (P.field A'.1).connection →ₗ[ℂ] D.line (P.field
          A.1).surface.orientation (P.field A.1).connection),
        P.IsPullback φ A.1 A'.1 → IsGaugeLift D P φ Ψ → L A' A = Ψ)
    {wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (hframe : ∀ p : Parametrisation D P n, ∃ (σ : ∀ v, D.line (P.field (p.family
        v).1).surface.orientation (P.field (p.family v).1).connection)
      (θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      (∀ v, IsUnitVector D (σ v)) ∧ ContDiff ℝ ∞ θ ∧
      (∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c → ∀ a b T,
        IsTransport D P (fun t => (p.family (c t)).1) a b T →
          T (σ (c a)) = Complex.exp (-Complex.I *
            ((∫ t in a..b, θ (c t) (deriv c t) : ℝ) : ℂ)) • σ (c b)) ∧
      ∀ v x y, fderiv ℝ θ v x y - fderiv ℝ θ v y x = 2 * Real.pi * wbar (p.point v)
        ![mfderiv (𝓡 n) (𝓡 n) p.point v x, mfderiv (𝓡 n) (𝓡 n) p.point v y]) :
    ∃ (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
      (Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
          ≃ₗ[ℂ] B.Line (StarModuli.mk D P A)),
      (∀ (A : flatStar D P) σ F y, ‖Φ A σ‖ = ‖σ.1 F y‖) ∧
      (∀ (A' A : flatStar D P) (φ : P.Gauge)
        (Ψ : D.line (P.field A'.1).surface.orientation (P.field A'.1).connection →ₗ[ℂ] D.line
            (P.field A.1).surface.orientation (P.field A.1).connection),
        P.IsPullback φ A.1 A'.1 → IsGaugeLift D P φ Ψ → ∀ σ,
          (⟨StarModuli.mk D P A, Φ A (Ψ σ)⟩ : Σ m, B.Line m) =
            ⟨StarModuli.mk D P A', Φ A' σ⟩) ∧
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a b T,
        IsTransport D P (fun t => (γ t).1) a b T → ∀ σ,
          ∃ u, B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
            u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ)) ∧
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ i a s
        (U : ∀ t, D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ]
            D.line (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection),
        (∀ t, IsTransport D P (fun t => (γ t).1) a t (U t)) → ContDiffOn ℝ ∞
          (fun t => inner ℂ (B.frame i (StarModuli.mk D P (γ t))) (Φ (γ t) (U t s)))
          {t | StarModuli.mk D P (γ t) ∈ B.domain i}) ∧
      B.HasCurvature (-wbar) := by
  choose σ θ hσ hθ hlaw hdθ using hframe
  let fr : Parametrisation D P n → Frame D P n := fun p =>
    ⟨p, σ p, θ p, hσ p, hθ p, hlaw p⟩
  have hat : ∀ (p : Parametrisation D P n), ∀ x ∈ p.domain,
      ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) (𝓡 n) ∞ p.coord y := fun p x hx =>
    (p.isOpen_range.eventually_mem hx).mono fun y hy =>
      p.contMDiffOn_coord.contMDiffAt (p.mem_nhds hy)
  have hinner : ∀ a b : ℂ, inner ℂ a b = conj a * b := fun a b => RCLike.inner_apply' a b
  let B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P) :=
    { Line := fun _ => ℂ
      finrank_line := fun _ => Module.finrank_self ℂ
      Index := Parametrisation D P n
      domain := fun p => p.domain
      isOpen_domain := fun p => p.isOpen_range
      exists_mem_domain := fun x => exists_parametrisation hsec x
      frame := fun p x => hL.frameValue (fr p) x
      norm_frame := fun p x _ => hL.norm_frameValue (fr p) x
      contMDiffOn_transition := fun p q => by
        simp only [hinner]
        exact hL.contMDiffOn_transition hmk (fr p) (fr q)
      form := fun p => (fr p).form
      contDiffOn_form := fun p x₀ z hz => by
        refine (Manifold.contDiffWithinAt_formInChart (I := 𝓡 n) x₀ hz.1 ?_).mono fun y hy =>
          extChartAt_target_subset_range x₀ hy.1
        refine Manifold.contDiffWithinAt_formInChart_pullback (hat p _ hz.2) ?_
        rw [Manifold.formInChart_modelSpace]
        exact (fr p).contDiff_oneForm.contDiffAt.contDiffWithinAt
      mfderiv_transition := fun p q x hx v => by
        have he : (fun y => inner ℂ (hL.frameValue (fr p) y) (hL.frameValue (fr q) y)) =
            hL.transition (fr p) (fr q) := funext fun y => hinner _ _
        rw [he, congrFun he x]
        exact hL.mfderiv_transition hmk (fr p) (fr q) hx v }
  refine ⟨B, fun A => hL.coeff A, fun A s F y => hL.norm_coeff A s F y, ?_, ?_, ?_, ?_⟩
  · intro A' A φ Ψ hφ hΨ s
    rw [← hlift A' A φ Ψ hφ hΨ]
    exact Sigma.ext (mk_eq_of_isPullback hφ)
      (heq_of_eq (hL.coeff_lift (mk_eq_of_isPullback hφ).symm s))
  · intro γ hγ a b T hT s
    choose U hU _ using hL.exists_transport _ hγ a
    refine ⟨fun t => hL.coeff (γ t) (U t s), fun t i hi => ?_, ?_, ?_⟩
    · show HasDerivAt (fun r => inner ℂ (hL.frameValue (fr i) (StarModuli.mk D P (γ r)))
        (hL.coeff (γ r) (U r s))) (-Complex.I * ((fr i).form (StarModuli.mk D P (γ t))
          ![mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) t (1 : ℝ)] : ℂ) *
        inner ℂ (hL.frameValue (fr i) (StarModuli.mk D P (γ t))) (hL.coeff (γ t) (U t s))) t
      simp only [hinner, Frame.form_apply]
      exact hL.hasDerivAt_coeff_transport i hmk (hσ i) (hθ i).continuous (hlaw i) hγ a s U hU hi
    · show hL.coeff (γ a) (U a s) = hL.coeff (γ a) s
      rw [hL.transport_self hγ (hU a), LinearMap.id_apply]
    · show hL.coeff (γ b) (U b s) = hL.coeff (γ b) (T s)
      rw [hL.transport_unique hγ hT (hU b)]
  · intro γ hγ i a s U hU t ht
    show ContDiffWithinAt ℝ ∞ (fun r => inner ℂ (hL.frameValue (fr i) (StarModuli.mk D P (γ r)))
      (hL.coeff (γ r) (U r s))) _ t
    simp only [hinner]
    exact (hL.contDiffAt_coeff_transport i hmk (hσ i) (hθ i) (hlaw i) hγ a s U hU
      ht).contDiffWithinAt
  · intro p x hx
    obtain ⟨v, rfl⟩ := hx
    refine (show _ = (2 * Real.pi) • wbar (p.point v) from ?_).trans (by
      rw [Pi.neg_apply, smul_neg, neg_neg])
    show Manifold.extDeriv (𝓡 n) (Manifold.pullback (𝓡 n) (𝓡 n) p.coord (fr p).oneForm)
      (p.point v) = _
    rw [Manifold.extDeriv_pullback_apply (hat p _ ⟨v, rfl⟩) (by
      rw [Manifold.formInChart_modelSpace]
      exact ((fr p).contDiff_oneForm.differentiable (by simp) _).differentiableWithinAt)]
    refine ContinuousAlternatingMap.ext_fin_two fun X Y => ?_
    rw [Manifold.pullback_apply]
    refine Eq.trans (congrArg (Manifold.extDeriv (𝓡 n) (fr p).oneForm (p.coord (p.point v)))
      (funext fun i => by fin_cases i <;> rfl : (fun i => mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v)
        (![X, Y] i)) = ![mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v) X,
          mfderiv (𝓡 n) (𝓡 n) p.coord (p.point v) Y])) ?_
    refine (Manifold.extDeriv_oneForm_apply
      ((fr p).contDiff_oneForm.differentiable (by simp) _) _ _).trans ?_
    have hd : ∀ (w a b : EuclideanSpace ℝ (Fin n)),
        fderiv ℝ (fun y => (fr p).oneForm y ![b]) w a = fderiv ℝ (θ p) w a b := fun w a b => by
      show fderiv ℝ (fun y => θ p y b) w a = _
      rw [fderiv_clm_apply ((hθ p).differentiable (by simp) w) (differentiableAt_const b)]
      simp
    refine (congrArg₂ (fun a b : ℝ => a - b) (hd _ _ _) (hd _ _ _)).trans ?_
    rw [show p.coord (p.point v) = v from p.coord_mk v]
    refine (hdθ p v _ _).trans ?_
    have hX := p.mfderiv_point_coord v X
    have hY := p.mfderiv_point_coord v Y
    show 2 * Real.pi * _ = 2 * Real.pi * _
    exact congrArg (fun u => 2 * Real.pi * wbar (p.point v) u) (congrArg₂
      (fun a b : EuclideanSpace ℝ (Fin n) => (![a, b] : Fin 2 → EuclideanSpace ℝ (Fin n))) hX hY)

end ChernSimons.StarModuli
