/-
Maps into the torus of two angles given by their two coordinates in the complex numbers.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Canon.Lemmas.HeegaardFloer.TorusModel

/-!
# Coordinates of the torus of two angles

A map into the torus of two angles is smooth when its two coordinates, as complex numbers, are.
The tangent spaces of the torus are read by translations, so that the fibre coordinate of its
tangent bundle is continuous.

## Main results

* `FloerTheory.TorusTwist.contMDiff_of_coord`: smoothness from the coordinates.
* `FloerTheory.TorusTwist.continuous_vector`: the fibre coordinate is continuous.
* `FloerTheory.TorusTwist.im_conj_mul_map`: a real linear map scales the area of a frame.
* `FloerTheory.TorusTwist.velocity_comp`: velocities under a smooth map of the torus.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

namespace FloerTheory.TorusTwist

/-- The first coordinate of the torus, as a complex number, is smooth. -/
theorem contMDiff_coord_fst :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun p : AngleTorus => (p.1 : ℂ) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_subtype_val.comp AngleTorus.continuous_fst).continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ fun w : ℂ => (p.1 : ℂ) * Complex.exp ((w.re : ℂ) * Complex.I) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul
      contDiff_const).cexp
  exact h.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem
    (Eventually.of_forall fun w => rfl) (by simp)

/-- The second coordinate of the torus, as a complex number, is smooth. -/
theorem contMDiff_coord_snd :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun p : AngleTorus => (p.2 : ℂ) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_subtype_val.comp AngleTorus.continuous_snd).continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ fun w : ℂ => (p.2 : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
      contDiff_const).cexp
  exact h.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem
    (Eventually.of_forall fun w => rfl) (by simp)

/-- A point of the circle is the exponential of an angle read near another point. -/
theorem exp_im_log_div (u u₀ : Circle) :
    Circle.exp ((Complex.log ((u : ℂ) / (u₀ : ℂ))).im + (u₀ : ℂ).arg) = u := by
  rw [Complex.log_im, Circle.exp_add, Circle.exp_arg, ← Circle.coe_div, Circle.exp_arg,
    div_mul_cancel]

/-- The angle read near a point depends smoothly on a smooth point of the circle. -/
theorem contDiffAt_im_log_div (u₀ : Circle) :
    ContDiffAt ℝ ∞ (fun q : ℂ => (Complex.log (q / (u₀ : ℂ))).im + (u₀ : ℂ).arg) (u₀ : ℂ) := by
  refine (Complex.imCLM.contDiff.contDiffAt.comp (f := fun q : ℂ => Complex.log (q / (u₀ : ℂ)))
    _ ?_).add contDiffAt_const
  refine ((Complex.contDiffAt_log ?_).restrict_scalars ℝ).comp _
    (contDiffAt_id.div_const (u₀ : ℂ))
  simp only [div_self (Circle.coe_ne_zero u₀)]
  exact Complex.one_mem_slitPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into the torus with smooth complex coordinates is smooth. -/
theorem contMDiff_of_coord {F : M → AngleTorus}
    (h₁ : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ((F x).1 : ℂ))
    (h₂ : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ((F x).2 : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ F := by
  intro x₀
  set φ : Circle → ℂ → ℝ := fun u₀ q => (Complex.log (q / (u₀ : ℂ))).im + (u₀ : ℂ).arg
  have he : F = fun x => AngleTorus.proj ((φ (F x₀).1 ((F x).1 : ℂ) : ℂ) +
      (φ (F x₀).2 ((F x).2 : ℂ) : ℂ) * Complex.I) := funext fun x => by
    rw [AngleTorus.proj_ofReal_add, exp_im_log_div, exp_im_log_div]
    rfl
  rw [he]
  refine (FloerAnalysis.TorusCross.contMDiff_proj _).comp x₀ ?_
  have hr : ∀ (u₀ : Circle) (c : ℂ), ContDiffAt ℝ ∞ (fun q => (φ u₀ q : ℂ) * c) (u₀ : ℂ) :=
    fun u₀ c =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_im_log_div u₀)).mul contDiffAt_const
  have a₁ := (hr (F x₀).1 1).contMDiffAt.comp x₀ (h₁ x₀)
  have a₂ := (hr (F x₀).2 Complex.I).contMDiffAt.comp x₀ (h₂ x₀)
  refine (a₁.add a₂).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [φ]

/-- The change of coordinates of the tangent bundle between two preferred charts of the torus is
the identity. -/
theorem trivializationAt_apply {p₀ p : AngleTorus} (hp : p ∈ (chartAt ℂ p₀).source) (w : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) p₀
      (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus)).2 = w := by
  obtain ⟨c, hc⟩ :=
    TorusModel.eventually_chartAt_chartAt_symm p p₀ p (mem_chart_source _ _) hp
  rw [TangentBundle.trivializationAt_apply]
  simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ]
  have h : HasFDerivAt (chartAt ℂ p₀ ∘ (chartAt ℂ p).symm) (ContinuousLinearMap.id ℝ ℂ)
      (chartAt ℂ p p) :=
    ((hasFDerivAt_id _).add_const c).congr_of_eventuallyEq hc
  change fderiv ℝ (chartAt ℂ p₀ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) w = w
  rw [h.fderiv]
  rfl

/-- The fibre coordinate of the tangent bundle of the torus is continuous. -/
theorem continuous_vector :
    Continuous fun z : TangentBundle 𝓘(ℝ, ℂ) AngleTorus => (show ℂ from z.2) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have h := ((Bundle.contMDiffAt_totalSpace
    (IB := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω))).1
      (contMDiffAt_id : ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent ∞ id z₀)).2.continuousAt
  refine h.congr ?_
  filter_upwards [((chartAt ℂ z₀.proj).open_source.preimage
    (FiberBundle.continuous_proj ℂ _)).mem_nhds (mem_chart_source ℂ z₀.proj)] with z hz
  exact trivializationAt_apply hz z.2

/-- A real linear map of the plane scales the area of a frame by that of the standard frame. -/
theorem im_conj_mul_map (L : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    (starRingEnd ℂ (L v) * L w).im =
      (starRingEnd ℂ (L 1) * L Complex.I).im * (starRingEnd ℂ v * w).im := by
  have h : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  rw [h v, h w]
  simp [Complex.real_smul]
  ring

/-- The velocity of the image of a closed curve under a smooth map of the torus, at a parameter
where the curve has a velocity. -/
theorem velocity_comp {F : AngleTorus → AngleTorus} (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (c : Circle → AngleTorus) (s : Circle) (hs : velocity c s ≠ 0) :
    velocity (F ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (c s) (velocity c s) := by
  set φ : ℝ → ℂ := fun θ => chartAt ℂ (c s) (c (s * Circle.exp θ)) with hφ
  have hd : HasDerivAt φ (velocity c s) 0 :=
    (differentiableAt_of_deriv_ne_zero hs).hasDerivAt
  have hsymm : ∀ q : AngleTorus,
      (chartAt ℂ (c s)).symm (chartAt ℂ (c s) q) = q := fun q => by
    show (AngleTorus.chart (c s)).symm (AngleTorus.chart (c s) q) = q
    rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
    simp [AngleTorus.angleChart_apply, AngleTorus.mk, -Circle.coe_div, Circle.exp_arg]
    rfl
  have h0 : φ 0 = extChartAt 𝓘(ℝ, ℂ) (c s) (c s) := by simp [hφ]
  have hm := (hF.mdifferentiable (by simp) (c s)).hasMFDerivAt.2
  have hm' : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c s) F)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (c s) : ℂ →L[ℝ] ℂ) (φ 0) := by
    refine hasFDerivWithinAt_univ.1 ?_
    rw [h0]
    simpa only [modelWithCornersSelf_coe, Set.range_id] using hm
  have hc := hm'.comp_hasDerivAt (0 : ℝ) hd
  have he : (fun θ : ℝ => chartAt ℂ ((F ∘ c) s) ((F ∘ c) (s * Circle.exp θ))) =
      writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c s) F ∘ φ := funext fun θ => by
    simp [writtenInExtChartAt, hφ, hsymm]
  rw [velocity, he]
  exact hc.deriv

end FloerTheory.TorusTwist
