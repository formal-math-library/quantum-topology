/-
Fans of a framing turned about its first vector.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FrameTwist

/-!
# Fans of a framing turned about its first vector

A fan of a handlebody for a framing is one for the framing turned about its first vector, by any
amount which is continuous on the handlebody up to full turns.

## Main results

* `isFan_twistFrame`: the fan of the turned framing.
-/

open Set Filter Kuperberg
open IsPresentedFraming (IsFan IsFanNear fanVelocity planeVelocity)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

/-- The turn of the last two coordinates keeps the length. -/
theorem norm_planeTurn_symm (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(planeTurn a).symm v‖ = ‖v‖ := by
  have h := inner_planeTurn_symm a v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The turn depends continuously on its angle, up to full turns. -/
theorem tendsto_planeTurn_symm {X : Type*} {l : Filter X} {a : X → ℝ} {a₀ : ℝ}
    {v : X → EuclideanSpace ℝ (Fin 3)} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (ha : Tendsto (fun x => Circle.exp (2 * π * a x)) l (𝓝 (Circle.exp (2 * π * a₀))))
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun x => (planeTurn (a x)).symm (v x)) l (𝓝 ((planeTurn a₀).symm v₀)) := by
  have hc : Continuous fun z : Circle × EuclideanSpace ℝ (Fin 3) =>
      !₂[z.2 0, (z.1 : ℂ).re * z.2 1 + (z.1 : ℂ).im * z.2 2,
        -((z.1 : ℂ).im * z.2 1) + (z.1 : ℂ).re * z.2 2] := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have h := (hc.tendsto (Circle.exp (2 * π * a₀), v₀)).comp (ha.prodMk_nhds hv)
  have e : ∀ (b : ℝ) (w : EuclideanSpace ℝ (Fin 3)), (planeTurn b).symm w =
      !₂[w 0, (Circle.exp (2 * π * b) : ℂ).re * w 1 + (Circle.exp (2 * π * b) : ℂ).im * w 2,
        -((Circle.exp (2 * π * b) : ℂ).im * w 1) + (Circle.exp (2 * π * b) : ℂ).re * w 2] :=
    fun b w => by
      rw [planeTurn_symm_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  simp only [e]
  exact h

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {r : M → ℝ} {H S : Set M}
  {g : ℕ} {γ : Fin g → Circle → M} {ε : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- The differential of a function in the turned frame. -/
theorem toLp_frameGradient_twistFrame
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (r h : M → ℝ) (p : M) :
    (WithLp.toLp 2 (frameGradient (twistFrame F r) h p) : EuclideanSpace ℝ (Fin 3)) =
      (planeTurn (r p)).symm (WithLp.toLp 2 (frameGradient F h p)) := by
  obtain ⟨h0, h1, h2⟩ := frameGradient_twistFrame F r h p
  rw [planeTurn_symm_apply]
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- **A fan is one for the framing turned about its first vector**, if the turn is continuous on the
handlebody. -/
theorem isFan_twistFrame (hF : IsFan F H S γ ε e Θ)
    (hr : ContinuousOn (fun p => Circle.exp (2 * π * r p)) H) :
    IsFan (twistFrame F r) H S γ ε e Θ := by
  obtain ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, hopp, harr, hnear⟩ := hF
  have hvel : ∀ v, fanVelocity (twistFrame F r) Θ v = (planeTurn (r (Θ v))).symm
      (fanVelocity F Θ v) := fun v => rfl
  have hzero : ∀ (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)), (planeTurn a).symm v 0 = v 0 :=
    fun a v => by
      rw [planeTurn_symm_apply]
      rfl
  have hone : ∀ a : ℝ, planeTurn a (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    fun a => by
      rw [planeTurn_apply]
      ext i
      fin_cases i <;> simp
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 = 0 → Θ x ∈ H := fun x hx => by
    rcases hpl (mem_image_of_mem Θ hx) with h1 | h1
    · exact h1.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      exact (hd j).2.1 hj
  refine ⟨hc, hsm, hinj, hbij, ⟨d, hd, hdd, hop, hpl⟩, hfar, fun v hv => ?_, fun x hx hxγ => ?_,
    fun j => ?_⟩
  · rw [hvel, norm_planeTurn_symm, hzero]
    exact hopp v hv
  · obtain ⟨ν, hν, hν1, hcurve, hplane⟩ := harr x hx hxγ
    refine ⟨(planeTurn (r (Θ x))).symm ν, ?_, by rwa [hzero], fun c hc' hcS hc0 => ?_, fun hxS =>
      ⟨(hplane hxS).1, fun w a hw => (hplane hxS).2 w a ?_⟩⟩
    · have h1 : Tendsto Θ (𝓝[{v | 0 < ε * v 2}] x) (𝓝[H] (Θ x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hc x (show 0 ≤ ε * x 2 by rw [hx, mul_zero])).mono_left
          (nhdsWithin_mono x fun v (hv : 0 < ε * v 2) => hv.le), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact (hop.subset (mem_image_of_mem Θ hv)).1.1
      refine (tendsto_planeTurn_symm ((hr _ (hmem x hx)).tendsto.comp h1) hν).congr fun v => ?_
      rw [hvel, norm_planeTurn_symm, map_smul]
    · exact (inner_planeTurn_symm _ _ _).trans (hcurve c hc' hcS hc0)
    · refine (planeTurn (r (Θ x))).symm.injective ?_
      rw [map_smul, ← hw]
      rfl
  · obtain ⟨f, hf, hf', hfd, hfan⟩ := hnear j
    refine ⟨f, hf, hf', hfd, fun x hx hxp => ?_⟩
    filter_upwards [hfan x hx hxp] with v hv
    rw [toLp_frameGradient_twistFrame, hvel, inner_planeTurn_symm]
    refine ⟨hv.1, fun a b ha hb h1 => hv.2 a b ha hb ?_⟩
    rw [← map_smul, ← map_smul, ← map_add] at h1
    rw [← hone (r (Θ v)), ← h1, LinearEquiv.apply_symm_apply]

end FurtherProofs.KuperbergFramed
