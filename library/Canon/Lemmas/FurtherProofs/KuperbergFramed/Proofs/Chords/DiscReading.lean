/-
Tangent vectors read in the chart of a meridian disc.
-/
import Canon.Bridge.Proofs.Kuperberg.NeatMeridian
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PushOffTurn

/-!
# Tangent vectors in the chart of a meridian disc

The chart around a meridian disc gives coordinates of the tangent vectors, and so of the vectors of
a framing. The last coordinate is the derivative of the equation of the disc, and the turn about the
axis of the chart is tangent to the surface.

## Main results

* `FurtherProofs.KuperbergFramed.exists_chartReading`: the coordinates.
* `FurtherProofs.KuperbergFramed.exists_discReading`: the same, with the turn about the axis.
-/

open Manifold Canon.Chartwise
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {k : M → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M}
  {E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The coordinates of a meridian chart** give those of the tangent vectors. -/
theorem exists_chartReading (he : IsMeridianChart k e) (hE : IsFraming o E) :
    ∃ R : M → EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ,
      ContinuousOn (fun q => (R q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)) e.target ∧
      (∀ q ∈ e.target, ∀ v, (R q v).2 = inner ℝ (gradVec E (fun q => (e.symm q).2) q) v) ∧
      ∀ x ∈ e.source, ∀ u, E (e x) ((R (e x)).symm u) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e x u := by
  have hed : e.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h1 (q : M) : ∃ R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ, q ∈ e.target →
      ∀ v, R v = mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm q (E q v) := by
    by_cases hq : q ∈ e.target
    · exact ⟨LinearEquiv.toContinuousLinearEquiv (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ)
        ((E q).trans (hed.symm.mfderiv hq).toLinearEquiv), fun _ v => rfl⟩
    · exact ⟨ContinuousLinearEquiv.ofFinrankEq (by simp), fun h => absurd h hq⟩
  choose R hR using h1
  refine ⟨R, continuousOn_clm_apply.2 fun v q hq => ContinuousAt.continuousWithinAt ?_,
    fun q hq v => ?_, fun x hx u => ?_⟩
  · have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) 1 e.symm q :=
      (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hq)).of_le (by simp)
    have h3 : Continuous fun q : M => (⟨q, E q v⟩ : TangentBundle (𝓡 3) M) :=
      hE.1.comp (Continuous.prodMk_left v)
    have h4 : ContinuousAt (fun q => mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm q (E q v)) q :=
      (continuous_snd.comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).continuous).continuousAt.comp
        ((continuousAt_tangentMap (p := ⟨q, E q v⟩) h2).comp
          (f := fun q : M => (⟨q, E q v⟩ : TangentBundle (𝓡 3) M)) h3.continuousAt)
    exact h4.congr ((e.open_target.eventually_mem hq).mono fun q hq => (hR q hq v).symm)
  · have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℂ × ℝ → ℝ) (e.symm q) :=
      mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd
    have h3 := mfderiv_comp_apply q h2 (hed.symm.mdifferentiableAt hq) (E q v)
    rw [mfderiv_eq_fderiv, fderiv_snd] at h3
    have h4 := (mfderiv_eq_inner_gradVec E (fun q => (e.symm q).2) q (E q v)).symm.trans h3
    rw [LinearEquiv.symm_apply_apply, real_inner_comm] at h4
    rw [h4, hR q hq]
    rfl
  · have hq := e.map_source hx
    refine hed.symm.mfderiv_injective hq ?_
    refine ((hR _ hq _).symm.trans ((R (e x)).apply_symm_apply u)).trans ?_
    exact (DFunLike.congr_fun (hed.symm_comp_deriv hx) u).symm

/-- In these coordinates the turn about the axis of the chart is tangent to the surface. -/
theorem exists_discReading (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (he : IsMeridianChart k e)
    (hE : IsFraming o E) : ∃ R : M → EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ,
      ContinuousOn (fun q => (R q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)) e.target ∧
      (∀ q ∈ e.target, ∀ v, (R q v).2 = inner ℝ (gradVec E (fun q => (e.symm q).2) q) v) ∧
      ∀ q ∈ e.target, k q = 0 →
        inner ℝ (gradVec E k q) ((R q).symm (Complex.I * (e.symm q).1, 0)) = 0 := by
  have hed : e.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  obtain ⟨R, hR, hRs, hRe⟩ := exists_chartReading he hE
  refine ⟨R, hR, hRs, fun q hq hq0 => ?_⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = q := ⟨_, e.map_target hq, e.right_inv hq⟩
  have hx1 : ‖x.1‖ = 1 := (he.eq_zero_iff x hx).1 hq0
  rw [e.left_inv hx, real_inner_comm]
  have h2 := mfderiv_eq_inner_gradVec E k (e x) (E (e x) ((R (e x)).symm (Complex.I * x.1, 0)))
  rw [LinearEquiv.symm_apply_apply] at h2
  refine h2.symm.trans ?_
  rw [hRe x hx]
  have hk1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (e x) := hk.mdifferentiableAt (by simp)
  have hκ : DifferentiableAt ℝ (k ∘ e) x :=
    mdifferentiableAt_iff_differentiableAt.1 (hk1.comp x (hed.mdifferentiableAt hx))
  refine (mfderiv_comp_apply x hk1 (hed.mdifferentiableAt hx) _).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  -- the curve around the axis
  have hc : HasDerivAt (fun t : ℝ => (x.1 * Complex.exp (t * Complex.I), x.2))
      ((Complex.I * x.1, 0) : ℂ × ℝ) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) x.2)
    have h3 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
    simpa [mul_comm] using h3.const_mul x.1
  have hx0 : (x.1 * Complex.exp ((0 : ℝ) * Complex.I), x.2) = x := by simp
  have hκ' := hκ.hasFDerivAt
  rw [← hx0] at hκ'
  have h3 := hκ'.comp_hasDerivAt (0 : ℝ) hc
  rw [hx0] at h3
  refine h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuousAt.eventually (e.open_source.eventually_mem (by simpa using hx))]
    with t ht
  exact (he.eq_zero_iff _ ht).2 (by simp [hx1, Complex.norm_exp_ofReal_mul_I])

end FurtherProofs.KuperbergFramed
