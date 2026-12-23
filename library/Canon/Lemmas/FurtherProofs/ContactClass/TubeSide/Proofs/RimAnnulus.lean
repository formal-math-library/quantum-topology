/-
Smooth circles on a Riemann surface in a three-manifold are two-sided.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.TwoSided

/-!
# Annuli about smooth circles

A smoothly embedded circle on a Riemann surface is the middle of a band.  If the surface is immersed
injectively in the zero surface of a function on a three-manifold, the circle is two-sided.

## Main results

* `FurtherProofs.ContactClass.isTwoSidedCircle_of_isSmoothEmbedding`: the statement.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A map of the plane to a three-manifold with injective differential at a point has a smooth left
inverse near this point. -/
theorem exists_leftInverse_of_injective_mfderiv {f : ℂ → M} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z) (hd : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) :
    ∃ P : M → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (f z) ∧ ∀ᶠ v in 𝓝 z, P (f v) = v := by
  set χ := extChartAt (𝓡 3) (f z)
  have hχ : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ χ (f z) := contMDiffAt_extChartAt
  have hg : ContDiffAt ℝ ∞ (χ ∘ f) z := (hχ.comp z hf).contDiffAt
  have hD : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z = fderiv ℝ (χ ∘ f) z := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, comp_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ, id]
    rfl
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ (χ ∘ f) z).toLinearMap
    (LinearMap.ker_eq_bot.2 (hD ▸ hd))
  have hH : ContDiffAt ℝ ∞ (L.toContinuousLinearMap ∘ χ ∘ f) z :=
    L.toContinuousLinearMap.contDiff.contDiffAt.comp z hg
  have hH' : HasFDerivAt (L.toContinuousLinearMap ∘ χ ∘ f)
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) z := by
    refine (L.toContinuousLinearMap.hasFDerivAt.comp z
      (hg.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
  refine ⟨hH.localInverse hH' (by simp) ∘ L.toContinuousLinearMap ∘ χ, ?_,
    (hH.hasStrictFDerivAt' hH' (by simp)).eventually_left_inverse⟩
  exact (hH.to_localInverse hH' (by simp)).contMDiffAt.comp (f z)
    (L.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp (f z) hχ)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The band coordinate of a point of the plane: its angle, and its distance from the unit
circle. -/
private def rimPoint (z : ℂ) : ℝ × ℝ :=
  (Complex.arg z, ‖z‖ - 1)

/-- A continuous choice of the band coordinate near the point `z`. -/
private def rimNear (z w : ℂ) : ℝ × ℝ :=
  ((Complex.log (w / z)).im + Complex.arg z, ‖w‖ - 1)

private theorem contDiffAt_rimNear {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (rimNear z) z := by
  have h : ContDiffAt ℂ ∞ Complex.log (z / z) :=
    Complex.contDiffAt_log (by rw [div_self hz]; exact Complex.one_mem_slitPlane)
  have hL : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / z)) z :=
    ContDiffAt.comp (f := fun w : ℂ => w / z) z (h.restrict_scalars ℝ) (contDiffAt_id.div_const z)
  exact ((Complex.imCLM.contDiff.contDiffAt.comp z hL).add contDiffAt_const).prodMk
    ((contDiffAt_norm ℝ hz).sub contDiffAt_const)

/-- The band coordinate of a point has an injective differential. -/
private theorem injective_fderiv_rimNear {z : ℂ} (hz : z ≠ 0) :
    Injective (fderiv ℝ (rimNear z) z) := by
  set Q : ℝ × ℝ → ℂ := fun p => ((1 + p.2 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I)
  have hQ : Q ∘ rimNear z =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    have h1 := Complex.norm_mul_exp_arg_mul_I (w / z)
    have h2 := Complex.norm_mul_exp_arg_mul_I z
    have h3 : ‖w‖ = ‖w / z‖ * ‖z‖ := by rw [← norm_mul, div_mul_cancel₀ _ hz]
    calc Q (rimNear z w) = (‖w‖ : ℂ) * Complex.exp ((Complex.arg (w / z) + Complex.arg z : ℝ) *
          Complex.I) := by simp [Q, rimNear, Complex.log_im]
      _ = (‖w / z‖ * Complex.exp (Complex.arg (w / z) * Complex.I)) *
          (‖z‖ * Complex.exp (Complex.arg z * Complex.I)) := by
        rw [h3, Complex.ofReal_add, add_mul, Complex.exp_add]
        push_cast
        ring
      _ = w := by rw [h1, h2, div_mul_cancel₀ _ hz]
  have hQd : Differentiable ℝ Q :=
    (Complex.ofRealCLM.differentiable.comp (differentiable_snd.const_add 1)).mul
      ((Complex.ofRealCLM.differentiable.comp differentiable_fst).mul_const Complex.I).cexp
  have h := hQ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hQd _) ((contDiffAt_rimNear hz).differentiableAt (by simp)), fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ Q (rimNear z z)) fun v => DFunLike.congr_fun h v

/-- The band has one value at the two coordinates. -/
private theorem band_rimNear {G : ℝ × ℝ → S} (hG : FloerAnalysis.Isotopy.IsBand G) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) : G (rimNear z w) = G (rimPoint w) := by
  have h := Complex.arg_mul_coe_angle (div_ne_zero hw hz) hz
  rw [div_mul_cancel₀ _ hz, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have hper : Periodic (fun s => G (s, ‖w‖ - 1)) (2 * Real.pi) := fun s => hG.periodic s _
  rw [rimPoint, rimNear, Complex.log_im, show Complex.arg w =
    Complex.arg (w / z) + Complex.arg z + k * (2 * Real.pi) by linarith]
  exact (hper.int_mul k _).symm

/-- **Smooth circles on a Riemann surface are two-sided.** -/
theorem isTwoSidedCircle_of_isSmoothEmbedding [RiemannSurface S] [SigmaCompactSpace S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hinj : Injective ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) {h : M → ℝ} (hh : ∀ p, h (ι p) = 0)
    {b : Circle → S} (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) :
    IsTwoSidedCircle h (ι ∘ b) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨hγ, hper, hne, hγi⟩ := hb.comp_circleExp (by simp)
  obtain ⟨G, hG, hG0, -⟩ := FloerAnalysis.Isotopy.exists_isBand (n := Unit)
    (γ := fun _ => b ∘ Circle.exp) (fun _ => hγ) (fun _ => hper)
    (fun _ s h0 => hne s (ContinuousLinearMap.ext_ring h0)) (fun _ => hγi)
    (fun _ _ e => absurd rfl e) isClosed_empty fun _ => disjoint_empty _
  replace hG := hG ()
  replace hG0 := hG0 ()
  have hz0 : ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) → z ≠ 0 ∧ |‖z‖ - 1| < 1 := fun z hz =>
    ⟨norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) hz.1), abs_lt.2
        ⟨lt_sub_iff_add_lt.2 (lt_of_le_of_lt (by norm_num) hz.1), sub_lt_iff_lt_add.2
        (hz.2.trans_le (by norm_num))⟩⟩
  have hloc : ∀ z : ℂ, z ≠ 0 → (fun w => ι (G () (rimPoint w))) =ᶠ[𝓝 z]
      fun w => ι (G () (rimNear z w)) := fun z hz => by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [band_rimNear hG hz hw]
  have hsm : ∀ z : ℂ, z ≠ 0 →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => ι (G () (rimPoint w))) z := fun z hz =>
    ((hι.comp hG.contMDiff).contMDiffAt.comp z
      (contDiffAt_rimNear hz).contMDiffAt).congr_of_eventuallyEq (hloc z hz)
  refine ⟨1 / 2, 3 / 2, fun z => ι (G () (rimPoint z)), by norm_num, by norm_num, by norm_num,
    fun z hz => (hsm z (hz0 z hz).1).contMDiffWithinAt, fun z hz w hw e => ?_,
    fun z hz => ⟨hh _, exists_leftInverse_of_injective_mfderiv (hsm z (hz0 z hz).1) ?_⟩,
    fun u => ?_⟩
  · obtain ⟨h1, k, h2⟩ := hG.injective _ _ (hz0 z hz).2 (hz0 w hw).2 (hinj e)
    rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w,
      show ‖z‖ = ‖w‖ from sub_left_injective h1, Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩]
    rw [show Complex.arg z = Complex.arg w + k * (2 * Real.pi) from sub_eq_iff_eq_add'.1 h2]
    push_cast
    ring
  · have hr := (contDiffAt_rimNear (hz0 z hz).1).differentiableAt (by simp)
    have h1 := ((hG.isLocalDiffeomorphAt (rimNear z z)
      (hz0 z hz).2).mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 := injective_fderiv_rimNear (hz0 z hz).1
    rw [← mfderiv_eq_fderiv] at h2
    rw [(hloc z (hz0 z hz).1).mfderiv_eq]
    have h3 := mfderiv_comp z (I' := 𝓘(ℝ, ℝ × ℝ)) (g := ι ∘ G ()) (f := rimNear z)
      ((hι.comp hG.contMDiff).mdifferentiableAt (by simp)) hr.mdifferentiableAt
    rw [mfderiv_comp (rimNear z z) (I' := 𝓘(ℝ, ℂ)) (hι.mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (by simp))] at h3
    exact h3 ▸ ((hd _).comp h1).comp h2
  · change ι (G () (rimPoint u)) = ι (b u)
    rw [show rimPoint u = (Complex.arg u, 0) from Prod.ext rfl (sub_eq_zero.2 (Circle.norm_coe u)),
      hG0, comp_apply, Circle.exp_arg]

end FurtherProofs.ContactClass

end
