/-
Where the fan of a handlebody starts, the combing is normal to the surface.
-/
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan

/-!
# The start of a fan

In the ball around the singularity of index two, the model field of a framing that a framed Heegaard
diagram presents is vertical at two points. The fans of the two handlebodies arrive there along the
normal of the surface.

## Main results

* `FurtherProofs.KuperbergFramed.continuous_frame_mfderiv`: frame coordinates of the differential
  of a smooth map.
* `FurtherProofs.KuperbergFramed.isCombingZero_of_isFan`: the first vector is normal to the
  surface where the fan starts.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan fanInversion fanVelocity modelCombing)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {h : M → ℝ} {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M}
  {χ Θ : EuclideanSpace ℝ (Fin 3) → M} {H S : Set M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The frame coordinates of the image of a vector under the differential of a smooth map depend
continuously on the point and the vector. -/
theorem continuous_frame_mfderiv (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ) :
    Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (F (χ q.1)).symm (mfderiv (𝓡 3) I χ q.1 q.2) := by
  have h1 : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      q.2 i • (F (χ q.1)).symm (mfderiv (𝓡 3) I χ q.1 (EuclideanSpace.single i (1 : ℝ))) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).smul
      ((continuous_frame_symm_mfderiv hF hχ _).comp continuous_fst)
  refine (continuous_finsetSum Finset.univ fun i _ => h1 i).congr fun q => ?_
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (χ q.1)).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) I χ q.1).toLinearMap
  have h2 : q.2 = ∑ i, q.2 i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change ∑ i, q.2 i • L (EuclideanSpace.single i (1 : ℝ)) = L q.2
  conv_rhs => rw [h2, map_sum]
  simp only [map_smul]

/-- The inversion is smooth away from the origin. -/
theorem contDiffAt_fanInversion {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ fanInversion v := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[-v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3)) := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [(hp 0).neg, hp 1, hp 2]
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv (by simpa using hv)).smul h1.contDiffAt

/-- At the points of the boundary plane the inversion keeps the vertical direction. -/
theorem fderiv_fanInversion {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hv2 : v 2 = 0) :
    fderiv ℝ fanInversion v (EuclideanSpace.single 2 1) =
      (‖v‖ ^ 2)⁻¹ • EuclideanSpace.single 2 1 := by
  have h0 : ‖v‖ ^ 2 ≠ 0 := by simpa using hv
  have h1 : HasLineDerivAt ℝ fanInversion ((‖v‖ ^ 2)⁻¹ • EuclideanSpace.single 2 1) v
      (EuclideanSpace.single 2 (1 : ℝ)) := by
    have h2 : HasDerivAt (fun s : ℝ => ‖v + s • EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2) 0 0 := by
      have h3 : (fun s : ℝ => ‖v + s • EuclideanSpace.single 2 (1 : ℝ)‖ ^ 2) =
          fun s => ‖v‖ ^ 2 + s ^ 2 := by
        funext s
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [hv2]
      rw [h3]
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (‖v‖ ^ 2)
    have h4 : HasDerivAt (fun s : ℝ => (!₂[-v 0, v 1, s] : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single 2 1) 0 := by
      have h5 : (fun s : ℝ => (!₂[-v 0, v 1, s] : EuclideanSpace ℝ (Fin 3))) =
          fun s => !₂[-v 0, v 1, 0] + s • EuclideanSpace.single 2 1 := by
        funext s
        ext i
        fin_cases i <;> simp
      rw [h5]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 (1 : ℝ))).const_add
        (!₂[-v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3))
    have h6 := (h2.inv (by simpa using hv)).smul h4
    simp only [zero_smul, add_zero, neg_zero, zero_div, Pi.inv_apply] at h6
    refine h6.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [fanInversion, hv2]
  exact ((contDiffAt_fanInversion hv).differentiableAt (by simp)).lineDeriv_eq_fderiv.symm.trans
    h1.lineDeriv

/-- **Near its start a fan arrives at the surface in the vertical direction of the chart**, which is
then normal to the surface. -/
theorem inner_frame_vertical (hF : IsFraming o F) (hσ : σ = 1 ∨ σ = -1)
    (hχ : ContMDiff (𝓡 3) I ∞ χ) (hinj : ∀ v, Function.Injective (mfderiv (𝓡 3) I χ v))
    (hsurf : ∀ v, v 2 = 0 → χ v ∈ H ∩ S) (hγ : ∀ v, ‖v‖ ≤ 1 → ∀ j, χ v ≠ γ j 1)
    (hΘ : IsFan F H S γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = 0) (hx2 : 2 < ‖x‖) {i : Fin 3} (hi : i ≠ 2) :
    inner ℝ ((F (χ (!₂[0, σ / 2, 0] + fanInversion x))).symm (mfderiv (𝓡 3) I χ
        (!₂[0, σ / 2, 0] + fanInversion x) (EuclideanSpace.single 2 (1 : ℝ))))
      ((F (χ (!₂[0, σ / 2, 0] + fanInversion x))).symm (mfderiv (𝓡 3) I χ
        (!₂[0, σ / 2, 0] + fanInversion x) (EuclideanSpace.single i (1 : ℝ)))) = 0 := by
  obtain ⟨-, -, -, -, -, hfar, -, harr, -⟩ := hΘ
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, σ / 2, 0] with hq₀
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hΘx : Θ x = χ (q₀ + fanInversion x) := hfar x (by simp [hx]) hx2.le
  obtain ⟨ν, hν, -, hcurve, -⟩ := harr x hx fun j => hΘx ▸
    hγ _ (norm_le_one_of_mem_startBall hσ (add_fanInversion_mem_startBall hx2.le)) j
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y w => (F (χ y)).symm (mfderiv (𝓡 3) I χ y w)
  have hT : ∀ y w, T y w = 0 → w = 0 := fun y w h0 =>
    hinj y (((F (χ y)).symm.map_eq_zero_iff.1 h0).trans (map_zero (mfderiv (𝓡 3) I χ y)).symm)
  have hsmul : ∀ y (r : ℝ) w, T y (r • w) = r • T y w := fun y r w =>
    (congrArg (F (χ y)).symm (map_smul (mfderiv (𝓡 3) I χ y) r w)).trans (map_smul _ r _)
  have hF' : ∀ {p p' : M}, p = p' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F p).symm w = (F p').symm w := by
    rintro p _ rfl w
    rfl
  have hvel : ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x, T (q₀ + fanInversion v)
      (fderiv ℝ fanInversion v (EuclideanSpace.single 2 1)) = fanVelocity F Θ v := by
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < σ * v 2} := isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_const_lt hx2)] with v hv hv2
    have hev : Θ =ᶠ[𝓝 v] χ ∘ fun u => q₀ + fanInversion u := by
      filter_upwards [hopen.mem_nhds hv, continuous_norm.continuousAt.eventually_const_lt hv2]
        with u hu hu2 using hfar u (le_of_lt hu) hu2.le
    have hg : HasFDerivAt (fun u => q₀ + fanInversion u) (fderiv ℝ fanInversion v) v :=
      ((contDiffAt_fanInversion (norm_pos_iff.1 (by linarith))).differentiableAt
        (by simp)).hasFDerivAt.const_add q₀
    have hd := ((hχ.mdifferentiableAt (by simp)).hasMFDerivAt.comp v hg.hasMFDerivAt)
      |>.congr_of_eventuallyEq hev
    rw [fanVelocity, hd.mfderiv]
    exact hF' hev.eq_of_nhds.symm _
  have hlim : Tendsto (fun v => fanVelocity F Θ v) (𝓝[{v | 0 < σ * v 2}] x)
      (𝓝 ((‖x‖ ^ 2)⁻¹ • T (q₀ + fanInversion x) (EuclideanSpace.single 2 1))) := by
    have h1 : ContinuousAt (fun v => (q₀ + fanInversion v,
        fderiv ℝ fanInversion v (EuclideanSpace.single 2 1))) x :=
      (continuousAt_const.add (contDiffAt_fanInversion hx0).continuousAt).prodMk
        (((contDiffAt_fanInversion hx0).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
          continuousAt_const)
    have h2 := ((continuous_frame_mfderiv hF hχ).continuousAt.comp h1).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {v | 0 < σ * v 2}))
    rw [← hsmul, ← fderiv_fanInversion hx0 hx]
    exact h2.congr' hvel
  have hne : (‖x‖ ^ 2)⁻¹ • T (q₀ + fanInversion x) (EuclideanSpace.single 2 1) ≠ 0 := by
    refine smul_ne_zero (inv_ne_zero (by simpa using hx0)) fun h0 => ?_
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hT _ _ h0)
  have hbot : (𝓝[{v : EuclideanSpace ℝ (Fin 3) | 0 < σ * v 2}] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε =>
      ⟨x + (σ * (ε / 2)) • EuclideanSpace.single 2 1, ?_, ?_⟩)
    · have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      simp [hx, ← mul_assoc, hσ2, hε]
    · have hσ2 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_mul, Real.norm_eq_abs, hσ2]
      simp [abs_of_pos hε, hε]
  have hνeq := tendsto_nhds_unique hν ((hlim.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul hlim)
  set y := q₀ + fanInversion x with hy
  have hg : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
  have hy2 : y 2 = 0 := by simp [hy, hq₀, fanInversion, hx]
  have hc := (hχ.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hg.hasFDerivAt.hasMFDerivAt
  have h1 := hcurve (χ ∘ fun s : ℝ => y + s • EuclideanSpace.single i (1 : ℝ))
    (hχ.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)
    (fun s => hsurf _ (by simp [hy2, hi.symm])) (by simp [hΘx])
  rw [hc.mfderiv] at h1
  have h2 : T (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single i 1) = T y (EuclideanSpace.single i 1) := by
    rw [one_smul, zero_smul, add_zero]
  have h3 : inner ℝ ν (T y (EuclideanSpace.single i 1)) = 0 := by
    rw [← h2]
    refine Eq.trans ?_ h1
    exact congrArg (inner ℝ ν) (hF' (by simp [hΘx]) _)
  rw [hνeq, real_inner_smul_left, real_inner_smul_left] at h3
  exact ((mul_eq_zero.1 h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hne)) |>
    mul_eq_zero.1).resolve_left (inv_ne_zero (by simpa using hx0))

/-- The inversion, done twice. -/
theorem fanInversion_fanInversion {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ‖fanInversion v‖ = ‖v‖⁻¹ ∧ fanInversion (fanInversion v) = v := by
  have h1 : ‖(!₂[-v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h2 : ‖fanInversion v‖ = ‖v‖⁻¹ := by
    rw [fanInversion, norm_smul, norm_inv, norm_pow, norm_norm, h1]
    field_simp
  refine ⟨h2, ?_⟩
  rw [fanInversion, h2]
  ext i
  fin_cases i <;> simp [fanInversion] <;> field_simp

/-- **In the ball in which a fan starts the vertical direction of the chart is normal to the
surface.** -/
theorem inner_frame_vertical_of_mem_startBall (hF : IsFraming o F) (hσ : σ = 1 ∨ σ = -1)
    (hχ : ContMDiff (𝓡 3) I ∞ χ) (hinj : ∀ v, Function.Injective (mfderiv (𝓡 3) I χ v))
    (hsurf : ∀ v, v 2 = 0 → χ v ∈ H ∩ S) (hγ : ∀ v, ‖v‖ ≤ 1 → ∀ j, χ v ≠ γ j 1)
    (hΘ : IsFan F H S γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ startBall σ) (hv2 : v 2 = 0) {i : Fin 3} (hi : i ≠ 2) :
    inner ℝ ((F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single 2 (1 : ℝ))))
      ((F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single i (1 : ℝ)))) = 0 := by
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, σ / 2, 0] with hq₀
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    inner ℝ ((F (χ y)).symm (mfderiv (𝓡 3) I χ y (EuclideanSpace.single 2 (1 : ℝ))))
      ((F (χ y)).symm (mfderiv (𝓡 3) I χ y (EuclideanSpace.single i (1 : ℝ))))
  have hf : Continuous f := (continuous_frame_symm_mfderiv hF hχ _).inner
    (continuous_frame_symm_mfderiv hF hχ _)
  have key : ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → u 2 = 0 → ‖u‖ ≤ 1 / 2 →
      ∀ s ∈ Icc (0 : ℝ) 1, f (q₀ + s • u) = 0 := fun u hu hu2 hu1 => by
    have hcl : IsClosed {s : ℝ | f (q₀ + s • u) = 0} := isClosed_eq
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    refine fun s hs => hcl.closure_subset_iff.2 (fun s hs => ?_) hs
    have hsu : s • u ≠ 0 := smul_ne_zero hs.1.ne' hu
    obtain ⟨h1, h2⟩ := fanInversion_fanInversion hsu
    have h3 : ‖s • u‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      nlinarith [hs.1, hs.2, norm_pos_iff.2 hu]
    have h4 := inner_frame_vertical hF hσ hχ hinj hsurf hγ hΘ (x := fanInversion (s • u))
      (by simp [fanInversion, hu2]) (by
        rw [h1, lt_inv_comm₀ two_pos (norm_pos_iff.2 hsu)]
        simpa using h3) hi
    rw [h2] at h4
    exact h4
  by_cases hvq : v = q₀
  · have h1 := key (EuclideanSpace.single 0 (1 / 2)) (by simp) (by simp) (by simp) 0 (by simp)
    rw [zero_smul, add_zero] at h1
    rw [hvq]
    exact h1
  · have h1 := key (v - q₀) (sub_ne_zero.2 hvq) (by simp [hv2, hq₀])
      (mem_closedBall_iff_norm.1 hv) 1 (by simp)
    rw [one_smul, add_sub_cancel] at h1
    exact h1

/-- A smooth function whose sign is that of the last coordinate has a vertical gradient. -/
theorem fderiv_single_of_sign {f : EuclideanSpace ℝ (Fin 3) → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f v) (hv : v 2 = 0)
    (hsgn : ∀ v, (f v ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ f v ↔ 0 ≤ v 2)) :
    fderiv ℝ f v (EuclideanSpace.single 0 1) = 0 ∧ fderiv ℝ f v (EuclideanSpace.single 1 1) = 0 ∧
      0 ≤ fderiv ℝ f v (EuclideanSpace.single 2 1) := by
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → f v = 0 := fun v hv =>
    le_antisymm ((hsgn v).1.2 hv.le) ((hsgn v).2.2 hv.ge)
  have h1 : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => f (v + s • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ f v (EuclideanSpace.single i 1)) 0 := fun i =>
    hf.hasFDerivAt.hasLineDerivAt _
  refine ⟨?_, ?_, ?_⟩
  · refine (h1 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => h0 _ (by simp [hv])))
  · refine (h1 1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => h0 _ (by simp [hv])))
  · have h4 : Tendsto (slope (fun s : ℝ => f (v + s • EuclideanSpace.single 2 (1 : ℝ))) 0) (𝓝[>] 0)
        (𝓝 (fderiv ℝ f v (EuclideanSpace.single 2 1))) :=
      (hasDerivAt_iff_tendsto_slope.1 (h1 2)).mono_left
        (nhdsWithin_mono _ fun s (hs : 0 < s) => ne_of_gt hs)
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [slope_def_field]
    have h2 : 0 ≤ f (v + s • EuclideanSpace.single 2 1) := (hsgn _).2.2 (by simp [hv, hs.le])
    have h3 : f (v + (0 : ℝ) • EuclideanSpace.single 2 1) = 0 := h0 _ (by simp [hv])
    rw [h3, sub_zero, sub_zero]
    exact div_nonneg h2 hs.le

/-- **The first vector is normal to the surface where the fan starts.** -/
theorem isCombingZero_of_isFan (hF : IsFraming o F) (hσ : σ = 1 ∨ σ = -1)
    (hχ : ContMDiff (𝓡 3) I ∞ χ) (hbij : ∀ v, Function.Bijective (mfderiv (𝓡 3) I χ v))
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0)
    (hsgn : ∀ v, (h (χ v) ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ h (χ v) ↔ 0 ≤ v 2))
    (hHS : ∀ p, h p = 0 → p ∈ H ∩ S) (hγ : ∀ v, ‖v‖ ≤ 1 → ∀ j, χ v ≠ γ j 1)
    (hmodel : ∃ c : ℝ, 0 < c ∧ F (χ !₂[0, σ / 2, 0]) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) I χ !₂[0, σ / 2, 0] (modelCombing !₂[0, σ / 2, 0]))
    (hΘ : IsFan F H S γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ) :
    IsCombingZero F h (χ !₂[0, σ / 2, 0]) ∧ 0 < σ * frameGradient F h (χ !₂[0, σ / 2, 0]) 0 := by
  obtain ⟨c, hc, hmodel⟩ := hmodel
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → h (χ v) = 0 := fun v hv =>
    le_antisymm ((hsgn v).1.2 hv.le) ((hsgn v).2.2 hv.ge)
  have hin : ∀ i : Fin 3, i ≠ 2 → inner ℝ ((F (χ !₂[0, σ / 2, 0])).symm (mfderiv (𝓡 3) I χ
        !₂[0, σ / 2, 0] (EuclideanSpace.single 2 (1 : ℝ))))
      ((F (χ !₂[0, σ / 2, 0])).symm (mfderiv (𝓡 3) I χ
        !₂[0, σ / 2, 0] (EuclideanSpace.single i (1 : ℝ)))) = 0 := fun i hi => by
    have hpath : Continuous fun s : ℝ => (!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3)) +
        s • EuclideanSpace.single 1 1 := continuous_const.add (continuous_id.smul continuous_const)
    have hT : ∀ j : Fin 3, Continuous fun s : ℝ => (F (χ (!₂[0, σ / 2, 0] +
        s • EuclideanSpace.single 1 1))).symm (mfderiv (𝓡 3) I χ (!₂[0, σ / 2, 0] +
          s • EuclideanSpace.single 1 1) (EuclideanSpace.single j (1 : ℝ))) := fun j =>
      (continuous_frame_symm_mfderiv hF hχ _).comp hpath
    have hlim := (((hT 2).inner (𝕜 := ℝ) (hT i)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (f₁ := fun _ => (0 : ℝ)) ?_)
    · have hend : (!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3)) +
          (0 : ℝ) • EuclideanSpace.single 1 1 = !₂[0, σ / 2, 0] := by
        rw [zero_smul, add_zero]
      exact hend ▸ hzero
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
      have hx : ‖(!₂[0, s⁻¹, 0] : EuclideanSpace ℝ (Fin 3))‖ = s⁻¹ := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs, abs_of_pos hs.1]
      have hinv : fanInversion !₂[0, s⁻¹, 0] = s • EuclideanSpace.single 1 1 := by
        rw [fanInversion, hx]
        ext j
        fin_cases j
        · simp
        · simp [sq, hs.1.ne']
        · simp
      have key := inner_frame_vertical hF hσ hχ (fun v => (hbij v).1)
        (fun v hv => hHS _ (h0 v hv)) hγ hΘ (x := !₂[0, s⁻¹, 0]) (by simp) (by
          rw [hx, lt_inv_comm₀ two_pos hs.1]
          simpa using hs.2) hi
      rw [hinv] at key
      exact key.symm
  have hvert : modelCombing !₂[0, σ / 2, 0] = (σ / 2) • EuclideanSpace.single 2 1 := by
    ext j
    fin_cases j
    · simp [modelCombing, div_pow, hσ2]
      norm_num
    · simp [modelCombing]
    · simp [modelCombing]
  rw [hvert] at hmodel
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, σ / 2, 0] with hq₀
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] TangentSpace I (χ q₀) := (mfderiv (𝓡 3) I χ q₀).toLinearMap
  let N : TangentSpace I (χ q₀) →ₗ[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) h (χ q₀)).toLinearMap
  have hne : c * (σ / 2) ≠ 0 := mul_ne_zero hc.ne' (by rcases hσ with rfl | rfl <;> norm_num)
  have hD : F (χ q₀) (EuclideanSpace.single 0 1) =
      (c * (σ / 2)) • D (EuclideanSpace.single 2 1) := by
    rw [mul_smul, ← map_smul D]
    exact hmodel
  have hND : ∀ w, fderiv ℝ (h ∘ χ) q₀ w = N (D w) := fun w =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) (mfderiv_eq_fderiv.symm.trans
      (mfderiv_comp q₀ (hh.mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))))
  obtain ⟨e0, e1, e2⟩ := fderiv_single_of_sign
    ((hh.comp hχ).contDiff.differentiable (by simp) q₀) (by simp [hq₀]) hsgn
  rw [hND] at e0 e1 e2
  have hsum : ∀ u : EuclideanSpace ℝ (Fin 3), D u = u 0 • D (EuclideanSpace.single 0 1) +
      u 1 • D (EuclideanSpace.single 1 1) + u 2 • D (EuclideanSpace.single 2 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext j
    fin_cases j <;> simp
  have hND2 : ∀ u, N (D u) = u 2 * N (D (EuclideanSpace.single 2 1)) := fun u => by
    rw [hsum u, map_add, map_add, map_smul, map_smul, map_smul, e0, e1]
    simp
  have hpos : 0 < N (D (EuclideanSpace.single 2 1)) := by
    refine e2.lt_of_ne fun hz => ?_
    obtain ⟨i, hi⟩ := hreg (χ q₀) (h0 _ (by simp [hq₀]))
    obtain ⟨u, hu⟩ := (hbij q₀).2 (F (χ q₀) (EuclideanSpace.single i 1))
    refine hi ?_
    change N (F (χ q₀) (EuclideanSpace.single i 1)) = 0
    rw [← hu]
    exact (hND2 u).trans (by rw [← hz, mul_zero])
  have h1 : (F (χ q₀)).symm (D (EuclideanSpace.single 2 1)) =
      (c * (σ / 2))⁻¹ • EuclideanSpace.single 0 1 := by
    rw [eq_inv_smul_iff₀ hne, ← map_smul, ← hD, LinearEquiv.symm_apply_apply]
  have hcoord : ∀ i : Fin 3, i ≠ 2 → (F (χ q₀)).symm (D (EuclideanSpace.single i 1)) 0 = 0 := by
    intro i hi
    have h2 : inner ℝ ((F (χ q₀)).symm (D (EuclideanSpace.single 2 1)))
      ((F (χ q₀)).symm (D (EuclideanSpace.single i 1))) = 0 := hin i hi
    rw [h1, real_inner_smul_left] at h2
    simpa [EuclideanSpace.inner_single_left] using (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hne)
  have hzero : ∀ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 → N (F (χ q₀) w) = 0 := fun w hw => by
    obtain ⟨u, hu⟩ : ∃ u, D u = F (χ q₀) w := (hbij q₀).2 _
    have h2 := congrArg (F (χ q₀)).symm hu
    rw [LinearEquiv.symm_apply_apply, hsum u, map_add, map_add, map_smul, map_smul, map_smul,
      h1] at h2
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
    simp only [PiLp.add_apply, PiLp.smul_apply, hcoord 0 (by decide), hcoord 1 (by decide), hw,
      smul_eq_mul, mul_zero, zero_add, PiLp.single_apply, if_true, mul_one] at h3
    rw [← hu, hND2, (mul_eq_zero.1 h3).resolve_right (inv_ne_zero hne), zero_mul]
  refine ⟨⟨hzero _ (by simp), hzero _ (by simp)⟩, ?_⟩
  change 0 < σ * N (F (χ q₀) (EuclideanSpace.single 0 1))
  rw [hD, map_smul, smul_eq_mul, show σ * (c * (σ / 2) * N (D (EuclideanSpace.single 2 1))) =
    σ ^ 2 * (c / 2 * N (D (EuclideanSpace.single 2 1))) by ring, hσ2, one_mul]
  exact mul_pos (half_pos hc) hpos

end FurtherProofs.KuperbergFramed
