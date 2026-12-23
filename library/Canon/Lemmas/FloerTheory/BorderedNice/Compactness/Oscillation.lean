/-
Oscillation of almost holomorphic maps of the disc to the strip.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Arcs
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Energy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Topology

/-!
# Oscillation up to the circle

An almost holomorphic map of the disc to the strip whose real part tends to one of `0` and `1` at
the nearby points of the circle has a modulus of continuity at a point of the closed disc that
depends on nothing else: a short arc bounds a part of the disc on which neither part of the map
exceeds its values on the arc.  So it has limits at those points of the circle.

## Main results

* `FloerTheory.BorderedNice.norm_sub_le_of_short_arc`: inside a short arc.
* `FloerTheory.BorderedNice.exists_modulus`: the modulus of continuity.
* `FloerTheory.BorderedNice.exists_tendsto_of_re_tendsto`: the limits at the circle.
-/

open Set MeasureTheory Filter Topology Metric
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.BorderedNice

/-- The closed disc cut by a closed disc about one of its points is the closure of its interior. -/
theorem closure_ball_inter_ball {p : ℂ} {r : ℝ} (hp : ‖p‖ ≤ 1) (hr : 0 < r) (hr1 : r < 1) :
    closure (ball (0 : ℂ) 1 ∩ ball p r) = closedBall 0 1 ∩ closedBall p r := by
  obtain ⟨u, hu, hpu⟩ := exists_unit_eq_norm_mul p
  have hne : (ball (0 : ℂ) 1 ∩ ball p r).Nonempty := by
    refine ⟨arcPoint p u (r / 2) 0, mem_ball_zero_iff.2
      (norm_arcPoint_zero_lt hu hpu hp (half_pos hr) (by linarith)), mem_ball.2 ?_⟩
    rw [dist_arcPoint hu (half_pos hr).le]
    linarith
  have hi : interior (closedBall (0 : ℂ) 1 ∩ closedBall p r) = ball 0 1 ∩ ball p r := by
    rw [interior_inter, interior_closedBall _ one_ne_zero, interior_closedBall _ hr.ne']
  rw [← hi, ((convex_closedBall _ _).inter
    (convex_closedBall _ _)).closure_interior_eq_closure_of_nonempty_interior (hi ▸ hne)]
  exact (isClosed_closedBall.inter isClosed_closedBall).closure_eq

variable {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f (ball 0 1))
  (hA : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1‖ ≤
    1 / 4 * ‖fderiv ℝ f z 1‖)
include hf hA

/-- **Inside a short arc.**  If on the part in the disc of a circle about a point the map stays
within `η` of one value, and nearby its real part tends to one of `0` and `1` at the unit circle,
then inside the circle it stays within `2 η` of that value. -/
theorem norm_sub_le_of_short_arc {p u : ℂ} {r η c : ℝ} (hu : ‖u‖ = 1)
    (hpu : p = (‖p‖ : ℂ) * u) (hp : ‖p‖ ≤ 1) (hr : 0 < r) (hr1 : r < 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball p r, (f z).re ∈ Icc (0 : ℝ) 1) (hc : c = 0 ∨ c = 1)
    (hedge : ∀ y ∈ sphere (0 : ℂ) 1 ∩ closedBall p r,
      Tendsto (fun z => (f z).re) (𝓝[ball 0 1] y) (𝓝 c))
    (harc : ∀ φ ∈ Icc (-π) π, ‖arcPoint p u r φ‖ < 1 →
      ‖f (arcPoint p u r φ) - f (arcPoint p u r 0)‖ ≤ η)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 ∩ ball p r) :
    ‖f z - f (arcPoint p u r 0)‖ ≤ 2 * η := by
  set Ω : Set ℂ := ball 0 1 ∩ ball p r
  set γ := arcPoint p u r
  set v := f (γ 0)
  have hγ0 : γ 0 ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (norm_arcPoint_zero_lt hu hpu hp hr hr1)
  have hη : 0 ≤ η := (norm_nonneg _).trans
    (harc 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ (mem_ball_zero_iff.1 hγ0))
  have hsphere : ∀ y, ‖y‖ < 1 → dist y p = r → ‖f y - v‖ ≤ η := fun y hy h => by
    obtain ⟨φ, hφ, rfl⟩ := exists_arcPoint_eq hu h
    exact harc φ hφ hy
  -- the value of the real part on the circle
  have hcv : ∀ y, ‖y‖ < 1 → dist y p ≤ r → 1 ≤ ‖p‖ + r → |c - v.re| ≤ η := fun y _ _ h3 => by
    obtain ⟨φ, hφ, h1⟩ : ∃ φ ∈ Icc 0 π, ‖γ φ‖ = 1 := by
      refine intermediate_value_Icc Real.pi_pos.le
        (continuous_arcPoint p u r).norm.continuousOn
        ⟨(norm_arcPoint_zero_lt hu hpu hp hr hr1).le, ?_⟩
      have h2 := norm_arcPoint_sq hu hpu r π
      rw [Real.cos_pi] at h2
      show 1 ≤ ‖arcPoint p u r π‖
      nlinarith [norm_nonneg (arcPoint p u r π), norm_nonneg p]
    have hφ0 : φ ≠ 0 := fun h0 => (mem_ball_zero_iff.1 hγ0).ne (h0 ▸ h1)
    have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, s * φ ∈ Icc (-π) π ∧ ‖γ (s * φ)‖ < 1 := fun s hs => by
      have habs : |s * φ| < |φ| := by
        rw [abs_mul, abs_of_pos hs.1]
        exact mul_lt_of_lt_one_left (abs_pos.2 hφ0) hs.2
      have hφπ : |φ| ≤ π := abs_le.2 ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      exact ⟨abs_le.1 (habs.le.trans hφπ),
        norm_arcPoint_lt_of_abs_lt hu hpu hr hr1 hφπ habs h1.le⟩
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    have hlim : Tendsto (fun s => γ (s * φ)) (𝓝[<] 1) (𝓝[ball 0 1] γ φ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun s hs => mem_ball_zero_iff.2 (hmem s hs).2⟩
      have h := (((continuous_arcPoint p u r).comp (continuous_mul_const φ)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      simpa [Function.comp_def] using h
    refine le_of_tendsto ((((hedge (γ φ) ⟨mem_sphere_zero_iff_norm.2 h1,
      mem_closedBall.2 (dist_arcPoint hu hr.le φ).le⟩).comp hlim).sub_const v.re).abs)
      (hev.mono fun s hs => ?_)
    simpa using (Complex.abs_re_le_norm _).trans (harc _ (hmem s hs).1 (hmem s hs).2)
  have hΩo : IsOpen Ω := isOpen_ball.inter isOpen_ball
  have hΩc : IsPreconnected Ω :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  -- a continuous function below `M` at the first point is below any higher level somewhere inside
  have hlow : ∀ {g : ℂ → ℝ} {M M' : ℝ}, ContinuousOn g (ball 0 1) → g (γ 0) ≤ M → M < M' →
      ∃ y ∈ Ω, g y < M' := fun {g M M'} hg hM hlt => by
    have h0 : γ 0 ∈ closure Ω := (closure_ball_inter_ball hp hr hr1).symm ▸
      ⟨ball_subset_closedBall hγ0, mem_closedBall.2 (dist_arcPoint hu hr.le 0).le⟩
    have : (𝓝[Ω] (γ 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
    obtain ⟨y, hy, hlt'⟩ := ((eventually_mem_nhdsWithin (s := Ω)).and
      (((hg.continuousAt (isOpen_ball.mem_nhds hγ0)).eventually
        (eventually_lt_nhds (hM.trans_lt hlt))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨y, hy, hlt'⟩
  have hAΩ : ∀ y ∈ Ω, ‖fderiv ℝ f y Complex.I - Complex.I * fderiv ℝ f y 1‖ ≤
      1 / 4 * ‖fderiv ℝ f y 1‖ := fun y hy => hA y hy.1
  have hfre : ContinuousOn (fun y => (f y).re) (ball 0 1) :=
    Complex.continuous_re.comp_continuousOn hf.continuousOn
  have hfim : ContinuousOn (fun y => (f y).im) (ball 0 1) :=
    Complex.continuous_im.comp_continuousOn hf.continuousOn
  -- the sets above a level are compact
  have hcpt : ∀ {g : ℂ → ℝ} {E : Set ℝ}, ContinuousOn g (ball 0 1) → IsClosed E →
      (∀ y, ‖y‖ < 1 → dist y p = r → g y ∉ E) →
      (∃ ρ < 1, ∀ y ∈ ball (0 : ℂ) 1 ∩ closedBall p r, ρ ≤ ‖y‖ → g y ∉ E) →
      ∃ K ⊆ Ω, IsCompact K ∧ ∀ y ∈ Ω, g y ∈ E → y ∈ K := fun {g E} hg hE hs hcol => by
    obtain ⟨ρ, hρ, hout⟩ := hcol
    refine ⟨closedBall 0 ρ ∩ closedBall p r ∩ g ⁻¹' E, fun y hy => ?_, ?_, fun y hy h =>
      ⟨⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h' =>
        hout y ⟨hy.1, ball_subset_closedBall hy.2⟩ h'.le h), ball_subset_closedBall hy.2⟩, h⟩⟩
    · have hy1 : ‖y‖ < 1 := (mem_closedBall_zero_iff.1 hy.1.1).trans_lt hρ
      rcases (mem_closedBall.1 hy.1.2).lt_or_eq with h | h
      · exact ⟨mem_ball_zero_iff.2 hy1, mem_ball.2 h⟩
      · exact absurd hy.2 (hs y hy1 h)
    · have hK : IsCompact (closedBall (0 : ℂ) ρ ∩ closedBall p r) :=
        (isCompact_closedBall _ _).inter_right isClosed_closedBall
      exact hK.of_isClosed_subset ((hg.mono (inter_subset_left.trans
        (closedBall_subset_ball hρ))).preimage_isClosed_of_isClosed hK.isClosed hE)
          inter_subset_left
  have hreach : ∀ y ∈ ball (0 : ℂ) 1 ∩ closedBall p r, ∀ ρ, ρ ≤ ‖y‖ → ρ - r ≤ ‖p‖ :=
    fun y hy ρ hρ => by
      linarith [norm_le_norm_add_norm_sub' y p, mem_closedBall.1 hy.2, dist_eq_norm y p]
  have hreΩ : ∀ y ∈ Ω, ∀ s : ℝ, s = 1 ∨ s = -1 → s * (f y).re ≤ s * v.re + η := by
    intro y hy s hs
    refine re_le_of_compact hΩo hΩc (hf.mono inter_subset_left) hAΩ hs
      (fun M' hM => hlow (g := fun y => s * (f y).re) (continuousOn_const.mul hfre)
        (le_add_of_nonneg_right hη) hM) (fun M' hM => ?_) hy
    refine (hcpt (g := fun y => s * (f y).re) (E := Ici M') (continuousOn_const.mul hfre)
      isClosed_Ici (fun y hy1 hyr hE => ?_) ?_).imp
        fun K hK => ⟨hK.1, hK.2.1, fun y hy h => hK.2.2 y hy h.le⟩
    · have h1 := (Complex.abs_re_le_norm _).trans (hsphere y hy1 hyr)
      rw [Complex.sub_re] at h1
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      rw [mem_Ici] at hE
      rcases hs with rfl | rfl <;> linarith
    · by_cases h3 : 1 ≤ ‖p‖ + r
      · obtain ⟨ρ, hρ, hcol⟩ := exists_collar isClosed_closedBall hedge (sub_pos.2 hM)
        refine ⟨ρ, hρ, fun y hy hρy hE => ?_⟩
        obtain ⟨h1, h2⟩ := abs_le.1 (hcv y (mem_ball_zero_iff.1 hy.1) hy.2 h3)
        obtain ⟨h4, h5⟩ := abs_lt.1 (hcol y hy hρy)
        rw [mem_Ici] at hE
        rcases hs with rfl | rfl <;> linarith
      · exact ⟨(‖p‖ + r + 1) / 2, by linarith, fun y hy hρy _ => by
          linarith [hreach y hy _ hρy]⟩
  have himΩ : ∀ y ∈ Ω, ∀ t : ℝ, t = 1 ∨ t = -1 → t * (f y).im ≤ t * v.im + η := by
    intro y hy t ht
    refine im_le_of_compact hΩo hΩc (hf.mono inter_subset_left) hAΩ ht hre
      (fun M' hM => hlow (g := fun y => t * (f y).im) (continuousOn_const.mul hfim)
        (le_add_of_nonneg_right hη) hM) (fun ε hε M' hM => ?_) hy
    refine (hcpt (g := fun y => min (min ((f y).re - ε) (1 - ε - (f y).re))
        (t * (f y).im - M')) (E := Ici 0) ?_ isClosed_Ici (fun y hy1 hyr hE => ?_) ?_).imp
      fun K hK => ⟨hK.1, hK.2.1, fun y hy h1 h2 => hK.2.2 y hy (mem_Ici.2
        (le_min (le_min (sub_nonneg.2 h1.1) (sub_nonneg.2 h1.2)) (sub_nonneg.2 h2.le)))⟩
    · fun_prop
    · have h1 := (Complex.abs_im_le_norm _).trans (hsphere y hy1 hyr)
      rw [Complex.sub_im] at h1
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      simp only [mem_Ici, le_min_iff] at hE
      rcases ht with rfl | rfl <;> linarith [hE.2]
    · obtain ⟨ρ, hρ, hcol⟩ := exists_collar isClosed_closedBall hedge hε
      refine ⟨ρ, hρ, fun y hy hρy hE => ?_⟩
      obtain ⟨h4, h5⟩ := abs_lt.1 (hcol y hy hρy)
      simp only [mem_Ici, le_min_iff] at hE
      rcases hc with rfl | rfl <;> linarith [hE.1.1, hE.1.2]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  have := abs_le.2 ⟨by linarith [hreΩ z hz (-1) (.inr rfl)],
    (by linarith [hreΩ z hz 1 (.inl rfl)] : (f z).re - v.re ≤ η)⟩
  have := abs_le.2 ⟨by linarith [himΩ z hz (-1) (.inr rfl)],
    (by linarith [himΩ z hz 1 (.inl rfl)] : (f z).im - v.im ≤ η)⟩
  linarith

omit hf hA

/-- **The modulus of continuity.**  For every radius and `η` there is one radius, for all almost
holomorphic maps and all points, inside which the maps vary by at most `η`. -/
theorem exists_modulus {ρ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hη : 0 < η) (p : ℂ)
    (hp : ‖p‖ ≤ 1) :
    ∃ δ > 0, ∀ (f : ℂ → ℂ) (c : ℝ), ContDiffOn ℝ 2 f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1‖ ≤
        1 / 4 * ‖fderiv ℝ f z 1‖) →
      (∀ z ∈ ball (0 : ℂ) 1 ∩ closedBall p (2 * ρ), (f z).re ∈ Icc (0 : ℝ) 1) → (c = 0 ∨ c = 1) →
      (∀ y ∈ sphere (0 : ℂ) 1 ∩ closedBall p (2 * ρ),
        Tendsto (fun z => (f z).re) (𝓝[ball 0 1] y) (𝓝 c)) →
      ∀ z ∈ ball (0 : ℂ) 1 ∩ ball p δ, ∀ w ∈ ball (0 : ℂ) 1 ∩ ball p δ, ‖f z - f w‖ ≤ η := by
  obtain ⟨u, hu, hpu⟩ := exists_unit_eq_norm_mul p
  let φ : ContDiffBump p := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  obtain ⟨δ, hδ, hshort⟩ := exists_short_arc (C := 256 * ∫ z, ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2)
    (mul_nonneg (by norm_num) (integral_nonneg fun z => sq_nonneg _)) hρ (by linarith)
    (η := η / 4) (by positivity)
  refine ⟨δ, hδ.1, fun f c hf hA hre hc hedge z hz w hw => ?_⟩
  have hts : tsupport (φ : ℂ → ℝ) = closedBall p (2 * ρ) := φ.tsupport_eq
  have hE : ∫⁻ w in ball (0 : ℂ) 1 ∩ ball p ρ, ENNReal.ofReal (‖fderiv ℝ f w 1‖ ^ 2) ≤
      ENNReal.ofReal (256 * ∫ w, ‖fderiv ℝ (φ : ℂ → ℝ) w‖ ^ 2) := by
    refine le_trans ?_ (lintegral_sq_mul_energy_le hf hA φ.contDiff φ.hasCompactSupport
      (hts ▸ hre) hc (hts ▸ hedge))
    refine (setLIntegral_mono' (isOpen_ball.inter isOpen_ball).measurableSet fun w hw => ?_).trans
      (lintegral_mono_set inter_subset_left)
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hw.2), one_pow, one_mul]
  obtain ⟨r, hr, harc⟩ := hshort f (hf.of_le one_le_two) hA p u hu hpu hE
  have hr0 : 0 < r := hδ.1.trans hr.1
  have hsub : closedBall p r ⊆ closedBall p (2 * ρ) :=
    closedBall_subset_closedBall (by linarith [hr.2])
  have key := fun y hy => norm_sub_le_of_short_arc hf hA hu hpu hp hr0
    (by linarith [hr.2])
    (fun y hy => hre y ⟨hy.1, hsub (ball_subset_closedBall hy.2)⟩) hc
    (fun y hy => hedge y ⟨hy.1, hsub hy.2⟩) harc (z := y) hy
  have h1 := key z ⟨hz.1, ball_subset_ball hr.1.le hz.2⟩
  have h2 := key w ⟨hw.1, ball_subset_ball hr.1.le hw.2⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f (arcPoint p u r 0)) (f w),
    norm_sub_rev (f w) (f (arcPoint p u r 0))]

include hf hA

/-- **The limit at the circle.**  Where, near a point of the circle, the real part lies in `[0, 1]`
and tends to one of `0` and `1` at the circle, the map has a limit, whatever its imaginary part. -/
theorem exists_tendsto_of_re_tendsto {p : ℂ} (hp : ‖p‖ = 1)
    (hre : ∀ᶠ z in 𝓝 p, z ∈ ball (0 : ℂ) 1 → (f z).re ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hc : c = 0 ∨ c = 1)
    (hedge : ∀ᶠ y in 𝓝 p, y ∈ sphere (0 : ℂ) 1 →
      Tendsto (fun z => (f z).re) (𝓝[ball 0 1] y) (𝓝 c)) :
    ∃ L, Tendsto f (𝓝[ball 0 1] p) (𝓝 L) := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hre.and hedge)
  have : (𝓝[ball (0 : ℂ) 1] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hp.le)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  have hρ : 0 < min (1 / 2) (R / 2) := lt_min one_half_pos (half_pos hR)
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus hρ (min_le_left _ _) (half_pos hε) p hp.le
  refine ⟨f '' (ball 0 1 ∩ ball p δ), image_mem_map
    (inter_mem_nhdsWithin _ (ball_mem_nhds p hδ)), ?_⟩
  have hle : closedBall p (2 * min (1 / 2) (R / 2)) ⊆ closedBall p R :=
    closedBall_subset_closedBall (by linarith [min_le_right (1 / 2) (R / 2)])
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  rw [dist_eq_norm]
  exact (hmod f c hf hA (fun y hy => (hsub (hle hy.2)).1 hy.1) hc
    (fun y hy => (hsub (hle hy.2)).2 hy.1) z hz w hw).trans_lt (half_lt_self hε)

end FloerTheory.BorderedNice
