/-
Sliding a Jordan curve along itself.
-/
import Canon.Lemmas.FloerLinks.SameLink.Pin
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# Sliding a Jordan curve along itself

The end of an isotopy of the plane that carries a Jordan curve onto itself turns the curve, with
degree one.  So a family of homeomorphisms that starts at the identity turns it there as well and
keeps the curve all the time.  It fixes a given closed set that misses the curve.

## Main results

* `FoamCat.exists_slide_curve`: the statement.
-/

open Set Metric Jordan FloerLinks.SameLink

open scoped unitInterval

noncomputable section

namespace FoamCat

/-- The unit circle is turned along itself within a thin annulus. -/
private theorem exists_slide_circle {F : Set ℂ} (hF : IsClosed F) (hFS : Disjoint F (sphere 0 1))
    {Ψ : I → ℂ ≃ₜ ℂ} (hΨ : Continuous fun p : I × ℂ => Ψ p.1 p.2) (h0 : ∀ z, Ψ 0 z = z)
    (h1 : Ψ 1 '' sphere 0 1 = sphere 0 1) :
    ∃ P : ℝ → ℂ ≃ₜ ℂ, (Continuous fun p : ℝ × ℂ => P p.1 p.2) ∧ (∀ z, P 0 z = z) ∧
      (∀ τ, ∀ z ∈ F, P τ z = z) ∧ (∀ τ, P τ '' sphere 0 1 = sphere 0 1) ∧
      EqOn (P 1) (Ψ 1) (sphere 0 1) := by
  set g := Ψ 1 with hg
  have hball : g '' ball 0 1 = ball 0 1 := by
    rw [← inside_sphere one_pos, ← inside_image, h1]
  have hnorm : ∀ ζ : Circle, ‖g ζ‖ = 1 := fun ζ =>
    mem_sphere_zero_iff_norm.1 (h1 ▸ mem_image_of_mem g (mem_sphere_zero_iff_norm.2
      (Circle.norm_coe ζ)))
  have hnorm' : ∀ ζ : Circle, ‖g.symm ζ‖ = 1 := fun ζ => by
    obtain ⟨z, hz, e⟩ := h1.superset (mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ))
    rw [← e, g.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hz
  have hdir : ∀ z : ℂ, ‖z‖ = 1 → (dir z : ℂ) = z := fun z hz => by
    have h := norm_mul_dir (z := z) (fun h => by simp [h] at hz)
    rwa [hz, Complex.ofReal_one, one_mul] at h
  have hne : ∀ z : ℂ, ‖z‖ = 1 → z ∈ ({0}ᶜ : Set ℂ) := fun z hz h => by
    rw [mem_singleton_iff.1 h, norm_zero] at hz
    exact zero_ne_one hz
  have hdirc : ∀ ζ : Circle, dir (ζ : ℂ) = ζ := fun ζ =>
    Circle.ext (hdir _ (Circle.norm_coe ζ))
  let θ : Circle ≃ₜ Circle :=
    { toFun := fun ζ => dir (g ζ)
      invFun := fun ζ => dir (g.symm ζ)
      left_inv := fun ζ => by
        simp only
        rw [hdir _ (hnorm ζ), g.symm_apply_apply, hdirc]
      right_inv := fun ζ => by
        simp only
        rw [hdir _ (hnorm' ζ), g.apply_symm_apply, hdirc]
      continuous_toFun := continuousOn_dir.comp_continuous (by fun_prop) fun ζ => hne _ (hnorm ζ)
      continuous_invFun := continuousOn_dir.comp_continuous (by fun_prop)
        fun ζ => hne _ (hnorm' ζ) }
  have hdeg : Circle.degree (θ : C(Circle, Circle)) = 1 :=
    degree_dir_eq_one (F := fun t z => Ψ t z) hΨ (fun t => (Ψ t).injective) h0 one_pos (ρ := 1)
      (fun ζ => by simpa using hnorm ζ)
      (mem_ball_zero_iff.1 (hball ▸ mem_image_of_mem g (mem_ball_self one_pos))) _
      fun ζ => by simp [θ, hg]
  obtain ⟨G, hG, hGb, hG0, hG1⟩ := Circle.exists_isotopy_id θ hdeg
  -- an annulus about the circle that misses the closed set
  obtain ⟨δ, hδ, hdisj⟩ := hFS.symm.exists_thickenings (isCompact_sphere _ _) hF
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hfar : ∀ z ∈ F, ε ≤ |‖z‖ - 1| := fun z hz => by
    by_contra h
    push Not at h
    have hz0 : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_sub, abs_neg, abs_one] at h
      linarith [min_le_right δ (1 / 2)]
    refine hdisj.le_bot ⟨mem_thickening_iff.2 ⟨dir z, mem_sphere_zero_iff_norm.2
      (Circle.norm_coe _), ?_⟩, self_subset_thickening hδ F hz⟩
    have e : z - dir z = ((‖z‖ - 1 : ℝ) : ℂ) * dir z := by
      conv_lhs => rw [← norm_mul_dir hz0]
      rw [norm_mul_dir hz0]
      push_cast
      rw [sub_mul, one_mul, norm_mul_dir hz0]
    rw [dist_eq_norm, e, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact h.trans_le (min_le_left _ _)
  -- the turn fades away from the circle
  let c : ℝ → ℝ := fun τ => max 0 (min 1 τ)
  have hc : ∀ τ, c τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let u : ℝ → ℝ → I := fun τ r => projIcc 0 1 zero_le_one (1 - c τ * max 0 (1 - |r - 1| / ε))
  have huc : Continuous fun p : ℝ × ℝ => u p.1 p.2 :=
    (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
  have hu1 : ∀ τ r, ε ≤ |r - 1| → u τ r = 1 := fun τ r hr => by
    have : max 0 (1 - |r - 1| / ε) = 0 := max_eq_left (by linarith [(one_le_div hε0).2 hr])
    simp only [u, this, mul_zero, sub_zero]
    exact projIcc_of_right_le _ le_rfl
  let M : ℝ → ℂ → ℂ := fun τ z => (‖z‖ : ℂ) * G (u τ ‖z‖) (dir z)
  have hMn : ∀ τ z, ‖M τ z‖ = ‖z‖ := fun τ z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hMid : ∀ τ z, u τ ‖z‖ = 1 → M τ z = z := fun τ z hz => by
    rcases eq_or_ne z 0 with rfl | h
    · simp [M]
    · simp only [M, hz, hG1]
      exact norm_mul_dir h
  have hMc : Continuous fun p : ℝ × ℂ => M p.1 p.2 := by
    have h2 : (fun p : ℝ × ℂ => M p.1 p.2) = fun p : ℝ × ℂ =>
        if ‖p.2‖ ≤ 1 / 2 then p.2 else M p.1 p.2 := by
      funext p
      split_ifs with h
      · refine hMid p.1 p.2 (hu1 _ _ ?_)
        rw [abs_of_nonpos (by linarith)]
        linarith [min_le_right δ (1 / 2)]
      · rfl
    rw [h2]
    refine continuous_if_le (by fun_prop) continuous_const continuous_snd.continuousOn ?_
      fun p hp => ?_
    · have h0 : ∀ p : ℝ × ℂ, 1 / 2 ≤ ‖p.2‖ → p.2 ∈ ({0}ᶜ : Set ℂ) := fun p hp h => by
        rw [mem_singleton_iff.1 h, norm_zero] at hp
        linarith
      exact (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).continuousOn.mul
        (continuous_subtype_val.comp_continuousOn (hG.comp_continuousOn
          ((huc.comp (continuous_fst.prodMk
            (continuous_norm.comp continuous_snd))).continuousOn.prodMk
              (continuousOn_dir.comp continuousOn_snd h0))))
    · refine (hMid p.1 p.2 (hu1 _ _ ?_)).symm
      rw [hp, abs_of_nonpos (by norm_num)]
      linarith [min_le_right δ (1 / 2)]
  have hMb : ∀ τ, Function.Bijective (M τ) := by
    intro τ
    refine ⟨fun z w h => ?_, fun v => ?_⟩
    · have hn : ‖z‖ = ‖w‖ := by rw [← hMn τ z, ← hMn τ w, h]
      rcases eq_or_ne w 0 with rfl | hw
      · rw [norm_zero] at hn
        exact norm_eq_zero.1 hn
      have hw' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
      simp only [M, hn] at h
      have hd : dir z = dir w := (hGb _).1 (Circle.coe_injective (mul_left_cancel₀ hw' h))
      have hz : z ≠ 0 := fun hz => by
        rw [hz, norm_zero] at hn
        exact hw (norm_eq_zero.1 hn.symm)
      rw [← norm_mul_dir hz, ← norm_mul_dir hw, hd, hn]
    · rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, by simp [M]⟩
      obtain ⟨ζ, hζ⟩ := (hGb (u τ ‖v‖)).2 (dir v)
      have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hn : ‖(‖v‖ : ℂ) * ζ‖ = ‖v‖ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hv'.le]
      refine ⟨(‖v‖ : ℂ) * ζ, ?_⟩
      simp only [M, hn, dir_ofReal_mul hv', hζ]
      exact norm_mul_dir hv
  choose P hP using fun τ => exists_homeomorph_of_bijective (k := M τ)
    (hMc.comp (Continuous.prodMk_right τ)) (hMb τ)
  refine ⟨P, ?_, fun z => ?_, fun τ z hz => ?_, fun τ => ?_, fun z hz => ?_⟩
  · convert hMc using 2 with p
    exact hP p.1 p.2
  · refine (hP 0 z).trans (hMid 0 z ?_)
    have : c 0 = 0 := by simp [c]
    simp only [u, this, zero_mul, sub_zero]
    exact projIcc_of_right_le _ le_rfl
  · exact (hP τ z).trans (hMid τ z (hu1 τ _ (hfar z hz)))
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hP, mem_sphere_zero_iff_norm, hMn]
      exact mem_sphere_zero_iff_norm.1 hw
    · intro hz
      refine ⟨(P τ).symm z, ?_, (P τ).apply_symm_apply z⟩
      rw [mem_sphere_zero_iff_norm, ← hMn τ, ← hP, (P τ).apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 hz
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    have hu0 : u 1 1 = 0 := by simp [u, c]
    rw [hP]
    simp only [M, hz', hu0, hG0]
    show ((1 : ℝ) : ℂ) * (dir (g (dir z)) : ℂ) = g z
    rw [hdir z hz', hdir (g z) (by rw [← hdir z hz']; exact hnorm _), Complex.ofReal_one, one_mul]

/-- **Slides along a Jordan curve.**  The end of an isotopy of the plane that carries a Jordan curve
onto itself turns it like a family of homeomorphisms that keep the curve and fix a given closed set
that misses it. -/
theorem exists_slide_curve {J F : Set ℂ} (hJ : IsJordanCurve J) (hF : IsClosed F)
    (hFJ : Disjoint F J) {Ψ : I → ℂ ≃ₜ ℂ} (hΨ : Continuous fun p : I × ℂ => Ψ p.1 p.2)
    (h0 : ∀ z, Ψ 0 z = z) (h1 : Ψ 1 '' J = J) :
    ∃ P : ℝ → ℂ ≃ₜ ℂ, (Continuous fun p : ℝ × ℂ => P p.1 p.2) ∧ (∀ z, P 0 z = z) ∧
      (∀ τ, ∀ z ∈ F, P τ z = z) ∧ (∀ τ, P τ '' J = J) ∧ EqOn (P 1) (Ψ 1) J := by
  obtain ⟨Θ, hΘ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hJΘ : Θ.symm '' sphere 0 1 = J := by rw [← hΘ, ← image_comp]; simp
  obtain ⟨P, hP, hP0, hfix, hkeep, h⟩ := exists_slide_circle (F := Θ '' F) (Θ.isClosedMap _ hF)
    (hΘ ▸ (disjoint_image_iff Θ.injective).2 hFJ)
    (Ψ := fun t => Θ.symm.trans ((Ψ t).trans Θ))
    (Θ.continuous.comp (hΨ.comp (continuous_fst.prodMk (Θ.symm.continuous.comp continuous_snd))))
    (fun z => by simp [h0]) (by
      show (fun z => Θ (Ψ 1 (Θ.symm z))) '' sphere 0 1 = _
      rw [← image_image Θ, ← image_image (Ψ 1), hJΘ, h1, hΘ])
  refine ⟨fun τ => Θ.trans ((P τ).trans Θ.symm), ?_, fun z => ?_, fun τ z hz => ?_, fun τ => ?_,
    fun z hz => ?_⟩
  · exact Θ.symm.continuous.comp
      (hP.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd)))
  · simp [hP0]
  · simp [hfix τ _ ⟨z, hz, rfl⟩]
  · show (fun z => Θ.symm (P τ (Θ z))) '' J = J
    rw [← image_image Θ.symm, ← image_image (P τ), hΘ, hkeep, hJΘ]
  · show Θ.symm (P 1 (Θ z)) = Ψ 1 z
    rw [h (hΘ ▸ mem_image_of_mem Θ hz)]
    simp

end FoamCat
