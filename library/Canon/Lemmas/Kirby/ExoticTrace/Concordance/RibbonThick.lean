/-
A ribbon disc in radial position is thickened without being moved.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.BlendTube
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RadialDisc
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.ThickDisc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Topology.Separation.Hausdorff

/-!
# Thickened ribbon discs

A tube over a ribbon disc in radial position is blended with the cone over the tube of the knot
near the sphere and with the standard tube of the coordinate plane near the centre.  The core does
not move, so the radius on it is still ribbon away from the centre.

## Main results

* `Kirby.ExoticTrace.exists_ribbonThickDisc`: the thickened disc.
-/

open Set Metric Function Filter Module
open scoped Manifold Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : ℂ → EuclideanSpace ℝ (Fin 4)} {Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- An injective linear map between spaces of dimension four is bijective. -/
theorem bijective_of_injective_four {L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)} (h : Injective L) :
    Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    (by simp [Complex.finrank_real_complex])).1 h⟩

/-- A neighbourhood of a compact core contains a tube of some radius about it. -/
theorem exists_tube_subset {C : Set ℂ} (hC : IsCompact C) {W : Set (ℂ × ℂ)}
    (hW : W ∈ 𝓝ˢ (C ×ˢ {(0 : ℂ)})) : ∃ r > 0, C ×ˢ closedBall (0 : ℂ) r ⊆ W := by
  obtain ⟨u, v, -, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC isCompact_singleton
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hW)
  obtain ⟨r, hr, hrv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0v rfl))
  exact ⟨r, hr, fun q hq => interior_subset (huv ⟨hCu hq.1, hrv hq.2⟩)⟩

/-- A map that is a tube along the disc is one on a neighbourhood of it. -/
theorem exists_discNeighbourhood (hΔ : ContDiff ℝ ∞ Δ)
    (hi : InjOn (fun z => Δ (z, 0)) (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ (z, 0)))
    (hin : ∀ z, ‖z‖ < 1 → ‖Δ (z, 0)‖ < 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hrim : ∀ z b, |‖z‖ - 1| ≤ ε₀ → ‖b‖ ≤ ε₀ → ‖Δ (z, b)‖ = ‖z‖) :
    ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ InjOn Δ (closedBall 0 1 ×ˢ closedBall 0 ε) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε, Bijective (fderiv ℝ Δ q)) ∧
      ∀ z b, ‖z‖ < 1 → ‖b‖ ≤ ε → ‖Δ (z, b)‖ < 1 := by
  have hcore : IsCompact (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}) :=
    (isCompact_closedBall _ _).prod isCompact_singleton
  have hW1 : {q | Injective (fderiv ℝ Δ q)} ∈ 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}) :=
    (ContinuousLinearMap.isOpen_injective.preimage (hΔ.continuous_fderiv (by simp))).mem_nhdsSet.2
      (by rintro ⟨z, b⟩ ⟨hz, rfl : b = 0⟩; exact (hd z hz).1)
  obtain ⟨W2, hW2, hW2i⟩ := InjOn.exists_mem_nhdsSet (f := Δ)
    (s := closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)})
    (fun q hq p hp e => by
      obtain ⟨z, b⟩ := q
      obtain ⟨w, b'⟩ := p
      obtain rfl : b = 0 := hq.2
      obtain rfl : b' = 0 := hp.2
      exact Prod.ext (hi hq.1 hp.1 e) rfl)
    hcore (fun q _ => hΔ.continuous.continuousAt) (fun q hq => by
      obtain ⟨z, b⟩ := q
      obtain rfl : b = 0 := hq.2
      let A := (LinearEquiv.ofBijective
        (fderiv ℝ Δ (z, 0) : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        (hd z hq.1)).toContinuousLinearEquiv
      have hs : HasStrictFDerivAt Δ (A : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (z, 0) :=
        hΔ.contDiffAt.hasStrictFDerivAt' (((hΔ.differentiable (by simp) _).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)) (by simp)
      exact ⟨_, (hs.toOpenPartialHomeomorph Δ).open_source.mem_nhds
        hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph Δ).injOn⟩)
  obtain ⟨r, hr, hsub⟩ := exists_tube_subset (isCompact_closedBall _ _) (inter_mem hW1 hW2)
  set ρ := max 0 (1 - ε₀) with hρ
  have hρ1 : ρ < 1 := max_lt one_pos (by linarith)
  obtain ⟨s, hs, hsub'⟩ := exists_tube_subset (isCompact_closedBall (0 : ℂ) ρ)
    (W := {q | ‖Δ q‖ < 1}) ((isOpen_lt hΔ.continuous.norm continuous_const).mem_nhdsSet.2
      (by
        rintro ⟨z, b⟩ ⟨hz, rfl : b = 0⟩
        exact hin z ((mem_closedBall_zero_iff.1 hz).trans_lt hρ1)))
  set ε := min ε₀ (min r s)
  have hrε := prod_mono_right (s := closedBall (0 : ℂ) 1) (closedBall_subset_closedBall
    (x := (0 : ℂ)) ((min_le_right ε₀ (min r s)).trans (min_le_left r s)))
  refine ⟨ε, lt_min hε₀ (lt_min hr hs), min_le_left _ _,
    hW2i.mono fun q hq => (hsub (hrε hq)).2,
    fun q hq => bijective_of_injective_four (hsub (hrε hq)).1, fun z b hz hb => ?_⟩
  rcases le_or_gt ‖z‖ ρ with h | h
  · exact hsub' (show (z, b) ∈ closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) s from
      ⟨mem_closedBall_zero_iff.2 h, mem_closedBall_zero_iff.2
        (hb.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩)
  · rwa [hrim z b (by rw [abs_of_nonpos (by linarith)]; linarith [le_max_right 0 (1 - ε₀)])
      (hb.trans (min_le_left _ _))]

/-- The cone over the tube restricts to the cone over the knot. -/
theorem radialTube_zero_eq (T : Knot.Tube K) {z : ℂ} (hz : z ≠ 0)
    (hK : ∀ θ : ℝ, D (Complex.exp (θ * Complex.I)) = K 0 θ)
    (hcone : D z = ‖z‖ • D (‖z‖⁻¹ • z)) : radialTube T (z, 0) = D z := by
  have e : ‖z‖⁻¹ • z = Complex.exp (Complex.arg z * Complex.I) := by
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), Complex.ofReal_one, one_mul]
  rw [hcone, e, hK]
  simp only [radialTube, T.core 0]

/-- **The tube is made the cone near the sphere.** -/
theorem exists_rimTube (T : Knot.Tube K) (hΔ : ContDiff ℝ ∞ Δ) (hΔD : ∀ z, Δ (z, 0) = D z)
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ (z, 0)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hΔT : ∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ δ → Δ ((Circle.exp θ : ℂ), w) = T 0 (θ, w))
    (hK : ∀ θ : ℝ, D (Complex.exp (θ * Complex.I)) = K 0 θ)
    (hcone : ∀ z, |‖z‖ - 1| ≤ ε → D z = ‖z‖ • D (‖z‖⁻¹ • z)) :
    ∃ (Δ' : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (η : ℝ), 0 < η ∧ η < 1 ∧ ContDiff ℝ ∞ Δ' ∧
      (∀ z, Δ' (z, 0) = D z) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ' (z, 0))) ∧
      ∀ z b, |‖z‖ - 1| ≤ η → Δ' (z, b) = radialTube T (z, b) := by
  have hne : ∀ {z : ℂ} {c : ℝ}, c < 1 → |‖z‖ - 1| ≤ c → z ≠ 0 := fun hc hz h => by
    rw [h, norm_zero] at hz
    norm_num at hz
    linarith
  set ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hagree : ∀ z : ℂ, |‖z‖ - 1| ≤ ε' → radialTube T (z, 0) = Δ (z, 0) := fun z hz => by
    rw [hΔD]
    exact radialTube_zero_eq T (hne hε'1 hz) hK (hcone z (hz.trans (min_le_left _ _)))
  have hRc : ∀ z ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ ∞ (radialTube T) (z, 0) := fun z hz =>
    contDiffAt_radialTube T (q := (z, 0)) (ne_of_mem_sphere hz one_ne_zero)
  have heq : ∀ z ∈ sphere (0 : ℂ) 1,
      fderiv ℝ (radialTube T) (z, 0) = fderiv ℝ Δ (z, 0) := fun z hz => by
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hR' := ((hRc z hz).differentiableAt (by simp)).hasFDerivAt
    have hΔ' := (hΔ.differentiable (by simp) (z, 0)).hasFDerivAt
    have h1 : HasFDerivAt (fun y : ℂ => Δ (y, 0))
        ((fderiv ℝ (radialTube T) (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z := by
      refine (hR'.comp (f := fun y : ℂ => (y, (0 : ℂ))) z
        (hasFDerivAt_prodMk_left z 0)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (show |‖z‖ - 1| < ε' by simpa [hz1] using hε')] with y hy
      exact (hagree y hy.le).symm
    have h2 : HasFDerivAt (fun b : ℂ => Δ (z, b))
        ((fderiv ℝ (radialTube T) (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 := by
      refine (hR'.comp (f := fun b : ℂ => (z, b)) 0
        (hasFDerivAt_prodMk_right z 0)).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hδ] with b hb
      have hc : (Circle.exp (Complex.arg z) : ℂ) = z := by
        rw [Circle.coe_exp]
        simpa [hz1] using Complex.norm_mul_exp_arg_mul_I z
      have h := hΔT (Complex.arg z) b (mem_closedBall_zero_iff.1 hb)
      rw [hc] at h
      rw [h, comp_apply, radialTube, hz1, one_smul]
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := DFunLike.congr_fun
      (h1.unique (hΔ'.comp (f := fun y : ℂ => (y, (0 : ℂ))) z (hasFDerivAt_prodMk_left z 0))) v.1
    have e2 := DFunLike.congr_fun
      (h2.unique (hΔ'.comp (f := fun b : ℂ => (z, b)) 0 (hasFDerivAt_prodMk_right z 0))) v.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at e1 e2
    rw [show v = (v.1, 0) + (0, v.2) by simp, map_add, map_add, e1, e2]
  obtain ⟨r, hr, hinj⟩ := exists_radius_forall_injective (F := fun z => fderiv ℝ Δ (z, 0))
    (G := fun z => fderiv ℝ (radialTube T) (z, 0)) (isCompact_sphere (0 : ℂ) 1)
    (fun z _ => ((hΔ.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).continuousAt)
    (fun z hz => ContinuousAt.comp (f := fun y : ℂ => (y, (0 : ℂ)))
      ((hRc z hz).fderiv_right (m := 0) (by simp)).continuousAt
      (continuous_id.prodMk continuous_const).continuousAt)
    fun z hz t _ => by simpa [heq z hz] using (hd z (sphere_subset_closedBall hz)).1
  set ρ := min r ε'
  have hρ : 0 < ρ := lt_min hr hε'
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt hε'1
  set a := ρ ^ 2 with hadef
  have ha : 0 < a := by positivity
  set χ := fun z : ℂ => nearCentre a ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) with hχdef
  have hχs : ContDiff ℝ ∞ χ := (contDiff_nearCentre a).comp
    (Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const))
  have hfar : ∀ z : ℂ, a ≤ (‖z‖ ^ 2 - 1) ^ 2 → χ z = 0 := fun z hz =>
    nearCentre_eq_zero ha (by rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs])
  have hclose : ∀ z : ℂ, χ z ≠ 0 → |‖z‖ - 1| < ρ := fun z hz => by
    by_contra h
    refine hz (hfar z ?_)
    rw [hadef, show (‖z‖ ^ 2 - 1) ^ 2 = (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 by
      rw [mul_pow, sq_abs, ← mul_pow]; ring]
    gcongr
    nlinarith [norm_nonneg z, abs_nonneg (‖z‖ - 1)]
  have hone : ∀ z : ℂ, |‖z‖ - 1| ≤ ρ / 5 → χ z = 1 := fun z hz => by
    refine nearCentre_eq_one ha ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hadef,
      show (‖z‖ ^ 2 - 1) ^ 2 = (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 by
        rw [mul_pow, sq_abs, ← mul_pow]; ring]
    calc (|‖z‖ - 1| * (‖z‖ + 1)) ^ 2 ≤ (ρ / 5 * 3) ^ 2 := by
          gcongr
          linarith [(abs_le.1 hz).2]
      _ ≤ ρ ^ 2 / 2 := by nlinarith
  have hs : ContDiff ℝ ∞ (blend χ Δ (radialTube T)) := by
    refine contDiff_blend hΔ hχs fun q => ?_
    rcases eq_or_ne q.1 0 with h | h
    · left
      have hc : ContinuousAt (fun z : ℂ => (‖z‖ ^ 2 - 1) ^ 2) q.1 := by fun_prop
      filter_upwards [continuousAt_const.eventually_lt hc
        (show a < (‖q.1‖ ^ 2 - 1) ^ 2 by rw [h, hadef, norm_zero]; nlinarith)] with z hz
      exact hfar z (le_of_lt hz)
    · exact Or.inr (contDiffAt_radialTube T h)
  refine ⟨blend χ Δ (radialTube T), ρ / 5, by positivity, by linarith, hs, fun z => ?_,
    fun z hz => bijective_of_injective_four ?_,
    fun z b hz => blend_of_eq_one (q := (z, b)) (hone z hz)⟩
  · rw [blend_of_eq (q := (z, (0 : ℂ)))
      (fun h => hagree z ((hclose z h).le.trans (min_le_right _ _))), hΔD]
  · by_cases hev : χ =ᶠ[𝓝 z] 0
    · rw [EventuallyEq.fderiv_eq (f := Δ) ((continuousAt_fst (p := (z, (0 : ℂ)))).eventually hev
        |>.mono fun p hp => blend_of_eq_zero hp)]
      exact (hd z hz).1
    obtain ⟨hzρ, hz0⟩ : |‖z‖ - 1| ≤ ρ ∧ z ≠ 0 := by
      have h : |‖z‖ - 1| ≤ ρ := le_of_not_gt fun h => hev (by
        filter_upwards [continuousAt_const.eventually_lt
          ((continuous_norm.sub continuous_const).abs.continuousAt (x := z)) h] with y hy
        by_contra hy'
        exact hy.not_gt (hclose y hy'))
      exact ⟨h, hne hρ1 h⟩
    rw [fderiv_blend (hΔ.differentiable (by simp) _)
      ((contDiffAt_radialTube T (q := (z, 0)) hz0).differentiableAt (by simp))
      (hχs.differentiable (by simp) _) (hagree z (hzρ.trans (min_le_right _ _)))]
    refine hinj z (‖z‖⁻¹ • z) ?_ ?_ (χ z)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
    · rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      exact hzρ.trans (min_le_left _ _)

end Kirby.ExoticTrace

end
