/-
Curves of a surface are transverse to a regular fibre after a small push.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Manifold.RegularValue

/-!
# Pushing curves of a surface over a fibre of a map to the circle

Let `e` be a smooth map of a closed surface to the circle with the regular value `1`.  The real part
of `e` has a regular value `r` in `(-1, 1)`, and some affine function on the plane vanishes at two
points of the circle only, `1` and a point with real part `r`.  So its composite `f` with `e` has
the regular value `0`, and there is a flow of the surface that moves `f` at unit speed near its zero
set.  By Sard's theorem for `f` along a curve of the surface, the curve is transverse to the fibre
of `e` after the flow has run for a short time, for almost all times.

## Main results

* `InstantonKnot.exists_flow_transverse`: the flow.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Topology Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A map is critical where a factor of it is. -/
theorem mfderiv_comp_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : S → E} {φ : E → F} {p : S}
    (hφ : Differentiable ℝ φ) (hh : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E) h p)
    (h0 : mfderiv (𝓡 2) 𝓘(ℝ, E) h p = 0) : mfderiv (𝓡 2) 𝓘(ℝ, F) (φ ∘ h) p = 0 := by
  rw [mfderiv_comp p (hφ (h p)).mdifferentiableAt hh, h0]
  exact ContinuousLinearMap.comp_zero _

/-- The real part of a map to the circle is critical only where the map is, or where it is real. -/
theorem mfderiv_eq_zero_of_re {g : S → ℂ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (hn : ∀ p, ‖g p‖ = 1) {p : S} (hp : (g p).im ≠ 0)
    (h : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (g x).re) p = 0) : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g p = 0 := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g p := hg.mdifferentiableAt (by simp)
  have hre := (Complex.reCLM.hasFDerivAt (x := g p)).hasMFDerivAt.comp p hd.hasMFDerivAt
  have hsq := (hasStrictFDerivAt_norm_sq (g p)).hasFDerivAt.hasMFDerivAt.comp p hd.hasMFDerivAt
  rw [show (fun z : ℂ => ‖z‖ ^ 2) ∘ g = fun _ => (1 : ℝ) from funext fun q => by simp [hn]] at hsq
  have key : ∀ w : ℂ, w.re = 0 → (2 • innerSL ℝ (g p)) w = 0 → w = 0 := fun w h1 h2 => by
    rw [smul_apply, innerSL_apply_apply, Complex.inner, Complex.mul_re, h1,
      Complex.conj_im, two_nsmul] at h2
    exact Complex.ext h1 ((mul_eq_zero.1 (by linarith : (g p).im * w.im = 0)).resolve_left hp)
  ext v
  exact key _ (DFunLike.congr_fun (hre.mfderiv.symm.trans h) v)
    (DFunLike.congr_fun (hsq.mfderiv.symm.trans mfderiv_const) v)

variable [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]

/-- **Pushing curves over a regular fibre.**  A regular fibre of a map of a closed surface to the
circle is crossed transversely by each curve after a small push along the surface. -/
theorem exists_flow_transverse {e : S → ℂ} (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hn : ∀ p, ‖e p‖ = 1) (hreg : ∀ p, e p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) :
    ∃ Θ : ℝ → S → S, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ c : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c → ∃ᶠ s in 𝓝 (0 : ℝ), ∀ t, e (Θ s (c t)) = 1 →
        deriv (fun τ => (e (Θ s (c τ))).im) t ≠ 0 := by
  have hint : ∀ x : S, (𝓡 2).IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  -- a second regular value
  obtain ⟨r, hr, hreg'⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero hint
    (Complex.reCLM.contDiff.contMDiff.comp he) (show (-1 : ℝ) < 1 by norm_num)
  set a := √((1 + r) / 2)
  set b := √((1 - r) / 2)
  have ha : a ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith [hr.1])
  have hb : b ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith [hr.2])
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith [hr.2])
  set ζ : ℂ := ⟨a, b⟩ with hζ
  have hζ1 : ‖ζ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  -- a function that vanishes on both fibres
  set g : S → ℂ := fun x => conj ζ * e x with hg
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => conj ζ * z).contMDiff.comp he
  have hgn : ∀ x, ‖g x‖ = 1 := fun x => by rw [norm_mul, Complex.norm_conj, hζ1, hn, one_mul]
  set f : S → ℝ := fun x => (g x).re - a with hf
  have hfs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    (Complex.reCLM.contDiff.sub contDiff_const : ContDiff ℝ ∞ fun z : ℂ => z.re - a).contMDiff.comp
      hgs
  have hf1 : ∀ x, e x = 1 → f x = 0 := fun x hx => by
    simp [hf, hg, hx, hζ]
  have heg : ∀ x, e x = ζ * g x := fun x => by
    rw [hg, ← mul_assoc, Complex.mul_conj', hζ1]
    simp
  have hfe : ∀ x, f x = 0 → (e x = 1 ∨ (e x).re = r) ∧ (g x).im ≠ 0 := fun x hx => by
    have h1 : (g x).re = a := sub_eq_zero.1 hx
    have h2 : (g x).re ^ 2 + (g x).im ^ 2 = 1 := by
      rw [← one_pow 2, ← hgn x, Complex.sq_norm, Complex.normSq_apply]
      ring
    have h3 : (g x).im ^ 2 = b ^ 2 := by
      rw [h1] at h2
      linarith
    refine ⟨?_, fun h0 => by
      rw [h0] at h3
      nlinarith⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · right
      rw [heg, Complex.mul_re, h1, h4]
      linarith [show ζ.re * a - ζ.im * b = a ^ 2 - b ^ 2 by simp only [hζ]; ring]
    · left
      rw [heg]
      refine Complex.ext ?_ ?_
      · rw [Complex.mul_re, h1, h4, Complex.one_re]
        linarith [show ζ.re * a - ζ.im * -b = a ^ 2 + b ^ 2 by simp only [hζ]; ring]
      · rw [Complex.mul_im, h1, h4, Complex.one_im]
        simp only [hζ]
        ring
  have hfreg : ∀ x, f x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0 := fun x hx h0 => by
    obtain ⟨h1, h2⟩ := hfe x hx
    have h3 : (fun x => (g x).re) = (fun y => y + a) ∘ f := funext fun y => by simp [hf]
    have h4 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x = 0 := by
      rw [show e = (fun z => ζ * z) ∘ g from funext heg]
      refine mfderiv_comp_eq_zero (by fun_prop) (hgs.mdifferentiableAt (by simp))
        (mfderiv_eq_zero_of_re hgs hgn h2 ?_)
      rw [h3]
      exact mfderiv_comp_eq_zero (by fun_prop) (hfs.mdifferentiableAt (by simp)) h0
    exact h1.elim (fun h => hreg x h h4) fun h => hreg' x h
      (mfderiv_comp_eq_zero Complex.reCLM.differentiable (he.mdifferentiableAt (by simp)) h4)
  -- the flow that moves this function at unit speed
  obtain ⟨δ, Θ, hδ, -, hΘs, hΘ0, hΘa, hΘ⟩ := Manifold.exists_flows_dual (f := fun _ : Fin 1 => f)
    (fun _ => hfs) one_pos (by
      simp only [forall_const]
      exact (isClosed_le hfs.continuous.abs continuous_const).isCompact) (fun x _ => hint x)
    fun x hx w => by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x
      obtain ⟨v, hv⟩ := L.toLinearMap.surjective
        (fun h => hfreg x (hx 0) (ContinuousLinearMap.coe_injective h)) (w 0)
      exact ⟨v, fun l => hv.trans (congrArg w (Subsingleton.elim 0 l))⟩
  refine ⟨Θ 0, hΘs 0, hΘ0 0, hΘa 0, fun c hc => ?_⟩
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (f ∘ c) := hfs.comp hc
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨q, hq, hqr⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun x : ℝ => BoundarylessManifold.isInteriorPoint) hφ
    (show -min ε δ < min ε δ by linarith [lt_min hε hδ])
  have hqε : |q| < min ε δ := abs_lt.2 hq
  have hqδ := hqε.trans_le (min_le_right _ _)
  refine ⟨-q, hεU ?_, fun t ht hd => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg]
    exact hqε.trans_le (min_le_left _ _)
  have h0 := hf1 _ ht
  have hct : f (c t) = q := by
    have h := hΘ 0 q (Θ 0 (-q) (c t)) (fun _ => by rwa [h0, abs_zero]) (by rwa [h0, zero_add]) 0
    rw [← hΘa, add_neg_cancel, hΘ0, h0, Pi.single_eq_same, zero_add] at h
    exact h
  have hev : (fun τ => f (Θ 0 (-q) (c τ))) =ᶠ[𝓝 t] fun τ => f (c τ) - q := by
    have h1 : ∀ᶠ τ in 𝓝 t, |f (c τ)| < δ :=
      hφ.continuous.abs.continuousAt.eventually_lt_const (by simpa [hct] using hqδ)
    have h2 : ∀ᶠ τ in 𝓝 t, |f (c τ) + -q| < δ :=
      (hφ.continuous.add_const (-q)).abs.continuousAt.eventually_lt_const (by simpa [hct] using hδ)
    filter_upwards [h1, h2] with τ h1 h2
    rw [hΘ 0 (-q) (c τ) (fun _ => h1) h2 0, Pi.single_eq_same, sub_eq_add_neg]
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun τ => e (Θ 0 (-q) (c τ)) :=
    he.comp ((hΘs 0).comp (contMDiff_const.prodMk hc))
  have hu' := (hu.contDiff.differentiable (by simp) t).hasDerivAt
  set w := deriv (fun τ => e (Θ 0 (-q) (c τ))) t
  have hw : w = 0 := by
    refine Complex.ext ?_ ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu').deriv.symm.trans hd)
    have h := hu'.norm_sq.deriv
    simp only [hn, ht, one_pow, deriv_const, Complex.inner, map_one, mul_one] at h
    rw [Complex.zero_re]
    linarith
  have h1 : HasDerivAt (fun τ => f (c τ) - q) 0 t := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu'.const_mul (conj ζ))).sub_const a
    rw [hw, mul_zero, map_zero] at h
    exact h.congr_of_eventuallyEq hev.symm
  have h2 : HasDerivAt (f ∘ c) 0 t := (hasDerivAt_sub_const_iff q).1 h1
  have h3 : fderiv ℝ (f ∘ c) t = 0 := by
    rw [← toSpanSingleton_deriv, h2.deriv, ContinuousLinearMap.toSpanSingleton_zero]
  exact hqr t hct (mfderiv_eq_fderiv.trans h3)

end FurtherProofs.InstantonKnot

end
