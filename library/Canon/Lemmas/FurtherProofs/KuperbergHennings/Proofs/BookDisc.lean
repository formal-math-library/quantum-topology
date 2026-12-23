/-
The discs of the open book with trivial monodromy are smooth.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PoleChart
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunCircles

/-!
# The discs over the slits are smooth

The disc over a slit of the page is given by an equation for the first coordinate, and this
coordinate is not critical on the surface along the circle over the slit.

## Main results

* `FurtherProofs.KuperbergHennings.isNeatAt_slit`: the disc is smooth and transverse to the
  surface.
-/

open Set Filter Kuperberg.IsPresentedFraming Manifold.SpunDomain
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- Through a point of a spun domain there is a smooth curve along which the first coordinate is not
critical, unless the point lies over a boundary point of the page with a vertical tangent; if the
point lies on the surface, so does the curve. -/
theorem exists_curve_apply_zero {f : Plane → ℝ} (h : IsDefining f) {y : h.Carrier}
    (hy : (h.val y).2 = 0 → fderiv ℝ f (h.val y).1 (EuclideanSpace.single 1 1) ≠ 0) :
    ∃ c : ℝ → h.Carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c ∧ c 0 = y ∧
      (height h y = 0 → ∀ t, height h (c t) = 0) ∧ deriv (fun t => (h.val (c t)).1 0) 0 ≠ 0 := by
  set q := h.val y with hq
  set a := fderiv ℝ f q.1 (EuclideanSpace.single 1 1) with ha
  let e : Ambient := (EuclideanSpace.single 0 1, 0)
  let w : Ambient := (a • EuclideanSpace.single 1 1, q.2)
  let Φ : ℝ × ℝ → ℝ := fun x => spinFun f (q + x.1 • e + x.2 • w)
  have hΦ : ContDiff ℝ ∞ Φ := h.contDiff_spinFun.comp
    ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const))
  have h0 : Φ (0, 0) = 0 := by
    simp only [Φ, zero_smul, add_zero]
    exact h.spinFun_val y
  have hd : deriv (fun r => Φ (0, r)) 0 ≠ 0 := by
    have h1 : HasDerivAt (fun r : ℝ => q + (0 : ℝ) • e + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (q + (0 : ℝ) • e)
    have h2 : HasFDerivAt (spinFun f) (fderiv ℝ (spinFun f) q) (q + (0 : ℝ) • e + (0 : ℝ) • w) := by
      simpa using (h.contDiff_spinFun.differentiable (by simp) q).hasFDerivAt
    have h3 : HasDerivAt (fun r => Φ (0, r)) (fderiv ℝ (spinFun f) q w) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => q + (0 : ℝ) • e + r • w) 0 h2 h1
    rw [h3.deriv, h.fderiv_spinFun_apply, map_smul, smul_eq_mul, ← ha, real_inner_self_eq_norm_sq,
      ← sq]
    by_cases hq2 : q.2 = 0
    · have := hy hq2
      positivity
    · positivity
  obtain ⟨ψ, ε, δ, hε, -, -, hψ, hψ0, hsol⟩ :=
    ParametricMorse.exists_contDiff_implicit hΦ h0 hd one_pos
  let s : ℝ → ℝ := fun t => ε / 2 * Real.sin t
  have hs : ContDiff ℝ ∞ s := contDiff_const.mul Real.contDiff_sin
  let k : ℝ → Ambient := fun t => q + s t • e + ψ (s t) • w
  have hk : ∀ t, spinFun f (k t) = 0 := fun t => by
    refine (hsol (s t) ?_).2.1
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hε)]
    nlinarith [Real.abs_sin_le_one t]
  have hs0 : s 0 = 0 := by simp [s]
  refine ⟨fun t => h.point (k t) (hk t), h.contMDiff_of_comp_val ?_, h.val_injective ?_,
    fun hy0 t => ?_, ?_⟩
  · exact ((contDiff_const.add (hs.smul contDiff_const)).add
      ((hψ.comp hs).smul contDiff_const)).contMDiff
  · change q + s 0 • e + ψ (s 0) • w = q
    rw [hs0, hψ0, zero_smul, zero_smul, add_zero, add_zero]
  · change q.2 1 + s t * (0 : ℝ) + ψ (s t) * q.2 1 = 0
    have : q.2 1 = 0 := hy0
    rw [this, mul_zero, mul_zero, add_zero, add_zero]
  · have e1 : (fun t => (h.val (h.point (k t) (hk t))).1 0) = fun t => q.1 0 + s t := by
      funext t
      change q.1 0 + s t * (EuclideanSpace.single 0 1 : Plane) 0 +
        ψ (s t) * (a * (EuclideanSpace.single 1 1 : Plane) 0) = _
      simp
    have h1 : HasDerivAt (fun t => q.1 0 + s t) (ε / 2 * Real.cos 0) 0 :=
      ((Real.hasDerivAt_sin 0).const_mul _).const_add _
    rw [e1, h1.deriv, Real.cos_zero, mul_one]
    exact (half_pos hε).ne'

variable {n : ℕ} {σ : ℤˣ} {k : Fin n}

/-- At the ends of a slit the boundary of the page has no vertical tangent. -/
theorem fderiv_single_one_ne_zero {p : Plane} (hp : p ∈ pageSlit σ k)
    (h0 : discFun n (toPlane.symm p) = 0) :
    fderiv ℝ (fun p => discFun n (toPlane.symm p)) p (EuclideanSpace.single 1 1) ≠ 0 := by
  have hσ : ((σ : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  obtain ⟨a, b, ha, hab⟩ := eventually_discFun_line hp.2.1
    ((discFun_of_apply_eq σ hp.1).symm.trans h0)
  have hl : HasDerivAt (fun r : ℝ => p + r • (EuclideanSpace.single 1 1 : Plane))
      (EuclideanSpace.single 1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 1 1 : Plane)).const_add p
  have h1 : HasDerivAt (fun r : ℝ => discFun n (toPlane.symm (p + r • EuclideanSpace.single 1 1)))
      (fderiv ℝ (fun p => discFun n (toPlane.symm p)) p (EuclideanSpace.single 1 1)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := fun p => discFun n (toPlane.symm p)) (0 : ℝ) ?_ hl
    rw [zero_smul, add_zero]
    exact ((isDefining_discFun n).contDiff.differentiable (by simp) p).hasFDerivAt
  have hc : Continuous fun r : ℝ => (σ : ℤ) * (p 1 + r) := by fun_prop
  have h2 : (fun r : ℝ => discFun n (toPlane.symm (p + r • EuclideanSpace.single 1 1))) =ᶠ[𝓝 0]
      fun r => a * (p 1 + r) ^ 2 + b := by
    filter_upwards [(hc.tendsto 0).eventually (by simpa using hab)] with r hr
    have h3 : (p + r • (EuclideanSpace.single 1 1 : Plane)) 0 = holeCentre n k := by
      simpa using hp.1
    rw [discFun_of_apply_eq σ h3]
    have h4 : (p + r • (EuclideanSpace.single 1 1 : Plane)) 1 = p 1 + r := by simp
    rw [h4, hr, mul_pow, hσ, one_mul]
  have h5 : HasDerivAt (fun r => a * (p 1 + r) ^ 2 + b) (a * (2 * p 1)) 0 :=
    (((((hasDerivAt_id (0 : ℝ)).const_add (p 1)).pow 2).const_mul a).add_const b).congr_deriv
      (by simp)
  have hp1 : p 1 ≠ 0 := fun h => by
    have := hp.2.1
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  rw [h1.unique (h5.congr_of_eventuallyEq h2)]
  exact mul_ne_zero ha (mul_ne_zero two_ne_zero hp1)

/-- **The disc over a slit is smooth** and transverse to the surface. -/
theorem isNeatAt_slit {y : (isDefining_discFun n).Carrier}
    (hy : ((isDefining_discFun n).val y).1 ∈ pageSlit σ k) (hy0 : 0 ≤ height _ y) :
    IsNeatAt (𝓡 3) {x | 0 ≤ height (isDefining_discFun n) x}
      {x | height (isDefining_discFun n) x ≤ 0}
      {x | ((isDefining_discFun n).val x).1 ∈ pageSlit σ k ∧ 0 ≤ height _ x} y := by
  obtain ⟨c, hc, hc0, hcs, hcd⟩ := exists_curve_apply_zero (isDefining_discFun n) (y := y) fun h2 =>
    fderiv_single_one_ne_zero hy (by
      simpa [spinFun, h2] using (isDefining_discFun n).spinFun_val y)
  let π : Ambient →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let f : (isDefining_discFun n).Carrier → ℝ := fun x =>
    ((isDefining_discFun n).val x).1 0 - holeCentre n k
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    (π.contMDiff.comp (isDefining_discFun n).contMDiff_val).sub contMDiff_const
  have hfc : deriv (f ∘ c) 0 ≠ 0 := by
    rwa [show f ∘ c = fun t => ((isDefining_discFun n).val (c t)).1 0 - holeCentre n k from rfl,
      deriv_sub_const]
  refine ⟨f, hf.contMDiffAt, fun h0 => hfc ?_, ?_, fun hs => ⟨c, hc, fun t => ?_, hc0, hfc⟩⟩
  · have h1 := mfderiv_comp (0 : ℝ) (hf.mdifferentiableAt (x := c 0) (by simp))
      (hc.mdifferentiableAt (x := 0) (by simp))
    rw [hc0, h0, mfderiv_eq_fderiv] at h1
    rw [← fderiv_apply_one_eq_deriv, h1]
    rfl
  · have hc1 : Continuous fun x => (σ : ℤ) * ((isDefining_discFun n).val x).1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_fst.comp (isDefining_discFun n).isEmbedding_val.continuous))
    filter_upwards [hc1.continuousAt.eventually (Ioi_mem_nhds hy.2.1)] with x hx hxB
    refine ⟨fun h => sub_eq_zero.2 h.1.1, fun h => ⟨⟨sub_eq_zero.1 h, hx, ?_⟩, hxB⟩⟩
    have h1 := (isDefining_discFun n).spinFun_val x
    rw [spinFun] at h1
    linarith [sq_nonneg ‖((isDefining_discFun n).val x).2‖]
  · have := hcs (le_antisymm hs hy0) t
    exact ⟨this.ge, this.le⟩

end FurtherProofs.KuperbergHennings

end
