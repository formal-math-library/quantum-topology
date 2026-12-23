/-
Moves of an axis and the link of a loop of configurations.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.AxisJoin
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.Conic
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.EllipseStrand

/-!
# Moves of an axis with strands

The axes used to carry the ellipse to the vertical axis are curves of `ℝ³` or conics.  A family
of such axes and of loops of configurations that never meet gives isotopic links of the sphere.

## Main definitions and results

* `FloerLinks.GrigsbyNi.IsLoopJoin`: an axis with the link of a loop of configurations.
* `FloerLinks.GrigsbyNi.exists_loopJoin_move`: the isotopy of a family.
* `FloerLinks.GrigsbyNi.isAxis_stereoInv`, `isAxis_conic`, `isAxis_ellipse`: the axes.
* `FloerLinks.GrigsbyNi.conic_eq_stereoInv_ellipse`, `conic_zero_eq_axisCurve`: the two ends.
-/

noncomputable section

open Braid Braid.ClosedBraid Knot Metric Real
open scoped ContDiff Manifold

namespace FloerLinks.GrigsbyNi

variable {m l : ℕ}

/-- The link `J` of the sphere is made of the axis `A` and the closed curves of the loop `r`, `z`
through the base slots `f`. -/
def IsLoopJoin (A : ℝ → EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin m))
    (r z : Fin m → ℝ → ℝ) (f : Fin l → Fin m)
    (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)) : Prop :=
  ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, IsJoin A L J ∧
    ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod σ (f c) * t),
      z (f c) (Function.minimalPeriod σ (f c) * t)) (Function.minimalPeriod σ (f c) * t)

/-- A smooth embedded closed curve of `ℝ³` gives an axis. -/
theorem isAxis_stereoInv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * π)) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π)) :
    IsAxis fun t => (stereoInv (γ t) : EuclideanSpace ℝ (Fin 4)) where
  smooth := contDiff_coe_stereoInv.comp hγ
  norm_eq t := by simp
  periodic t := by simp [hper t]
  deriv_ne t h := by
    have hc := ((contDiff_coe_stereoInv.differentiable (by simp)) (γ t)).hasFDerivAt
      |>.comp_hasDerivAt t ((hγ.differentiable (by simp)) t).hasDerivAt
    have h0 : deriv (fun t => (stereoInv (γ t) : EuclideanSpace ℝ (Fin 4))) t = _ := hc.deriv
    rw [h] at h0
    exact hd t (fderiv_coe_stereoInv_injective _ (h0.symm.trans (map_zero _).symm))
  eq_imp s t h := hinj s t (stereoInv_injective (Subtype.ext h))

/-- A conic is an axis. -/
theorem isAxis_conic {x₀ z₀ R lam α β : ℝ} (h : IsConicParam R lam α β) :
    IsAxis (conic x₀ z₀ R lam α β) where
  smooth := contDiff_conic contDiff_const contDiff_const contDiff_const contDiff_const
    contDiff_const contDiff_const contDiff_id fun _ => h
  norm_eq _ := norm_conic h
  periodic := periodic_conic
  deriv_ne := deriv_conic_ne_zero h
  eq_imp _ _ := conic_eq_imp h

/-- The line through `(a, 0, 0)` for `a = 0` is the vertical axis. -/
theorem conic_zero_eq_axisCurve (t : ℝ) : conic 0 0 (1 / 2) 0 0 1 t = axisCurve t := by
  have hw : conicE 0 0 (1 / 2) 0 0 1 t + conicDenom 0 t = 1 := by
    simp [conicE, conicDenom, conicX, conicZ, conicN]
    ring
  rw [conic, hw, inv_one, one_smul, axisCurve]
  ext i
  fin_cases i <;> simp [conicE, conicDenom, conicX, conicZ, conicN]
  ring

/-- The vertical axis is an axis. -/
theorem isAxis_axisCurve : IsAxis axisCurve := by
  have h : (axisCurve : ℝ → EuclideanSpace ℝ (Fin 4)) = conic 0 0 (1 / 2) 0 0 1 :=
    funext fun t => (conic_zero_eq_axisCurve t).symm
  rw [h]
  exact isAxis_conic ⟨by norm_num, by norm_num, Or.inl rfl⟩

/-- The round circle that the ellipses open up to. -/
theorem conic_eq_stereoInv_ellipse (m : ℕ) (t : ℝ) :
    conic 0 1 ((m : ℝ) + 1) 1 1 0 t =
      (stereoInv (ellipseCurve m 1 0 (t + π)) : EuclideanSpace ℝ (Fin 4)) := by
  have hd : conicDenom 1 t = 1 := by simp only [conicDenom]; ring
  have hN : ellipseNorm 1 (t + π) = 1 := by simp [ellipseNorm]
  have hp : ellipseCurve m 1 0 (t + π) =
      !₂[-(((m : ℝ) + 1) * cos t), 0, (m : ℝ) + 2 + ((m : ℝ) + 1) * sin t] := by
    ext i
    fin_cases i <;> simp [ellipseCurve, hN, cos_add_pi, sin_add_pi]
  have hsq : ‖ellipseCurve m 1 0 (t + π)‖ ^ 2 = conicE 0 1 ((m : ℝ) + 1) 1 1 0 t := by
    rw [norm_sq_eq_sum_three, hp]
    simp [conicE, conicX, conicZ, conicN, hd]
    linear_combination ((m : ℝ) + 1) ^ 2 * sin_sq_add_cos_sq t
  rw [stereoInv_apply, hsq, hp, conic, hd]
  ext i
  fin_cases i <;> simp [conicX, conicZ] <;> ring

/-- The ellipses are embedded closed curves. -/
theorem isAxis_ellipse {e η φ : ℝ} (he : e ≠ 0) :
    IsAxis fun t => (stereoInv (ellipseCurve m e η (t + φ)) : EuclideanSpace ℝ (Fin 4)) := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hq : ∀ t, ellipseNorm e t ≠ 0 := fun t => (ellipseNorm_pos he).ne'
  have hN : ContDiff ℝ ∞ (ellipseNorm e) :=
    contDiff_ellipseNorm contDiff_const contDiff_id fun _ => he
  have hu : ContDiff ℝ ∞ fun t => e * cos t / ellipseNorm e t :=
    (contDiff_const.mul contDiff_cos).div hN hq
  have hv : ContDiff ℝ ∞ fun t => sin t / ellipseNorm e t := contDiff_sin.div hN hq
  have hE : ContDiff ℝ ∞ (ellipseCurve m e η) := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [ellipseCurve] <;> fun_prop
  refine isAxis_stereoInv (hE.comp (contDiff_id.add contDiff_const)) (fun t => ?_) (fun t h => ?_)
    fun s t h => ?_
  · simp [ellipseCurve, ellipseNorm, add_right_comm t (2 * π)]
  · set x := t + φ with hx
    have hE' : HasDerivAt (ellipseCurve m e η) 0 x := by
      rw [← h]
      simpa [deriv_comp_add_const, hx] using ((hE.differentiable (by simp)) x).hasDerivAt
    have hc := fun i =>
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt x hE'
    have hu0 : deriv (fun t => e * cos t / ellipseNorm e t) x = 0 := by
      have h0 := (((hu.differentiable (by simp)) x).hasDerivAt.const_mul ((m : ℝ) + 1)).unique
        ((hc 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [ellipseCurve]))
      simpa [hm] using h0
    have hv0 : deriv (fun t => sin t / ellipseNorm e t) x = 0 := by
      have h0 := ((((hv.differentiable (by simp)) x).hasDerivAt.const_mul ((m : ℝ) + 1)).const_sub
        ((m : ℝ) + 2)).unique
        ((hc 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [ellipseCurve]))
      simpa [hm] using h0
    set N := ellipseNorm e x with hNdef
    set N' := deriv (ellipseNorm e) x with hN'
    have hN2 := ((hN.differentiable (by simp)) x).hasDerivAt
    have hcu := ((hu.differentiable (by simp)) x).hasDerivAt
    have hcv := ((hv.differentiable (by simp)) x).hasDerivAt
    rw [hu0] at hcu
    rw [hv0] at hcv
    have e1 := ((hasDerivAt_cos x).const_mul e).unique
      ((hcu.mul hN2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp [div_mul_cancel₀ _ (hq t)]))
    have e2 := (hasDerivAt_sin x).unique
      ((hcv.mul hN2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp [div_mul_cancel₀ _ (hq t)]))
    rw [← hNdef, ← hN', zero_mul, zero_add] at e1 e2
    have hN0 : N ≠ 0 := hq x
    rw [div_mul_eq_mul_div, eq_div_iff hN0] at e1 e2
    have k1 : -sin x * N = cos x * N' := mul_left_cancel₀ he (by linarith)
    have k2 : cos x * N = sin x * N' := e2
    have : N * (sin x ^ 2 + cos x ^ 2) = 0 := by
      linear_combination -sin x * k1 + cos x * k2
    rw [sin_sq_add_cos_sq, mul_one] at this
    exact hN0 this
  · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp only [ellipseCurve, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    set x := s + φ with hx
    set y := t + φ with hy
    set k := ellipseNorm e x / ellipseNorm e y with hk
    have hk0 : 0 < k := div_pos (ellipseNorm_pos he) (ellipseNorm_pos he)
    have hc : cos x = k * cos y := by
      have := mul_left_cancel₀ hm h0
      rw [div_eq_iff (hq x)] at this
      exact mul_left_cancel₀ he (by rw [this, hk]; ring)
    have hs : sin x = k * sin y := by
      have := mul_left_cancel₀ hm (sub_right_injective h2)
      rw [div_eq_iff (hq x)] at this
      rw [this, hk]; ring
    have hk1 : k = 1 := by
      have h1 := sin_sq_add_cos_sq x
      rw [hc, hs] at h1
      have : k ^ 2 = 1 := by linear_combination h1 - k ^ 2 * sin_sq_add_cos_sq y
      exact (sq_eq_one_iff.1 this).resolve_right (by linarith)
    rw [hk1, one_mul] at hc hs
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨j, by simp only [hx, hy] at hj; linarith⟩

/-- **A family of axes and of loops of configurations that never meet.** -/
theorem exists_loopJoin_move {σ : Equiv.Perm (Fin m)} {f : Fin l → Fin m}
    (hf : ∀ k, ∃! c, σ.SameCycle (f c) k) (A : ℝ → ℝ → EuclideanSpace ℝ (Fin 4))
    (R Z : ℝ → Fin m → ℝ → ℝ) (hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 p.2)
    (hR : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 k p.2)
    (hZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 k p.2)
    (hAx : ∀ u, IsAxis (A u)) (hloop : ∀ u, IsConfLoop σ (R u) (Z u))
    (hsep : ∀ u k θ t,
      (stereoInv (cyl (R u k θ, Z u k θ) θ) : EuclideanSpace ℝ (Fin 4)) ≠ A u t)
    {A₀ A₁ : ℝ → EuclideanSpace ℝ (Fin 4)} {r₀ z₀ r₁ z₁ : Fin m → ℝ → ℝ}
    (hA0 : A 0 = A₀) (hA1 : A 1 = A₁) (hR0 : R 0 = r₀) (hR1 : R 1 = r₁) (hZ0 : Z 0 = z₀)
    (hZ1 : Z 1 = z₁) {J₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
    (h₀ : IsLoopJoin A₀ σ r₀ z₀ f J₀) :
    ∃ J₁, IsLoopJoin A₁ σ r₁ z₁ f J₁ ∧ J₀.IsotopicB J₁ := by
  subst hA0 hA1 hR0 hR1 hZ0 hZ1
  obtain ⟨L₀, hJ₀, hL₀⟩ := h₀
  set P : ℝ → Fin m → ℝ → ℝ × ℝ := fun u k θ => (R u k θ, Z u k θ) with hP
  have hPc : ∀ u k, ContDiff ℝ ∞ (P u k) := fun u k =>
    ((hR k).prodMk (hZ k)).comp (contDiff_const.prodMk contDiff_id)
  have hshift : ∀ u k θ, P u k (θ + 2 * π) = P u (σ k) θ := fun u k θ =>
    Prod.ext ((hloop u).shift_r k θ) ((hloop u).shift_z k θ)
  have hinj : ∀ u θ, Function.Injective fun k => P u k θ := fun u θ k k' h =>
    (hloop u).inj θ k k' (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨L, hL⟩ : ∃ L : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, ∀ u c t, L u c t =
      cyl (P u (f c) (Function.minimalPeriod σ (f c) * t))
        (Function.minimalPeriod σ (f c) * t) :=
    ⟨fun u => strandLink σ (P u) f hf (hPc u) (hshift u) (hinj u) (hloop u).pos,
      fun u c t => rfl⟩
  have hsep' : ∀ u c s t, (stereoInv (L u c s) : EuclideanSpace ℝ (Fin 4)) ≠ A u t :=
    fun u c s t => hL u c s ▸ hsep u (f c) _ t
  obtain ⟨J₁, hJ₁⟩ := exists_isJoin (hAx 1) (L 1) (hsep' 1)
  refine ⟨J₁, ⟨L 1, hJ₁, hL 1⟩,
    isotopicB_of_joinFamily A (fun u c => L u c) hA (fun c => ?_) (fun u _ => hAx u)
      (fun u _ => (L u).periodic) (fun u _ => (L u).deriv_ne_zero)
      (fun u _ i j s t => (L u).injective) (fun u _ => hsep' u) hJ₀ hJ₁ (fun _ => rfl)
      (fun _ => rfl) (fun c t => (hL 0 c t).trans (hL₀ c t).symm) fun _ _ => rfl⟩
  simp only [hL]
  exact contDiff_cyl (((hR (f c)).prodMk (hZ (f c))).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) (contDiff_const.mul contDiff_snd)

end FloerLinks.GrigsbyNi
