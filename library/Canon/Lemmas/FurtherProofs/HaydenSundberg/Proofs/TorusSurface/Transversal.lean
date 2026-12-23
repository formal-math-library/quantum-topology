/-
The zeros of the equation of two discs with bands are regular.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Equation

/-!
# Regular zeros

The zeros of the equation are regular in space, except where a circle dies on the axis, at the level
`0`, and in the middles of the bands, at the level `5 / 2`.  There they are regular in space and
time as soon as the level moves.

## Main results

* `FurtherProofs.HaydenSundberg.surjective_fderiv_bandEq`.
-/

open scoped ContDiff
open Set Filter Topology
open Braid.ClosedBraid (cyl contDiff_cyl cyl_apply_zero cyl_apply_one)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

theorem hasDerivAt_complex_mk {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun τ => (⟨a τ, b τ⟩ : ℂ)) ⟨a', b'⟩ t :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hb)

theorem differentiableAt_cyl {f g h : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (hh : DifferentiableAt ℝ h t) :
    DifferentiableAt ℝ (fun τ => cyl (f τ, g τ) (h τ)) t :=
  DifferentiableAt.comp (g := fun q : (ℝ × ℝ) × ℝ => cyl q.1 q.2) t
    ((contDiff_cyl contDiff_fst contDiff_snd).differentiable (by simp) _)
    ((hf.prodMk hg).prodMk hh)

/-- In the middle of a band the weight is `1 / 2` and the direction `-1`. -/
theorem exp_eq_neg_one_of_pageCoord {s r z θ : ℝ} (hr : 0 < r)
    (h : bandEq k (s, cyl (r, z) θ) = 0) (h0 : (⟨r ^ 2 - s, -z⟩ : ℂ) = 0) :
    Complex.exp (k * θ * Complex.I) = -1 ∧ s = 5 / 2 := by
  rw [bandEq_cyl hr, h0] at h
  set w := restTime (s - 2)
  set e := Complex.exp (k * θ * Complex.I)
  have he : ‖e‖ = 1 := by
    rw [show e = Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) by push_cast; rfl]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 : (w : ℂ) * (1 - e) = 1 := by linear_combination -h
  have hw0 : w ≠ 0 := by
    rintro hw
    rw [hw] at h1
    simp at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have hi : e.im = 0 := him.resolve_left hw0
  have hn : e.re ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply, hi] at this
    linarith
  have hr' : e.re = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hn.trans (one_pow 2).symm) with h | h
    · rw [h, sub_self, mul_zero] at hre
      exact absurd hre zero_ne_one
    · exact h
  refine ⟨Complex.ext (by simpa using hr') (by simpa using hi), ?_⟩
  rw [hr'] at hre
  have hw : w = 1 / 2 := by linarith
  rcases restTime_cases (s - 2) with h | h | h
  · linarith
  · linarith [h.2]
  · linarith [h.2]

/-- **The zeros are regular** in space and time if the level moves where a circle dies and in the
middles of the bands. -/
theorem surjective_fderiv_bandEq (hk : k ≠ 0) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) {x : E3} {t : ℝ}
    (h0 : bandEq k (γ t, x) = 0) (hd : γ t = 0 ∨ γ t = 5 / 2 → deriv γ t ≠ 0) :
    Function.Surjective (fderiv ℝ (fun y : E3 × ℝ => bandEq k (γ y.2, y.1)) (x, t)) := by
  have hγd : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
  have hγ0 : HasDerivAt (fun τ => γ (t + τ)) (deriv γ t) 0 := by
    simpa using HasDerivAt.comp_const_add t 0 (by simpa using hγd)
  have hU : γ t < 2 ∨ (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    by_cases hx : (⟨x 0, x 1⟩ : ℂ) = 0
    · exact .inl (by linarith [level_eq_zero_of_axis h0 hx])
    · exact .inr hx
  have hs : DifferentiableAt ℝ (fun y : E3 × ℝ => bandEq k (γ y.2, y.1)) (x, t) :=
    ((contDiffAt_bandEq k (p := (γ t, x)) hU).comp (f := fun y : E3 × ℝ => (γ y.2, y.1)) (x, t)
      ((hγ.comp contDiff_snd).prodMk contDiff_fst).contDiffAt).differentiableAt (by simp)
  obtain ⟨r, θ, -, hr, hx⟩ := exists_cyl_eq x
  set z := x 2
  rcases hr.eq_or_lt with rfl | hr
  · -- a circle dies on the axis
    replace hx : cyl (0, z) 0 = x := by
      rw [← hx]
      ext i
      fin_cases i <;> simp [cyl]
    have hs0 : γ t = 0 := level_eq_zero_of_axis h0 (by
      rw [← hx]
      simp [cyl_apply_zero, cyl_apply_one, Complex.ext_iff])
    have hd := hd (.inl hs0)
    have heq : ∀ {s} z', s < 2 → bandEq k (s, cyl (0, z') 0) = ⟨-s, -z'⟩ ^ 2 + 1 := fun z' hs => by
      rw [bandEq, restTime_of_nonpos (by linarith), Complex.ofReal_zero, zero_mul, sub_zero,
        pageCoord_cyl, zero_pow two_ne_zero, zero_sub]
    have hlt : γ t < 2 := by rw [hs0]; norm_num
    have hz1 : z ≠ 0 := by
      intro hz
      have h := heq z hlt
      rw [hx, h0, hs0, hz, neg_zero, show (⟨0, 0⟩ : ℂ) = 0 from rfl] at h
      simp at h
    have hγt : γ (t + 0) = γ t := by rw [add_zero]
    have h1 : HasDerivAt (fun τ => (⟨-γ (t + τ), -z⟩ : ℂ) ^ 2 + 1)
        (2 * ⟨-γ t, -z⟩ * ⟨-deriv γ t, 0⟩) 0 := by
      have h := ((hasDerivAt_complex_mk hγ0.neg (hasDerivAt_const (0 : ℝ) (-z))).pow 2).add_const 1
      simpa using h
    have h2 : HasDerivAt (fun τ => (⟨-γ t, -(z + τ)⟩ : ℂ) ^ 2 + 1)
        (2 * ⟨-γ t, -z⟩ * ⟨0, -1⟩) 0 := by
      have h := ((hasDerivAt_complex_mk (hasDerivAt_const (0 : ℝ) (-γ t))
        ((hasDerivAt_id (0 : ℝ)).const_add z).neg).pow 2).add_const 1
      simpa using h
    refine surjective_fderiv_of_curves hs (c₁ := fun τ => (x, t + τ))
      (c₂ := fun τ => (cyl (0, z + τ) 0, t)) (by fun_prop)
      ((differentiableAt_cyl (by fun_prop) (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
      (by simp) (by simp [hx]) (h1.congr_of_eventuallyEq ?_)
      (h2.congr_of_eventuallyEq (.of_forall fun τ => heq _ hlt)) ?_
    · filter_upwards [hγ0.continuousAt.preimage_mem_nhds (Iio_mem_nhds (hγt.symm ▸ hlt))] with τ hτ
      rw [← hx]
      exact heq z hτ
    · simp [hs0, hd, hz1]
  by_cases hζ : (⟨r ^ 2 - γ t, -z⟩ : ℂ) = 0
  · -- the middle of a band
    obtain ⟨he, hs5⟩ := exp_eq_neg_one_of_pageCoord hr (hx.symm ▸ h0) hζ
    have hd := hd (.inr hs5)
    obtain ⟨h1, h2⟩ := Complex.mk.inj (hζ : (⟨r ^ 2 - γ t, -z⟩ : ℂ) = ⟨0, 0⟩)
    have hz : z = 0 := by simpa using h2
    have hsr : √(γ t) = r := by rw [← sub_eq_zero.1 h1, Real.sqrt_sq hr.le]
    have hw : HasDerivAt restTime 1 (γ t - 2) := by
      refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show 1 / 8 < γ t - 2 by rw [hs5]; norm_num)
        (show γ t - 2 < 7 / 8 by rw [hs5]; norm_num)] with s hs using restTime_eq_self hs.1 hs.2
    have hγt : γ (t + 0) = γ t := by rw [add_zero]
    have h1 : HasDerivAt (fun τ => (1 : ℂ) - (restTime (γ (t + τ) - 2) : ℝ) * 2)
        (-((deriv γ t : ℝ) * 2)) 0 := by
      have h := (HasDerivAt.comp (0 : ℝ) (hγt ▸ hw) (hγ0.sub_const 2)).ofReal_comp
      simpa using (h.mul_const 2).const_sub 1
    have h2 : HasDerivAt (fun τ : ℝ => (1 : ℂ) - (restTime (γ t - 2) : ℝ) *
        (1 - Complex.exp (k * (θ + τ : ℝ) * Complex.I))) (-(k / 2 * Complex.I)) 0 := by
      have h := ((((((hasDerivAt_id (0 : ℝ)).const_add θ).ofReal_comp).const_mul (k : ℂ)).mul_const
        Complex.I).cexp.const_sub 1).const_mul ((restTime (γ t - 2) : ℝ) : ℂ) |>.const_sub 1
      refine h.congr_deriv ?_
      have hw2 : restTime (γ t - 2) = 1 / 2 := by
        rw [hs5, restTime_eq_self (by norm_num) (by norm_num)]
        norm_num
      simp [he, hw2]
      ring
    refine surjective_fderiv_of_curves hs (c₁ := fun τ => (cyl (√(γ (t + τ)), z) θ, t + τ))
      (c₂ := fun τ => (cyl (r, z) (θ + τ), t))
      ((differentiableAt_cyl (hγ0.differentiableAt.sqrt (by rw [hγt, hs5]; norm_num))
        (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
      ((differentiableAt_cyl (by fun_prop) (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
      (by simp [hx, hsr]) (by simp [hx]) (h1.congr_of_eventuallyEq ?_)
      (h2.congr_of_eventuallyEq (.of_forall fun τ => ?_)) ?_
    · filter_upwards [hγ0.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
        (show 0 < γ (t + 0) by rw [hγt, hs5]; norm_num))] with τ hτ
      have hτ : 0 < γ (t + τ) := hτ
      refine (bandEq_cyl (Real.sqrt_pos.2 hτ)).trans ?_
      rw [Real.sq_sqrt hτ.le, he, hz, sub_self, neg_zero, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      ring
    · refine (bandEq_cyl hr).trans ?_
      rw [hζ]
      simp
    · simp [hd, hk]
  · -- elsewhere the zeros are regular in the half-plane
    have h1 : HasDerivAt (fun τ => (⟨(r + τ) ^ 2 - γ t, -z⟩ : ℂ) ^ 2 + 1 -
        restTime (γ t - 2) * (1 - Complex.exp (k * θ * Complex.I)))
        (2 * ⟨r ^ 2 - γ t, -z⟩ * ⟨2 * r, 0⟩) 0 := by
      have h := ((hasDerivAt_complex_mk (((((hasDerivAt_id (0 : ℝ)).const_add r).pow 2).sub_const
        (γ t))) (hasDerivAt_const (0 : ℝ) (-z))).pow 2).add_const 1 |>.sub_const
          ((restTime (γ t - 2) : ℂ) * (1 - Complex.exp (k * θ * Complex.I)))
      simpa using h
    have h2 : HasDerivAt (fun τ => (⟨r ^ 2 - γ t, -(z + τ)⟩ : ℂ) ^ 2 + 1 -
        restTime (γ t - 2) * (1 - Complex.exp (k * θ * Complex.I)))
        (2 * ⟨r ^ 2 - γ t, -z⟩ * ⟨0, -1⟩) 0 := by
      have h := ((hasDerivAt_complex_mk (hasDerivAt_const (0 : ℝ) (r ^ 2 - γ t))
        ((hasDerivAt_id (0 : ℝ)).const_add z).neg).pow 2).add_const 1 |>.sub_const
          ((restTime (γ t - 2) : ℂ) * (1 - Complex.exp (k * θ * Complex.I)))
      simpa using h
    refine surjective_fderiv_of_curves hs (c₁ := fun τ => (cyl (r + τ, z) θ, t))
      (c₂ := fun τ => (cyl (r, z + τ) θ, t))
      ((differentiableAt_cyl (by fun_prop) (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
      ((differentiableAt_cyl (by fun_prop) (by fun_prop) (by fun_prop)).prodMk (by fun_prop))
      (by simp [hx]) (by simp [hx]) (h1.congr_of_eventuallyEq ?_)
      (h2.congr_of_eventuallyEq (.of_forall fun τ => bandEq_cyl hr)) ?_
    · filter_upwards [Ioi_mem_nhds (neg_lt_zero.2 hr)] with τ hτ
      exact bandEq_cyl (by linarith [mem_Ioi.1 hτ])
    · have e : (2 * ⟨r ^ 2 - γ t, -z⟩ * ⟨2 * r, 0⟩ : ℂ).re *
          (2 * ⟨r ^ 2 - γ t, -z⟩ * ⟨0, -1⟩ : ℂ).im -
            (2 * ⟨r ^ 2 - γ t, -z⟩ * ⟨2 * r, 0⟩ : ℂ).im *
              (2 * ⟨r ^ 2 - γ t, -z⟩ * ⟨0, -1⟩ : ℂ).re =
          -(8 * r) * Complex.normSq ⟨r ^ 2 - γ t, -z⟩ := by
        simp [Complex.normSq_apply]
        ring
      rw [e]
      exact mul_ne_zero (by simpa using hr.ne') (Complex.normSq_pos.2 hζ).ne'

end FurtherProofs.HaydenSundberg

end
