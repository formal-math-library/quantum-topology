/-
The upper fan of a spun domain near the base points.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UpperFan

/-!
# The upper fan of a spun domain near the base points

Near the upper end of a slit the lines of a page do not come nearer to the slit when they go up, so
the curves of the fan run towards the disc over the slit.  A framing whose first vector does not
point up there does not point against them.

## Main results

* `FurtherProofs.KuperbergHennings.PageLines.isFanNear_fanMap`: the fan near a base point.
-/

open Set Filter Manifold Manifold.SpunDomain Kuperberg Kuperberg.IsPresentedFraming
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings.PageLines

/-- The projection `G` of a multiple of the first coordinate vector to the hyperplane with the
normal `N`: its second coordinate has the opposite sign to the product of those of `N`. -/
theorem mul_apply_one_nonpos {c : ℝ} {N G : Ambient} (hN : 0 < N.1 1) (hc : 0 < c)
    (hG : dot N G = 0) (hdot : ∀ T, dot N T = 0 → dot G T = c * T.1 0) :
    N.1 0 * G.1 1 ≤ 0 ∧ (N.1 0 * G.1 1 = 0 → N.1 0 = 0) := by
  have h1 := hdot G hG
  have h2 := hdot (!₂[N.1 1, -N.1 0], 0) (by simp [dot, mul_comm])
  simp only [dot] at h1 h2 hG
  simp at h2
  have h3 : G.1 0 ≤ c := by
    by_contra! h3
    nlinarith [sq_nonneg (G.1 1), sq_nonneg (G.2 0), sq_nonneg (G.2 1)]
  refine ⟨by nlinarith, fun h4 => ?_⟩
  have h5 : G.1 0 = c := mul_right_cancel₀ hN.ne' (by linarith)
  rw [h5] at h1
  have h6 : G.1 1 = 0 := by nlinarith [sq_nonneg (G.1 1), sq_nonneg (G.2 0), sq_nonneg (G.2 1)]
  have h7 : G.2 0 = 0 := by nlinarith [sq_nonneg (G.1 1), sq_nonneg (G.2 0), sq_nonneg (G.2 1)]
  have h8 : G.2 1 = 0 := by nlinarith [sq_nonneg (G.1 1), sq_nonneg (G.2 0), sq_nonneg (G.2 1)]
  rw [h5, h6, h7, h8] at hG
  simpa [hc.ne'] using hG

variable {f : Plane → ℝ} {slit base top : Set Plane} {L : PageLines f slit base top}
  (h : IsDefining f) {x₀ : h.Carrier} {F : (y : h.Carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) y}

/-- The first coordinate of the page is a smooth function on the spun domain. -/
theorem contMDiff_fst (r : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (h.val y).1 0 - r :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ Plane Plane)).contMDiff.comp h.contMDiff_val).sub contMDiff_const

/-- The differential of the first coordinate of the page. -/
theorem mfderiv_fst (r : ℝ) (y : h.Carrier) (w : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (h.val y).1 0 - r) y w = (valDeriv h y w).1 0 := by
  let l : Ambient →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  have h1 := ((l.contMDiff.comp h.contMDiff_val).mdifferentiableAt (x := y)
    (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const r y)
  have h2 := congrArg (fun T : TangentSpace (𝓡 3) y →L[ℝ] ℝ => T w) h1.mfderiv
  exact h2.trans ((sub_zero _).trans (mfderiv_clm_comp_val h l y w))

/-- The gradient of the first coordinate of the page, in the metric of the frame. -/
theorem inner_frameGradient_fst (r : ℝ) (y : h.Carrier) (a : Space) :
    inner ℝ (WithLp.toLp 2 (frameGradient F (fun y => (h.val y).1 0 - r) y)) a =
      (valDeriv h y (F y a)).1 0 := by
  rw [← mfderiv_fst h r, mfderiv_eq_sum_frameGradient F, (F y).symm_apply_apply, PiLp.inner_apply]
  rfl

/-- The curves of the fan do not come nearer to the disc over a slit where the lines do not come
nearer to the slit. -/
theorem mul_lineVec_nonneg {q : (ℝ × ℝ) × ℝ} (H : L.OnLine q)
    (hb : !₂[L.pos (q.1.1, q.2), q.2] ∉ base) {r : ℝ}
    (hq : 0 ≤ r * fderiv ℝ L.pos (q.1.1, q.2) (0, 1)) : 0 ≤ r * (L.lineVec q).1 0 := by
  have h1 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) _ q :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
  have h2 : DifferentiableAt ℝ L.pos (q.1.1, q.2) :=
    (L.contDiffAt_pos _ H.lt H.gap H.apply_nonpos hb).differentiableAt (by simp)
  have h3 := (HasFDerivAt.comp (g := L.pos) q h2.hasFDerivAt h1).fderiv
  have h4 : (L.lineVec q).1 0 = √(L.depthSq q) * fderiv ℝ L.pos (q.1.1, q.2) (0, 1) := by
    rw [lineVec]
    exact congrArg (fun T : (ℝ × ℝ) × ℝ →L[ℝ] ℝ => √(L.depthSq q) * T (0, 1)) h3
  rw [h4, mul_left_comm]
  exact mul_nonneg (Real.sqrt_nonneg _) hq

/-- **The fan near a base point** at which the boundary of the page is horizontal, below a hole: the
first vector of the frame does not point up there. -/
theorem isFanNear_fanMap {c : h.Carrier → ℝ} (hc : ∀ y, 0 < c y)
    (hdot : ∀ y a b, dot (valDeriv h y (F y a)) (valDeriv h y (F y b)) = c y * inner ℝ a b)
    {y₀ : h.Carrier} (hy₀ : (h.val y₀).1 ∈ base)
    (hslit : ∀ᶠ z in 𝓝 (h.val y₀).1, z ∈ slit → z 0 = (h.val y₀).1 0)
    (hgrad : ∀ᶠ z in 𝓝 (h.val y₀).1, 0 < halfGrad f z 1 ∧
      ∃ m, 0 < m ∧ halfGrad f z 0 = m * ((h.val y₀).1 0 - z 0))
    (hdown : ∀ᶠ y in 𝓝 y₀, 0 < height h y →
      (valDeriv h y (F y (EuclideanSpace.single 0 1))).1 1 ≤ 0) :
    IsFanNear F {y | 0 ≤ height h y} {y | height h y ≤ 0} 1 (L.fanMap h x₀) y₀ := by
  have hval : Tendsto (fun y => (h.val y).1) (𝓝 y₀) (𝓝 (h.val y₀).1) :=
    (continuous_fst.comp h.isEmbedding_val.continuous).continuousAt
  set p := (h.val y₀).1 with hp
  have hopen : {v : Space | 0 < 1 * v 2} = {v | 0 < v 2} := by simp
  refine ⟨fun y => (h.val y).1 0 - p 0, contMDiff_fst h _ _, fun h0 => ?_, ?_, fun x hx hxy => ?_⟩
  · obtain ⟨-, m, -, hm⟩ := hgrad.self_of_nhds
    have h1 : (h.val y₀).2 = 0 := by
      have h2 := h.spinFun_val y₀
      rw [spinFun, L.eq_zero_of_mem_base _ hy₀, zero_add] at h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    obtain ⟨t, ht⟩ := (mem_range_valDeriv_iff h y₀ (w := (!₂[1, 0], 0))).2 (by
      rw [fderiv_spinFun_eq h, ← hp, hm, h1]
      simp)
    have h2 := mfderiv_fst h (p 0) y₀ t
    rw [h0, ht] at h2
    exact (zero_ne_one (α := ℝ)) h2
  · filter_upwards [hval.eventually hslit] with y hy hyB hyΘ
    rw [hopen, image_fanMap] at hyΘ
    by_contra! h1
    exact hyΘ ⟨not_le.1 hyB.2, fun h2 => h1 (sub_eq_zero.2 (hy h2))⟩
  · have ht : Tendsto (L.fanMap h x₀) (𝓝[{v | 0 < 1 * v 2}] x) (𝓝 y₀) := by
      rw [← hxy]
      refine (continuousOn_fanMap h x hx.ge).mono_left (nhdsWithin_mono x fun v hv => ?_)
      exact (show 0 < v 2 by simpa using hv).le
    filter_upwards [(hval.comp ht).eventually hgrad, ht.eventually hdown, self_mem_nhdsWithin,
      (hval.comp ht).eventually (L.eventually_mul_fderiv_nonneg p hy₀)] with v hgv hdv hv hbv
    have hv' : 0 < v 2 := by simpa using hv
    have H := onLine_fanParam (L := L) h hv'.le
    have hd := depthSq_fanParam_pos (L := L) h hv'
    obtain ⟨r, hr, hr'⟩ := exists_fanVelocity_eq (F := F) (L := L) (x₀ := x₀) h hv'
    have hz : (h.val (L.fanMap h x₀ v)).1 =
        !₂[L.pos ((L.fanParam v).1.1, (L.fanParam v).2), (L.fanParam v).2] :=
      congrArg Prod.fst (val_fanMap (L := L) (x₀ := x₀) h hv'.le)
    have hvec := (congrArg (valDeriv h _) ((F (L.fanMap h x₀ v)).apply_symm_apply _)).trans
      (valDeriv_fanVec (L := L) (x₀ := x₀) h (mem_offBase h hv'))
    have hdv' := hdv (by rw [height_fanMap h hv'.le]; exact Real.sqrt_pos.2 hd)
    rw [frameGradient_sq F ((contMDiff_fst h (p 0)).mdifferentiableAt (by simp)), WithLp.toLp_smul,
      hr', one_mul]
    simp only [Function.comp_apply] at hgv hbv
    set y := L.fanMap h x₀ v
    set z := (h.val y).1
    have hbv' := hbv _ hz.symm H.gap (hz ▸ H.apply_nonpos) (hz ▸ H.notMem_base hd)
    refine ⟨?_, fun a b ha hb hab => ?_⟩
    · rw [inner_smul_left, inner_smul_right, inner_frameGradient_fst, hvec, conj_trivial]
      refine (mul_nonneg (mul_nonneg zero_le_two hr.le)
        (mul_lineVec_nonneg H (H.notMem_base hd) hbv')).trans_eq ?_
      ring
    · obtain ⟨hs, m, hm, hms⟩ := hgv
      set u := WithLp.toLp 2 (frameGradient F (fun y => (h.val y).1 0 - p 0) y) with hu
      have hN : ∀ T : Ambient, fderiv ℝ (spinFun f) (h.val y) T =
          2 * dot (!₂[halfGrad f z 0, halfGrad f z 1], (h.val y).2) T := fderiv_spinFun_eq h _
      obtain ⟨h1, h2⟩ := mul_apply_one_nonpos (G := valDeriv h y (F y u))
        (N := (!₂[halfGrad f z 0, halfGrad f z 1], (h.val y).2)) hs (hc y)
        (by linarith [hN (valDeriv h y (F y u)), (mem_range_valDeriv_iff h y).1 ⟨F y u, rfl⟩])
        fun T hT => by
          obtain ⟨t, rfl⟩ := (mem_range_valDeriv_iff h y).2 ((hN T).trans (by rw [hT, mul_zero]))
          have h3 := hdot y u ((F y).symm t)
          rwa [hu, inner_frameGradient_fst, LinearEquiv.apply_symm_apply, ← hu] at h3
      change halfGrad f z 0 * (valDeriv h y (F y u)).1 1 ≤ 0 at h1
      change halfGrad f z 0 * (valDeriv h y (F y u)).1 1 = 0 → halfGrad f z 0 = 0 at h2
      rw [hms] at h1 h2
      have h3 : a * (r * √(L.depthSq (L.fanParam v))) +
          b * (2 * (z 0 - p 0) * (valDeriv h y (F y u)).1 1) ≤ 0 := by
        refine le_of_eq_of_le ?_ hdv'
        rw [← hab]
        simp only [map_add, map_smul]
        rw [hvec]
        simp [lineVec]
      have h4 : 0 < r * √(L.depthSq (L.fanParam v)) := mul_pos hr (Real.sqrt_pos.2 hd)
      have h5 : 0 ≤ (z 0 - p 0) * (valDeriv h y (F y u)).1 1 :=
        nonneg_of_mul_nonneg_right (a := m) (by linarith) hm
      have h6 := mul_nonneg hb h5
      have h7 : a = 0 := ha.antisymm' (not_lt.1 fun h7 => by linarith [mul_pos h7 h4])
      have h8 : b * (2 * (z 0 - p 0)) = 0 := by
        have h9 : b * ((z 0 - p 0) * (valDeriv h y (F y u)).1 1) = 0 := by
          rw [h7] at h3
          linarith
        rcases mul_eq_zero.1 h9 with h10 | h10
        · rw [h10, zero_mul]
        · have h11 := (mul_eq_zero.1 (h2 (by linear_combination -m * h10))).resolve_left hm.ne'
          linear_combination -(2 * b) * h11
      rw [h7, zero_mul, zero_smul, zero_add, smul_smul, h8, zero_smul] at hab
      simpa using congrArg (fun a : Space => a 0) hab

end FurtherProofs.KuperbergHennings.PageLines

end
