/-
Functions on the turned pages of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.PageFoot
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Defs

/-!
# Turned pages

Let a point move on a circle about `1` whose radius is larger while the point is at the left.  We
find where its angle is critical.  We also show that the time of the turn of the pages and a
coordinate of the page are coordinates of the manifold.

## Main results

* `FurtherProofs.ContactClass.eq_cos_of_hasDerivAt_arg`: the critical times.
* `FurtherProofs.ContactClass.IsDoublePage.isLocalDiffeomorphAt_turn`: the coordinates.
-/

noncomputable section

open Set Function Filter ContactClass
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

/-- A smooth decreasing function that is `1` up to `0` and `0` from `1 / 2` on. -/
def fade (c : ℝ) : ℝ := 1 - Real.smoothTransition (2 * c)

/-- Up to `0` it is `1`. -/
theorem fade_of_nonpos {c : ℝ} (hc : c ≤ 0) : fade c = 1 := by
  rw [fade, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- From `1 / 2` on it is `0`. -/
theorem fade_of_le {c : ℝ} (hc : 1 / 2 ≤ c) : fade c = 0 := by
  rw [fade, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Its values are in the unit interval. -/
theorem fade_mem (c : ℝ) : fade c ∈ Icc 0 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- It is smooth. -/
theorem contDiff_fade : ContDiff ℝ ∞ fade :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

/-- It decreases. -/
theorem antitone_fade : Antitone fade := fun a b h =>
  sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1

/-- A point on a circle about `1` whose radius is `b` while the point is at the left and at most `b`
at the right has a critical angle only at the right, where `b` is the cosine of the time. -/
theorem eq_cos_of_hasDerivAt_arg {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : 1 - ((a + fade (-Real.cos s) * (b - a) : ℝ) : ℂ) * Complex.exp (s * Complex.I) ∈
      Complex.slitPlane)
    (hd : HasDerivAt (fun t : ℝ => (1 - ((a + fade (-Real.cos t) * (b - a) : ℝ) : ℂ) *
      Complex.exp (t * Complex.I)).arg) 0 s) : 0 < Real.cos s ∧ b = Real.cos s := by
  set f' := deriv fade (-Real.cos s) with hf'
  have hf0 : f' ≤ 0 := antitone_fade.deriv_nonpos
  have h1 : HasDerivAt (fun t : ℝ => a + fade (-Real.cos t) * (b - a))
      (f' * Real.sin s * (b - a)) s := by
    have h2 := (contDiff_fade.differentiable (by simp) (-Real.cos s)).hasDerivAt.comp s
      (Real.hasDerivAt_cos s).neg
    simpa using (h2.mul_const (b - a)).const_add a
  set N := a + fade (-Real.cos s) * (b - a) with hN
  set N' := f' * Real.sin s * (b - a) with hN'
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (s * Complex.I) * Complex.I) s := by
    simpa using (((hasDerivAt_id s).ofReal_comp).mul_const Complex.I).cexp
  have h4 := (h1.ofReal_comp.mul h3).const_sub 1
  have h5 := (((Manifold.contDiffAt_arg (n := ∞) hw).differentiableAt (by simp)).hasFDerivAt
    ).comp_hasDerivAt s h4
  have h6 := hd.unique h5
  rw [fderiv_arg hw, Complex.div_im, ← sub_div, eq_comm, div_eq_zero_iff,
    or_iff_left (by simpa using Complex.slitPlane_ne_zero hw)] at h6
  simp only [Complex.neg_im, Complex.neg_re, Complex.add_im, Complex.add_re, Complex.sub_im,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.one_re, Complex.one_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h6
  rw [← hN] at h6
  have h7 : N * N = N * Real.cos s + N' * Real.sin s := by
    linear_combination h6 - N ^ 2 * Real.sin_sq_add_cos_sq s
  have h8 : N' * Real.sin s ≤ 0 := by
    have := mul_nonneg (sq_nonneg (Real.sin s)) (sub_nonneg.2 hab)
    rw [hN']
    nlinarith
  have h9 : a ≤ N := le_add_of_nonneg_right (mul_nonneg (fade_mem _).1 (sub_nonneg.2 hab))
  have h10 : 0 < Real.cos s := by nlinarith
  have h11 : f' = 0 := by
    have he : fade =ᶠ[𝓝 (-Real.cos s)] fun _ => 1 := by
      filter_upwards [gt_mem_nhds (neg_lt_zero.2 h10)] with c hc using fade_of_nonpos hc.le
    rw [hf', he.deriv_eq, deriv_const]
  have h12 : N = b := by rw [hN, fade_of_nonpos (by linarith)]; ring
  refine ⟨h10, mul_left_cancel₀ (ha.trans_le hab).ne' ?_⟩
  rw [← h12, h7, hN', h11]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M}

namespace IsDoublePage

variable (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
include hι h

/-- The points of the open page of angle `π` form an open part of the surface. -/
theorem eventually_page [T2Space M] {p : X} (hp : ι p ∈ openPage L π) :
    ∀ᶠ q in 𝓝 p, ι q ∈ openPage L π := by
  have hL : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have h1 := hι.contMDiff.continuous.continuousAt (x := p)
  have h2 : ContinuousAt (fun q => (π (ι q)).re) p :=
    Complex.continuous_re.continuousAt.comp ((h.angle _ hp.2).1.continuousAt.comp h1)
  filter_upwards [h1.eventually_mem (hL.isOpen_compl.mem_nhds hp.2),
    h2.eventually_lt_const (show (π (ι p)).re < 0 by rw [hp.1]; norm_num)] with q hq hq'
  refine ⟨((hι.range_eq.subset (mem_range_self q)).resolve_left hq).resolve_left fun h1 => ?_, hq⟩
  norm_num [h1] at hq'

/-- **Coordinates on the turned pages.**  The time of the turn and a coordinate of the page are
coordinates of the manifold. -/
theorem isLocalDiffeomorphAt_turn [IsManifold (𝓡 3) ∞ M] [T2Space M] {c : ℂ → X}
    (hc : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z)
    (hi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0)) (hp : ι (c 0) ∈ openPage L π) {a : ℝ}
    (ha : a ∈ Ioo (-Real.pi) Real.pi) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p : ℝ × ℂ => H (a + p.1) (ι (c p.2))) 0 := by
  have : Nonempty X := ⟨c 0⟩
  have hc' : ∀ᶠ p : ℝ × ℂ in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c p.2 :=
    (continuous_snd.tendsto (0 : ℝ × ℂ)).eventually hc
  have hE : ∀ᶠ p : ℝ × ℂ in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun p : ℝ × ℂ => H (a + p.1) (ι (c p.2))) p := hc'.mono fun p hcp =>
    (h.contMDiff (a + p.1, ι (c p.2))).comp (f := fun p : ℝ × ℂ => (a + p.1, ι (c p.2))) p
      ((contDiff_const.add contDiff_fst).contMDiff.contMDiffAt.prodMk
        ((hι.contMDiff _).comp p (hcp.comp p contDiff_snd.contMDiff.contMDiffAt)))
  have hx : H (a + (0 : ℝ × ℂ).1) (ι (c (0 : ℝ × ℂ).2)) = H a (ι (c 0)) := by simp
  have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 0, a + p.1 ∈ Ioc (-Real.pi) Real.pi ∧
      ι (c p.2) ∈ openPage L π := by
    have h1 : ContinuousAt (fun p : ℝ × ℂ => a + p.1) 0 := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℂ => c p.2) 0 :=
      hc.self_of_nhds.continuousAt.comp (f := Prod.snd) (x := (0 : ℝ × ℂ)) continuousAt_snd
    exact ((h1.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using ha))).mono fun p hp =>
      Ioo_subset_Ioc_self hp).and (h2.eventually (hι.eventually_page h hp))
  have hs : -π (H a (ι (c 0))) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨by rw [h.arg_neg_angle_turn hp (Ioo_subset_Ioc_self ha)]; exact ha.2.ne, fun h0 => by
      have := (h.angle _ (h.turn_notMem a hp.2)).2.1
      simp [neg_eq_zero.1 h0] at this⟩
  -- the angle and the foot of the point are the coordinates
  have hEd := hE.self_of_nhds.mdifferentiableAt (by simp)
  have h1 : ∀ v : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (fun p : ℝ × ℂ => H (a + p.1) (ι (c p.2))) 0 v = 0 → v = 0 := fun v hv => by
    refine Prod.ext ?_ (hi ?_)
    · have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (-π x).arg)
          (H (a + (0 : ℝ × ℂ).1) (ι (c (0 : ℝ × ℂ).2))) := by
        rw [hx]
        exact ((Manifold.contDiffAt_arg (n := ∞) hs).contMDiffAt.comp (f := fun x => -π x)
          (H a (ι (c 0))) (h.angle _ (h.turn_notMem a hp.2)).1.neg).mdifferentiableAt (by simp)
      have h2 := mfderiv_comp_apply (0 : ℝ × ℂ) hg hEd v
      rw [hv, map_zero] at h2
      have he : ((fun x => (-π x).arg) ∘ fun p : ℝ × ℂ => H (a + p.1) (ι (c p.2))) =ᶠ[𝓝 0]
          fun p => a + p.1 := hev.mono fun p hp => h.arg_neg_angle_turn hp.2 hp.1
      rw [he.mfderiv_eq, mfderiv_eq_fderiv, fderiv_const_add, fderiv_fst] at h2
      exact h2
    · have hg : MDifferentiableAt (𝓡 3) (𝓡 2) (pageFoot π H ι)
          (H (a + (0 : ℝ × ℂ).1) (ι (c (0 : ℝ × ℂ).2))) := by
        rw [hx]
        exact (hι.contMDiffAt_pageFoot h (h.turn_notMem a hp.2) hs).mdifferentiableAt (by simp)
      have h2 := mfderiv_comp_apply (0 : ℝ × ℂ) hg hEd v
      rw [hv, map_zero] at h2
      have he : (pageFoot π H ι ∘ fun p : ℝ × ℂ => H (a + p.1) (ι (c p.2))) =ᶠ[𝓝 0]
          c ∘ Prod.snd := hev.mono fun p hp => hι.pageFoot_turn h hp.2 hp.1
      have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) c (0 : ℝ × ℂ).2 :=
        hc.self_of_nhds.mdifferentiableAt (by simp)
      have h4 := mfderiv_comp_apply (0 : ℝ × ℂ) h3 differentiableAt_snd.mdifferentiableAt v
      rw [mfderiv_eq_fderiv, fderiv_snd] at h4
      rw [he.mfderiv_eq] at h2
      exact (h4.symm.trans h2).trans (map_zero _).symm
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (fun p : ℝ × ℂ => H (a + p.1) (ι (c p.2))) 0).toLinearMap :=
    (injective_iff_map_eq_zero _).2 h1
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hE ⟨hinj, ?_⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) (0 : ℝ × ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × ℂ))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (H (a + (0 : ℝ × ℂ).1) (ι (c (0 : ℝ × ℂ).2)))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
  change Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
  simp

end IsDoublePage

end FurtherProofs.ContactClass
