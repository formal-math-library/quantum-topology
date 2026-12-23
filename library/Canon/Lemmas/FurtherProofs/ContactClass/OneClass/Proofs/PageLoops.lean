/-
Loops near a page are loops in the page with heights.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageCurve
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Levels

/-!
# Loops near a page

A system of Legendrian curves in general position near the page of angle `π` of an open book with an
explicit page, with parameters in the unit interval, consists of smooth curves in the page and of
smooth heights.  The parameters are cut off near the interval, so both are defined on the line.

## Main results

* `FurtherProofs.ContactClass.IsGenericSystem.congr`: general position depends on the germs.
* `FurtherProofs.ContactClass.exists_pageLoops`: the curves in the page and the heights.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Near the unit interval a curve is a curve with parameters in an open set about the interval. -/
theorem exists_contDiff_mem {U : Set ℝ} (hU : IsOpen U) (h : Icc 0 1 ⊆ U) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, σ u ∈ U) ∧ ∀ᶠ u in 𝓝ˢ (Icc 0 1), σ u = u := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hU h
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + δ / 3, 1 / 2 + δ / 2, add_pos (by norm_num)
      (div_pos hδ zero_lt_three), by linarith⟩
  refine ⟨fun u => 1 / 2 + f u * (u - 1 / 2), contDiff_const.add (f.contDiff.mul (contDiff_id.sub
    contDiff_const)), fun u => hsub (Metric.mem_thickening_iff.2 ?_), ?_⟩
  · have h1 : |f u * (u - 1 / 2)| ≤ 1 / 2 + δ / 2 := by
      rw [abs_mul, abs_of_nonneg f.nonneg]
      rcases le_total (1 / 2 + δ / 2) (dist u (1 / 2)) with h | h
      · rw [f.zero_of_le_dist h, zero_mul]
        exact add_nonneg (by norm_num) (div_nonneg hδ.le zero_le_two)
      · exact (mul_le_of_le_one_left (abs_nonneg _) f.le_one).trans h
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    refine ⟨_, (projIcc 0 1 zero_le_one (1 / 2 + f u * (u - 1 / 2))).2, ?_⟩
    rw [Real.dist_eq, coe_projIcc, abs_lt]
    constructor <;> rcases le_total 1 (1 / 2 + f u * (u - 1 / 2)) with h | h <;>
      simp only [h, min_eq_left, min_eq_right] <;>
      rcases le_total 0 (1 / 2 + f u * (u - 1 / 2)) with h' | h' <;>
      simp only [h', max_eq_left, max_eq_right, zero_le_one] <;> linarith
  · have h1 : Icc (0 : ℝ) 1 ⊆ Metric.ball (1 / 2) (1 / 2 + δ / 3) := fun u hu => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    filter_upwards [Metric.isOpen_ball.mem_nhdsSet.2 h1] with u hu
    rw [f.one_of_mem_closedBall (Metric.ball_subset_closedBall hu), one_mul, add_sub_cancel]

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- General position depends on the germs of the curves. -/
theorem IsGenericSystem.congr {κ : Type*} {C η a b : ℝ} {p p' : κ → ℝ → Y} {t t' : κ → ℝ → ℝ}
    (h : IsGenericSystem B lam C η p t a b) (hp : ∀ k, ∀ u ∈ Icc a b, p' k =ᶠ[𝓝 u] p k)
    (ht : ∀ k, ∀ u ∈ Icc a b, t' k =ᶠ[𝓝 u] t k) : IsGenericSystem B lam C η p' t' a b := by
  have hp' : ∀ k, ∀ u ∈ Icc a b, p' k u = p k u := fun k u hu => (hp k u hu).self_of_nhds
  have ht' : ∀ k, ∀ u ∈ Icc a b, t' k u = t k u := fun k u hu => (ht k u hu).self_of_nhds
  refine ⟨fun k u hu => (h.contMDiffAt k u hu).congr_of_eventuallyEq (hp k u hu),
    fun k u hu => (h.contDiffAt k u hu).congr_of_eventuallyEq (ht k u hu), fun k u hu => ?_,
    fun k u hu => ?_, fun k u hu => ?_, fun k u hu h0 => ?_, fun k k' u hu u' hu' h1 h2 => ?_,
    fun k k' u hu u' hu' h1 h2 => ?_⟩
  · filter_upwards [h.height_nonneg k u hu, hp k u hu] with r h1 h2
    rwa [h2]
  · filter_upwards [h.legendrian k u hu, (hp k u hu).eventuallyEq_nhds,
      (ht k u hu).eventuallyEq_nhds] with r h1 h2 h3
    have key : ∀ {y y' : Y} (_ : y = y') (v : EuclideanSpace ℝ (Fin 2)),
        lam y ![v] = lam y' ![v] := by
      rintro _ _ rfl _
      rfl
    refine (congrArg (C * ·) h3.deriv_eq).trans (h1.trans (congrArg Neg.neg ?_))
    rw [h2.mfderiv_eq]
    exact key h2.self_of_nhds.symm _
  · filter_upwards [h.isolated k u hu,
      eventually_nhdsWithin_of_eventually_nhds (ht k u hu).eventuallyEq_nhds] with r h1 h2
    rwa [h2.deriv_eq]
  · rw [hp' k u hu]
    exact (h.notMem_skeleton k u hu ((ht k u hu).deriv_eq ▸ h0)).imp_right fun h1 =>
      ⟨h1.1, fun h2 => h1.2 (by rw [← (hp k u hu).mfderiv_eq]; exact h2)⟩
  · rw [ht' k u hu, ht' k' u' hu'] at *
    rw [hp' k u hu, hp' k' u' hu'] at h1
    exact h.eq_of_eq k k' u hu u' hu' h1 h2
  · rw [hp' k u (Ioo_subset_Icc_self hu), hp' k' u' hu'] at h1
    rw [ht' k u (Ioo_subset_Icc_self hu), ht' k' u' hu'] at h2
    exact h.eq_of_mem k k' u hu u' hu' h1 h2

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {φ : P → Y}

/-- **Loops near a page** are loops in the page with heights. -/
theorem exists_pageLoops [IsManifold (𝓡 2) ∞ Y] [T2Space M] [Nonempty P]
    (h : IsBookPage o π T H j B lam φ) {κ : Type} {g : κ → ℝ → M}
    (hg : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g k))
    (hg' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g k) u ≠ 0)
    (hslab : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (g k u))| < 1 / 4) {C η : ℝ} (hC : 0 < C)
    (hsys : IsGenericSystem B lam C η (fun k u => pageCoord π H j φ (-1) (g k u))
      (fun k u => seamAngle (-1) (π (g k u))) 0 1) :
    ∃ (p : κ → ℝ → P) (t : κ → ℝ → ℝ), (∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (p k)) ∧
      (∀ k, ContDiff ℝ ∞ (t k)) ∧ (∀ k u, |t k u| < 1 / 4) ∧
      (∀ k, ∀ᶠ u in 𝓝ˢ (Icc (0 : ℝ) 1), t k u = seamAngle (-1) (π (g k u)) ∧
        H (t k u) (j (p k u)) = g k u) ∧
      (∀ k u, j (p k u) ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ π (j (p k u)) = -1) ∧
      IsGenericSystem B lam C η (fun k => φ ∘ p k) t 0 1 ∧
      ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p k) u ≠ 0 := by
  have hnear : ∀ k, ∀ᶠ u in 𝓝ˢ (Icc (0 : ℝ) 1),
      g k u ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
        |seamAngle (-1) (π (g k u))| < 1 / 4 := fun k => by
    rw [eventually_nhdsSet_iff_forall]
    intro u hu
    obtain ⟨h1, h2⟩ := hslab k u hu
    have hL := notMem_binding h1
    have hc := (hg k).continuous.continuousAt (x := u)
    have h3 : ContinuousAt (fun u => |seamAngle (-1) (π (g k u))|) u :=
      (ContinuousAt.comp (f := fun u => π (g k u)) (x := u)
        (contDiffAt_seamAngle (h.neg_one_mul_mem_slitPlane hL h2)).continuousAt
        ((h.isOpenBook.1 _ hL).1.continuousAt.comp hc)).abs
    exact (hc.eventually ((T.scale (1 / 2) (by norm_num)).isClosed_closedTube.isOpen_compl.mem_nhds
      h1)).and (h3.eventually_lt_const h2)
  choose U hU hUsub hUmem using fun k => eventually_nhdsSet_iff_exists.1 (hnear k)
  choose σ hσ hσU hσeq using fun k => exists_contDiff_mem (hU k) (hUsub k)
  choose ht p hp hpu using fun k => h.exists_pageCurve ((hg k).comp (hσ k).contMDiff)
    fun u => hUmem k _ (hσU k u)
  have hid : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝 u, σ k v = v := fun k =>
    eventually_nhdsSet_iff_forall.1 (hσeq k)
  have hgen : IsGenericSystem B lam C η (fun k => φ ∘ p k)
      (fun k u => seamAngle (-1) (π (g k (σ k u)))) 0 1 := hsys.congr
    (fun k u hu => (hid k u hu).mono fun v hv => by
      rw [comp_apply, (hpu k v).2.1, comp_apply, hv])
    fun k u hu => (hid k u hu).mono fun v hv => by dsimp only; rw [hv]
  have hturn : ∀ k, ∀ᶠ u in 𝓝ˢ (Icc (0 : ℝ) 1), seamAngle (-1) (π (g k (σ k u))) =
      seamAngle (-1) (π (g k u)) ∧ H (seamAngle (-1) (π (g k (σ k u)))) (j (p k u)) = g k u :=
    fun k => (hσeq k).mono fun u hu => ⟨by rw [hu], by
      rw [(hpu k u).1, comp_apply, h.turn_neg, hu]⟩
  refine ⟨p, fun k u => seamAngle (-1) (π (g k (σ k u))), hp, ht,
    fun k u => (hUmem k _ (hσU k u)).2, hturn, fun k u => ⟨(hpu k u).2.2.2, (hpu k u).2.2.1⟩, hgen,
    fun k u hu h0 => hg' k u hu ?_⟩
  -- where the curve in the page rests, so does the height
  set t : ℝ → ℝ := fun u => seamAngle (-1) (π (g k (σ k u)))
  have hpd := (hp k).mdifferentiableAt (x := u) (by simp)
  have hjd := h.contMDiff_page.mdifferentiableAt (x := p k u) (by simp)
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (p k) u (1 : ℝ) = 0 := by
    refine h.injective_mfderiv_page (p k u) ?_
    rw [map_zero]
    exact (mfderiv_comp_apply u hjd hpd (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ))
  have h2 : (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p k) u (1 : ℝ)) = 0 :=
    (mfderiv_comp_apply u (h.contMDiff_coord.mdifferentiableAt (by simp)) hpd (1 : ℝ)).trans
      ((congrArg (mfderiv (𝓡∂ 2) (𝓡 2) φ (p k u)) h1).trans (map_zero _))
  have h3 : deriv t u = 0 := by
    have h4 := (hgen.legendrian k u hu).self_of_nhds
    have h5 : lam ((φ ∘ p k) u) ![(0 : EuclideanSpace ℝ (Fin 2))] = 0 :=
      ContinuousAlternatingMap.map_coord_zero _ 0 rfl
    have h6 : C * deriv t u = 0 := h4.trans (((congrArg (fun v : EuclideanSpace ℝ (Fin 2) =>
      -lam ((φ ∘ p k) u) ![v]) h2)).trans (by simp only [h5, neg_zero]))
    exact (mul_eq_zero.1 h6).resolve_left hC.ne'
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t u = 0 := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans h3)
  have h5 : g k =ᶠ[𝓝 u] (fun x : ℝ × M => H x.1 x.2) ∘ fun v => (t v, (j ∘ p k) v) :=
    (eventually_nhdsSet_iff_forall.1 (hturn k) u hu).mono fun v hv => hv.2.symm
  have h6 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t u :=
    ((ht k).contMDiff.mdifferentiable (by simp)) u
  have h7 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p k) u := hjd.comp u hpd
  rw [h5.mfderiv_eq, mfderiv_comp u (h.contMDiff_turn.mdifferentiableAt (by simp)) (h6.prodMk h7),
    mfderiv_prodMk h6 h7, h0, h4]
  exact ContinuousLinearMap.ext fun _ => map_zero (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
    (fun x : ℝ × M => H x.1 x.2) (t u, (j ∘ p k) u))

end FurtherProofs.ContactClass
