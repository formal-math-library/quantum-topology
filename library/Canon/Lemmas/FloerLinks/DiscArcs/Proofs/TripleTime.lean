/-
Triple points of moving links as triple times of families of links of period two pi.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.LinksFamily
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventArcs

/-!
# The links of a moving link about a time

About an inner time the links of a moving link, read with period `2π`, are those of a family of
links over all times.  A triple point of the moving link at that time is a nondegenerate triple
time of the projections of the family, with the same signs.

## Main results

* `FloerLinks.DiscArcs.exists_linksAbout`: the family.
* `FloerLinks.DiscArcs.isTripleTime_of_isTripleAt`: the triple time.
-/

noncomputable section

open Set Filter Real
open scoped Topology Manifold ContDiff
open Diagram (coordPairL planeDet vertProj)

namespace FloerLinks.DiscArcs

variable {F : Canon.CurveFamily}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.numComponents}
  {e : ℝ}

/-- The coordinates of the projection of the link read with period `2π`. -/
theorem coordPairL_vertProj_linkAt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents)
    (x : ℝ) : coordPairL (vertProj (linkAt F hτ i x)) = F.plane i (τ, (2 * π)⁻¹ * x) := by
  have h := planeProj_linkAt hτ i ((2 * π)⁻¹ * x)
  rw [mul_inv_cancel_left₀ (by positivity)] at h
  simpa [vertProj, FoamCat.planeProj] using h

/-- **The family about a time.** -/
theorem exists_linksAbout (he : e ∈ Ioo (0 : ℝ) 1) :
    ∃ Φ : ℝ →
        Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.numComponents,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) ∧
        ∀ᶠ u in 𝓝 e, ∀ hu : u ∈ Icc (0 : ℝ) 1, Φ u = linkAt F hu := by
  obtain ⟨η, hη, hη₀, hη₁⟩ : ∃ η > 0, η ≤ e ∧ η ≤ 1 - e :=
    ⟨min e (1 - e), lt_min he.1 (sub_pos.2 he.2), min_le_left _ _, min_le_right _ _⟩
  let b : ContDiffBump e := ⟨η / 2, η, by linarith, by linarith⟩
  set ρ : ℝ → ℝ := fun u => e + b u * (u - e) with hρdef
  have hρ : ∀ u, ρ u ∈ Icc (0 : ℝ) 1 := fun u => by
    have h : |b u * (u - e)| ≤ η := by
      rcases lt_or_ge (dist u e) η with h | h
      · rw [abs_mul, abs_of_nonneg b.nonneg]
        rw [Real.dist_eq] at h
        nlinarith [b.le_one (x := u), b.nonneg (x := u), abs_nonneg (u - e)]
      · rw [b.zero_of_le_dist h, zero_mul, abs_zero]
        exact hη.le
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    exact ⟨by simp only [hρdef]; linarith, by simp only [hρdef]; linarith⟩
  refine ⟨fun u => linkAt F (hρ u), fun i => ?_, ?_⟩
  · have hρs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ρ p.1, (2 * π)⁻¹ * p.2) :=
      ((contDiff_const.add ((b.contDiff.comp contDiff_fst).mul
        (contDiff_fst.sub contDiff_const))).prodMk (contDiff_const.mul contDiff_snd))
    refine contDiff_euclidean.2 fun k => ?_
    have h0 := ((F.contDiff_plane i).comp hρs).fst
    have h1 := ((F.contDiff_plane i).comp hρs).snd
    have h2 := (F.contDiff_height i).comp hρs
    fin_cases k
    exacts [by simpa [linkAt, Canon.CurveFamily.link] using h0,
      by simpa [linkAt, Canon.CurveFamily.link] using h1,
      by simpa [linkAt, Canon.CurveFamily.link, Function.comp_def] using h2]
  · filter_upwards [Metric.ball_mem_nhds e (half_pos hη)] with u hu hmem
    have h : ρ u = u := by
      simp [hρdef, b.one_of_mem_closedBall (x := u) (Metric.ball_subset_closedBall hu)]
    congr 1

variable (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
  (hnear : ∀ᶠ u in 𝓝 e, ∀ hu : u ∈ Icc (0 : ℝ) 1, Φ u = linkAt F hu)
include hΦ hnear

/-- The derivative of the projections along a direction of time and parameter. -/
theorem coordPairL_fderiv_vertProj (he : e ∈ Ioo (0 : ℝ) 1) (i : Fin F.numComponents) (x : ℝ)
    (v : ℝ × ℝ) :
    coordPairL (fderiv ℝ (fun q : ℝ × ℝ => vertProj (Φ q.1 i q.2)) (e, x) v) =
      v.1 • Canon.partialTime (F.plane i) (e, (2 * π)⁻¹ * x) +
        ((2 * π)⁻¹ * v.2) • Canon.partialParam (F.plane i) (e, (2 * π)⁻¹ * x) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((2 * π)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have heq : (fun q : ℝ × ℝ => coordPairL (vertProj (Φ q.1 i q.2))) =ᶠ[𝓝 (e, x)]
      F.plane i ∘ L := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (inter_mem hnear (isOpen_Ioo.mem_nhds he) : _ ∈ 𝓝 ((e, x) : ℝ × ℝ).1)] with q hq
    rw [hq.1 (Ioo_subset_Icc_self hq.2), coordPairL_vertProj_linkAt]
    simp [hL]
  have hd := coordPairL.hasFDerivAt.comp (e, x)
    ((Canon.CurveFamily.contDiff_vertProj_links hΦ i).differentiable (by simp) (e, x)).hasFDerivAt
  have hd' := (((F.contDiff_plane i).differentiable (by simp) _).hasFDerivAt.comp (e, x)
    L.hasFDerivAt).congr_of_eventuallyEq heq
  have h := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ => T v) (hd.unique hd')
  simp only [ContinuousLinearMap.comp_apply, Canon.fderiv_apply_eq (f := F.plane i)] at h
  simpa [hL, -Diagram.coordPairL_apply] using h

/-- The velocity of the projection of a component at the time. -/
theorem coordPairL_deriv_vertProj (he : e ∈ Ioo (0 : ℝ) 1) (i : Fin F.numComponents) (x : ℝ) :
    coordPairL (deriv (fun y => vertProj (Φ e i y)) x) =
      (2 * π)⁻¹ • Canon.partialParam (F.plane i) (e, (2 * π)⁻¹ * x) := by
  have hd := Canon.hasDerivAt_param (f := fun q : ℝ × ℝ => vertProj (Φ q.1 i q.2)) (τ := e)
    (t := x) ((Canon.CurveFamily.contDiff_vertProj_links hΦ i).differentiable (by simp) _)
  rw [hd.deriv, Canon.partialParam]
  simpa using coordPairL_fderiv_vertProj hΦ hnear he i x (0, 1)

/-- The determinant of two velocities is a positive multiple of the cross product. -/
theorem planeDet_deriv_vertProj (he : e ∈ Ioo (0 : ℝ) 1) (p q : Fin F.numComponents × ℝ) :
    planeDet (deriv (fun y => vertProj (Φ e p.1 y)) (2 * π * p.2))
        (deriv (fun y => vertProj (Φ e q.1 y)) (2 * π * q.2)) =
      ((2 * π)⁻¹ * (2 * π)⁻¹) * F.cross e p q := by
  have hp := coordPairL_deriv_vertProj hΦ hnear he p.1 (2 * π * p.2)
  have hq := coordPairL_deriv_vertProj hΦ hnear he q.1 (2 * π * q.2)
  rw [inv_mul_cancel_left₀ (by positivity)] at hp hq
  simp only [Diagram.coordPairL_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq
  simp only [planeDet, Canon.CurveFamily.cross, Canon.Link.planeCross, hp.1, hp.2, hq.1, hq.2]
  ring

/-- **A triple point is a triple time.** -/
theorem isTripleTime_of_isTripleAt (he : e ∈ Ioo (0 : ℝ) 1)
    {x y z : Fin F.numComponents × ℝ} (h : F.IsTripleAt e x y z) :
    Diagram.IsTripleTime (fun u i t => vertProj (Φ u i t)) e x.1 y.1 z.1
      (2 * π * x.2) (2 * π * y.2) (2 * π * z.2) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hI := Ioo_subset_Icc_self he
  have hproj : ∀ (i : Fin F.numComponents) v,
      coordPairL (vertProj (Φ e i v)) = F.plane i (e, (2 * π)⁻¹ * v) := fun i v => by
    rw [hnear.self_of_nhds hI, coordPairL_vertProj_linkAt]
  have hplane : ∀ {l m : Fin F.numComponents} {v w : ℝ},
      vertProj (Φ e l v) = vertProj (Φ e m w) ↔
        F.plane l (e, (2 * π)⁻¹ * v) = F.plane m (e, (2 * π)⁻¹ * w) := fun {l m v w} => by
    rw [← hproj, ← hproj, Diagram.coordPairL_injective.eq_iff]
  have hsame : ∀ {l m : Fin F.numComponents} {v w : ℝ}, Diagram.SameParam l m v w ↔
      Canon.SameParam (l, (2 * π)⁻¹ * v) (m, (2 * π)⁻¹ * w) := fun {l m v w} => by
    rw [Canon.CurveFamily.sameParam_iff_two_pi, mul_inv_cancel_left₀ hπ,
      mul_inv_cancel_left₀ hπ]
  have hback : ∀ (p : Fin F.numComponents × ℝ), (2 * π)⁻¹ * (2 * π * p.2) = p.2 := fun p =>
    inv_mul_cancel_left₀ hπ p.2
  have hmeet : ∀ {l m : Fin F.numComponents} {v w : ℝ}, vertProj (Φ e l v) = vertProj (Φ e m w) →
      ¬ Diagram.SameParam l m v w →
        F.IsMeeting e (l, (2 * π)⁻¹ * v) (m, (2 * π)⁻¹ * w) :=
    fun h₁ h₂ => ⟨hplane.1 h₁, mt hsame.2 h₂⟩
  refine
    { not_sameParam₁₂ := fun hs => h.isMeeting_top_middle.2
        (by have := hsame.1 hs; rwa [hback, hback] at this)
      not_sameParam₁₃ := fun hs => h.isMeeting_top_bottom.2
        (by have := hsame.1 hs; rwa [hback, hback] at this)
      not_sameParam₂₃ := fun hs => h.isMeeting_middle_bottom.2
        (by have := hsame.1 hs; rwa [hback, hback] at this)
      eq₁₂ := hplane.2 (by rw [hback, hback]; exact h.isMeeting_top_middle.1)
      eq₂₃ := hplane.2 (by rw [hback, hback]; exact h.isMeeting_middle_bottom.1)
      injective_fderiv := ?_
      deriv_ne_zero := fun l v h0 => ?_
      transversal := fun l m v w h₁ h₂ h0 => ?_
      sameParam_of_eq := fun l v h₁ => ?_
      eq_of_triple := fun l m o v w u h₁ h₂ n₁ n₂ n₃ => ?_ }
  · let S₁ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
    let F₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
    let gi := F₁.prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp S₁)
    let gj := F₁.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S₁))
    let gk := F₁.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S₁))
    let x₀ : ℝ × ℝ × ℝ × ℝ := (e, 2 * π * x.2, 2 * π * y.2, 2 * π * z.2)
    have hc : ∀ (l : Fin F.numComponents) (g : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ),
        HasFDerivAt (fun w => vertProj (Φ (g w).1 l (g w).2))
          ((fderiv ℝ (fun q : ℝ × ℝ => vertProj (Φ q.1 l q.2)) (g x₀)).comp g) x₀ := fun l g =>
      (((Canon.CurveFamily.contDiff_vertProj_links hΦ l).differentiable
        (by simp) _).hasFDerivAt).comp x₀ g.hasFDerivAt
    have hfd : fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ =>
        (vertProj (Φ w.1 x.1 w.2.1) - vertProj (Φ w.1 y.1 w.2.2.1),
          vertProj (Φ w.1 y.1 w.2.2.1) - vertProj (Φ w.1 z.1 w.2.2.2))) x₀ = _ :=
      (((hc x.1 gi).fun_sub (hc y.1 gj)).prodMk ((hc y.1 gj).fun_sub (hc z.1 gk))).fderiv
    rw [show (e, 2 * π * x.2, 2 * π * y.2, 2 * π * z.2) = x₀ from rfl, hfd,
      injective_iff_map_eq_zero]
    rintro ⟨du, da, db, dc⟩ h0
    have e₁ := congrArg coordPairL (congrArg Prod.fst h0)
    have e₂ := congrArg coordPairL (congrArg Prod.snd h0)
    simp only [gi, gj, gk, F₁, S₁, x₀, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_sub, Prod.fst_zero, Prod.snd_zero, map_zero, sub_eq_zero,
      coordPairL_fderiv_vertProj hΦ hnear he, hback] at e₁ e₂
    have hne : ∀ i v, Canon.partialParam (F.plane i) (e, v) ≠ 0 := h.immersed
    rcases eq_or_ne du 0 with rfl | hdu
    · simp only [zero_smul, zero_add] at e₁ e₂
      have hcr := h.cross_ne x y h.isMeeting_top_middle
      have hb : db = 0 := by
        by_contra hb
        refine hcr ?_
        have e₁' := congrArg (fun w : ℝ × ℝ => Canon.Link.planeCross
          (Canon.partialParam (F.plane x.1) (e, x.2)) w) e₁
        simp only [Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁'
        simp only [Canon.CurveFamily.cross, Canon.Link.planeCross]
        refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hπ) hb) ?_
        linear_combination -e₁'
      subst hb
      rw [mul_zero, zero_smul] at e₁ e₂
      have ha := (smul_eq_zero.1 e₁).resolve_right (hne _ _)
      have hc' := (smul_eq_zero.1 e₂.symm).resolve_right (hne _ _)
      simp [(mul_eq_zero.1 ha).resolve_left (inv_ne_zero hπ),
        (mul_eq_zero.1 hc').resolve_left (inv_ne_zero hπ)]
    · refine absurd ⟨(2 * π)⁻¹ * da / du, (2 * π)⁻¹ * db / du, (2 * π)⁻¹ * dc / du, ?_, ?_⟩
        h.speed_ne
      · refine smul_right_injective _ hdu ?_
        simpa [smul_add, smul_smul, mul_div_cancel₀ _ hdu] using e₁
      · refine smul_right_injective _ hdu ?_
        simpa [smul_add, smul_smul, mul_div_cancel₀ _ hdu] using e₁.trans e₂
  · have := coordPairL_deriv_vertProj hΦ hnear he l v
    rw [h0, map_zero, eq_comm, smul_eq_zero, inv_eq_zero] at this
    exact h.immersed l _ (this.resolve_left hπ)
  · have hd := planeDet_deriv_vertProj hΦ hnear he (l, (2 * π)⁻¹ * v) (m, (2 * π)⁻¹ * w)
    rw [mul_inv_cancel_left₀ hπ, mul_inv_cancel_left₀ hπ, h0] at hd
    exact h.cross_ne _ _ (hmeet h₁ h₂) ((mul_eq_zero.1 hd.symm).resolve_left
      (mul_ne_zero (inv_ne_zero hπ) (inv_ne_zero hπ)))
  · have h₁' := hplane.1 h₁
    simp only [hback] at h₁'
    rw [hsame, hsame, hsame, hback, hback, hback]
    by_cases hx : Canon.SameParam x (l, (2 * π)⁻¹ * v)
    · exact .inl hx
    · rcases h.sameParam_of_isMeeting _ ⟨h₁'.symm, hx⟩ with h' | h'
      exacts [.inr (.inl h'), .inr (.inr h')]
  · rw [hplane, hback]
    rcases h.sameParam _ _ _ (hmeet h₁ n₁) (hmeet (h₁.trans h₂) n₃) (mt hsame.2 n₂) with
      h' | h' | h'
    · exact Canon.CurveFamily.plane_eq_of_sameParam h' e
    · exact (Canon.CurveFamily.plane_eq_of_sameParam h' e).trans h.isMeeting_top_middle.1.symm
    · exact (Canon.CurveFamily.plane_eq_of_sameParam h' e).trans h.isMeeting_top_bottom.1.symm

end FloerLinks.DiscArcs

end
