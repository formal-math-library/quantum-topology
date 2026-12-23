/-
The horocycles at the ends of an arc, for two lifts at one point of Teichmüller space.
-/
import Canon.Lemmas.Checks.Teichmuller.SignedDistance
import Canon.Published2.Penner.CuspVector
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The horocycles at the ends of the lifts of an arc

An arc of a punctured surface between punctures may have crossings.  A lift of it to the hyperbolic
plane runs from a cusp to a cusp, and the vectors of the horocycles there have a determinant, which
up to sign depends neither on the lift nor on the hyperbolic metric that represents a point of
Teichmüller space.

## Main statements

* `Published2.ArcLifts.abs_det_cuspVector`: the determinant and the distance of two horocycles.
* `Published2.ArcLifts.abs_det_eq_of_lifts`: the determinant for two lifts of an arc.
-/

open Filter Set Teichmuller Topology UpperHalfPlane
open Matrix (det of)
open scoped MatrixGroups

namespace Published2.ArcLifts

/-- The square of the lower left entry is the largest number whose product with the heights above
the two cusps never exceeds `1`. -/
private theorem forall_mul_le_one_iff (c₀ c₁ : SL(2, ℝ)) (r : ℝ) :
    (∀ u : ℍ, r * ((c₀⁻¹ • u).im * (c₁⁻¹ • u).im) ≤ 1) ↔ r ≤ (c₁⁻¹ * c₀) 1 0 ^ 2 := by
  have h : (∀ u : ℍ, r * ((c₀⁻¹ • u).im * (c₁⁻¹ • u).im) ≤ 1) ↔
      ∀ w : ℍ, r * w.im ^ 2 ≤ Complex.normSq ((c₁⁻¹ * c₀) 1 0 * w + (c₁⁻¹ * c₀) 1 1) := by
    refine ((MulAction.toPerm c₀).surjective.forall).trans (forall_congr' fun w => ?_)
    have h1 : (c₁⁻¹ • c₀ • w).im =
        w.im / Complex.normSq ((c₁⁻¹ * c₀) 1 0 * w + (c₁⁻¹ * c₀) 1 1) := by
      rw [← mul_smul]
      have h := UpperHalfPlane.im_smul_eq_div_normSq ((c₁⁻¹ * c₀ : SL(2, ℝ)) : GL (Fin 2) ℝ) w
      rw [Matrix.SpecialLinearGroup.coeToGL_det, Units.val_one, abs_one, one_mul] at h
      exact h
    have h2 := Complex.normSq_pos.2 (sl2_denom_ne_zero (c₁⁻¹ * c₀) w)
    rw [MulAction.toPerm_apply, inv_smul_smul, h1, ← mul_div_assoc, ← mul_div_assoc,
      div_le_one h2, sq]
  rw [h]
  generalize c₁⁻¹ * c₀ = M
  refine ⟨fun h => ?_, fun h w => ?_⟩
  · by_cases h0 : M 1 0 = 0
    · by_contra hr
      rw [h0, zero_pow two_ne_zero, not_le] at hr
      obtain ⟨y, hy⟩ := exists_gt (max 1 (M 1 1 ^ 2 / r))
      have hy1 := (le_max_left _ _).trans_lt hy
      have h1 := h ⟨⟨0, y⟩, one_pos.trans hy1⟩
      rw [h0] at h1
      have h2 := (div_lt_iff₀' hr).1 ((le_max_right _ _).trans_lt hy)
      simp [Complex.normSq_apply] at h1
      nlinarith
    · have h1 := h ⟨⟨-M 1 1 / M 1 0, 1⟩, one_pos⟩
      simp [Complex.normSq_apply, mul_div_cancel₀ _ h0] at h1
      nlinarith
  · have h1 : Complex.normSq (M 1 0 * w + M 1 1) =
        (M 1 0 * w.re + M 1 1) ^ 2 + M 1 0 ^ 2 * w.im ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg w.im), sq_nonneg (M 1 0 * w.re + M 1 1)]

/-- The heights above two cusps determine the position of their coordinates. -/
private theorem abs_lower_left_eq_of_heights {c₀ c₁ c₀' c₁' : SL(2, ℝ)} {F : ℍ → ℍ}
    (hF : Function.Surjective F) (h₀ : ∀ u, (c₀⁻¹ • F u).im = (c₀'⁻¹ • u).im)
    (h₁ : ∀ u, (c₁⁻¹ • F u).im = (c₁'⁻¹ • u).im) :
    |(c₁⁻¹ * c₀) 1 0| = |(c₁'⁻¹ * c₀') 1 0| := by
  refine (sq_eq_sq_iff_abs_eq_abs _ _).1 (eq_of_forall_le_iff fun r => ?_)
  rw [← forall_mul_le_one_iff, ← forall_mul_le_one_iff, hF.forall]
  simp only [h₀, h₁]

/-- The determinant of the vectors of two horocycles. -/
theorem det_cuspVector (g₀ g₁ : SL(2, ℝ)) (h₀ h₁ : ℝ) :
    det (of ![Penner.cuspVector g₀ h₀, Penner.cuspVector g₁ h₁]) =
      -((g₁⁻¹ * g₀) 1 0 / (√h₀ * √h₁)) := by
  simp [Penner.cuspVector, Matrix.det_fin_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply]
  ring

/-- **The determinant of two horocycles.**  If a geodesic crosses the horocycle of length `h₀` at
its beginning at the time `0` and the horocycle of length `h₁` at its end at the time `δ`, the
determinant of their vectors is `exp (δ / 2)`, up to sign. -/
theorem abs_det_cuspVector {γ : ℝ → ℍ} (hγ : Isometry γ) {g₀ g₁ : SL(2, ℝ)} {h₀ h₁ δ : ℝ}
    (hg₀ : Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty)
    (hg₁ : Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty) (he₀ : γ 0 ∈ liftedHorocycle g₀ h₀)
    (he₁ : γ δ ∈ liftedHorocycle g₁ h₁) :
    |det (of ![Penner.cuspVector g₀ h₀, Penner.cuspVector g₁ h₁])| = Real.exp (δ / 2) := by
  rw [mem_liftedHorocycle_iff] at he₀ he₁
  have hp₀ : 0 < 1 / h₀ := he₀ ▸ (g₀⁻¹ • γ 0).im_pos
  have hp₁ : 0 < 1 / h₁ := he₁ ▸ (g₁⁻¹ • γ δ).im_pos
  have hh₀ : 0 < h₀ := one_div_pos.1 hp₀
  have hh₁ : 0 < h₁ := one_div_pos.1 hp₁
  have hδ := Real.exp_pos δ
  have hM : (g₁⁻¹ * g₀) 1 0 ^ 2 = h₀ * h₁ * Real.exp δ := by
    refine eq_of_forall_le_iff fun r => ?_
    rw [← forall_mul_le_one_iff]
    refine ⟨fun h => ?_, fun h u => ?_⟩
    · have h1 := h (γ 0)
      rw [he₀, (Checks.SignedDistance.im_geodesic hγ hg₀ hg₁ δ 0).2, he₁, zero_sub, Real.exp_neg,
        show r * (1 / h₀ * (1 / h₁ * (Real.exp δ)⁻¹)) = r / (h₀ * h₁ * Real.exp δ) by field_simp,
        div_le_one (by positivity)] at h1
      exact h1
    · have h1 := Checks.SignedDistance.add_le_dist hγ hg₀ hg₁ δ u u
      have hu₀ := (g₀⁻¹ • u).im_pos
      have hu₁ := (g₁⁻¹ • u).im_pos
      rw [dist_self, he₀, he₁, one_div, one_div, Real.log_inv, Real.log_inv] at h1
      have h2 : h₀ * h₁ * Real.exp δ * ((g₀⁻¹ • u).im * (g₁⁻¹ • u).im) ≤ 1 := by
        rw [← Real.log_nonpos_iff (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hδ.ne', Real.log_mul hh₀.ne' hh₁.ne', Real.log_exp,
          Real.log_mul hu₀.ne' hu₁.ne']
        linarith
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h2
  refine (sq_eq_sq₀ (abs_nonneg _) (Real.exp_pos _).le).1 ?_
  rw [sq_abs, det_cuspVector, neg_sq, div_pow, hM, mul_pow, Real.sq_sqrt hh₀.le,
    Real.sq_sqrt hh₁.le, mul_div_cancel_left₀ _ (by positivity), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The determinant for two lifts of an arc over the real line. -/
private theorem abs_det_eq_of_lines (hι : Surface.IsPuncturedSurface ι g n) {p p' : ℍ → S}
    {hpA : IsFiniteAreaUniformization p} {hpA' : IsFiniteAreaUniformization p'}
    (hx : FiniteAreaSpace.mk p hpA = FiniteAreaSpace.mk p' hpA') {l l' : ℝ → ℍ} (hl : Continuous l)
    (hl' : Continuous l') (hll' : ∀ t, p (l t) = p' (l' t)) {q₀ q₁ q₀' q₁' : Puncture ι}
    {c₀ c₁ c₀' c₁' : SL(2, ℝ)} (hc₀ : IsCuspCoordinate ι p q₀ c₀)
    (hc₁ : IsCuspCoordinate ι p q₁ c₁) (hc₀' : IsCuspCoordinate ι p' q₀' c₀')
    (hc₁' : IsCuspCoordinate ι p' q₁' c₁')
    (hl₀ : Tendsto (fun t => c₀⁻¹ • l t) atBot atImInfty)
    (hl₁ : Tendsto (fun t => c₁⁻¹ • l t) atTop atImInfty)
    (hl₀' : Tendsto (fun t => c₀'⁻¹ • l' t) atBot atImInfty)
    (hl₁' : Tendsto (fun t => c₁'⁻¹ • l' t) atTop atImInfty) (H : Puncture ι → ℝ) :
    |det (of ![Penner.cuspVector c₀ (H q₀), Penner.cuspVector c₁ (H q₁)])| =
      |det (of ![Penner.cuspVector c₀' (H q₀'), Penner.cuspVector c₁' (H q₁')])| := by
  obtain ⟨h, f, hh, hhf⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 hx.symm
  have hfp : ∀ z, p (f z) = h (p' z) := fun z => (congrFun hhf z).symm
  obtain ⟨⟨Δ, hp⟩, -⟩ := id hpA
  have := t2Space_of_isPuncturedSurface hι
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hfib := hp.exists_smul_of_comp_eq (ι := ι) hι.2.1.injective
  have hinv : ∀ γ ∈ Δ, ∀ u, (ι ∘ p) (γ • u) = (ι ∘ p) u := fun _ hγ u => hp.comp_smul hγ u
  obtain ⟨F, hFp, -, hFkeep⟩ := hp.exists_lift_of_isotopicB hι hh
  have hFf : ∀ t, p (f (l' t)) = p (F (l t)) := fun t => by rw [hfp, hFp, hll']
  obtain ⟨d, hd, hd0⟩ := (hp.2.2.2 (f (l' 0)) (F (l 0))).1 (hFf 0)
  have hlift : (fun t => d • f (l' t)) = fun t => F (l t) :=
    cov.eq_of_comp_eq ((continuous_const_smul d).comp (f.continuous.comp hl'))
      (F.continuous.comp hl) (funext fun t => by
        simp only [Function.comp_apply, hp.apply_smul hd, hFf]) 0 hd0
  have main : ∀ {q q' : Puncture ι} {c c' : SL(2, ℝ)} {L : Filter ℝ} [L.NeBot],
      IsCuspCoordinate ι p q c → IsCuspCoordinate ι p' q' c' →
      Tendsto (fun t => c⁻¹ • l t) L atImInfty → Tendsto (fun t => c'⁻¹ • l' t) L atImInfty →
      q = q' ∧ ∀ u : ℍ, (c⁻¹ • d • f u).im = (c'⁻¹ • u).im := by
    intro q q' c c' L _ hc hc' hlc hlc'
    obtain ⟨e, he, him⟩ := hc'.exists_of_isometry hι hh f.isometry hfp
    have hC := hc.isCuspChart hp hι hpA
    have hC' := (he.isCuspChart hp hι hpA).translate hinv hd
    have h1 : Tendsto (fun t => c⁻¹ • F (l t)) L atImInfty :=
      tendsto_smul_of_keeps (hFkeep q.1 q.2 c hC) hlc
    have h2 : Tendsto (fun t => (d * e)⁻¹ • F (l t)) L atImInfty := by
      refine atImInfty_basis.tendsto_right_iff.2 fun A _ =>
        (atImInfty_basis.tendsto_right_iff.1 hlc' A trivial).mono fun t ht => ?_
      rw [← congrFun hlift, mul_inv_rev, mul_smul, inv_smul_smul]
      simpa [him] using ht
    obtain ⟨heq, hheights⟩ := hC.heights_eq hC' (comp_ne_of_notMem_range q.2) hfib hinv h1 h2
    refine ⟨Subtype.ext heq, fun u => ?_⟩
    rw [← hheights, mul_inv_rev, mul_smul, inv_smul_smul, him]
  obtain ⟨rfl, hm₀⟩ := main hc₀ hc₀' hl₀ hl₀'
  obtain ⟨rfl, hm₁⟩ := main hc₁ hc₁' hl₁ hl₁'
  rw [det_cuspVector, det_cuspVector, abs_neg, abs_neg, abs_div, abs_div,
    abs_lower_left_eq_of_heights ((MulAction.surjective d).comp f.surjective) hm₀ hm₁]

/-- **Two lifts of an arc.**  For two uniformisations of one point of Teichmüller space and one
choice of horocycles, the vectors at the ends of the lifts of an arc have the same determinant, up
to sign. -/
theorem abs_det_eq_of_lifts (hι : Surface.IsPuncturedSurface ι g n) {p p' : ℍ → S}
    {hpA : IsFiniteAreaUniformization p} {hpA' : IsFiniteAreaUniformization p'}
    (hx : FiniteAreaSpace.mk p hpA = FiniteAreaSpace.mk p' hpA') {l l' : ℝ → ℍ}
    (hl : ContinuousOn l (Ioo 0 1)) (hl' : ContinuousOn l' (Ioo 0 1))
    (hll' : ∀ t ∈ Ioo (0 : ℝ) 1, p (l t) = p' (l' t)) {q₀ q₁ q₀' q₁' : Puncture ι}
    {c₀ c₁ c₀' c₁' : SL(2, ℝ)} (hc₀ : IsCuspCoordinate ι p q₀ c₀)
    (hc₁ : IsCuspCoordinate ι p q₁ c₁) (hc₀' : IsCuspCoordinate ι p' q₀' c₀')
    (hc₁' : IsCuspCoordinate ι p' q₁' c₁')
    (hl₀ : Tendsto (fun t => c₀⁻¹ • l t) (𝓝[>] 0) atImInfty)
    (hl₁ : Tendsto (fun t => c₁⁻¹ • l t) (𝓝[<] 1) atImInfty)
    (hl₀' : Tendsto (fun t => c₀'⁻¹ • l' t) (𝓝[>] 0) atImInfty)
    (hl₁' : Tendsto (fun t => c₁'⁻¹ • l' t) (𝓝[<] 1) atImInfty) (H : Puncture ι → ℝ) :
    |det (of ![Penner.cuspVector c₀ (H q₀), Penner.cuspVector c₁ (H q₁)])| =
      |det (of ![Penner.cuspVector c₀' (H q₀'), Penner.cuspVector c₁' (H q₁')])| := by
  have hσ : ∀ t : ℝ, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hσ₀ : Tendsto Real.sigmoid atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atBot, Eventually.of_forall fun t => (hσ t).1⟩
  have hσ₁ : Tendsto Real.sigmoid atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atTop, Eventually.of_forall fun t => (hσ t).2⟩
  exact abs_det_eq_of_lines hι hx (hl.comp_continuous continuous_sigmoid hσ)
    (hl'.comp_continuous continuous_sigmoid hσ) (fun t => hll' _ (hσ t)) hc₀ hc₁ hc₀' hc₁'
    (hl₀.comp hσ₀) (hl₁.comp hσ₁) (hl₀'.comp hσ₀) (hl₁'.comp hσ₁) H

/-- **A simple arc over the unit interval.**  A set with the signed length `δ` is the image of an
injective arc over `(0, 1)` with a lift for which the determinant of the vectors at the ends is
`exp (δ / 2)`, up to sign. -/
theorem exists_lift_of_hasSignedLength {x : DecoratedSpace ι} {A : Set S} {δ : ℝ}
    (h : DecoratedSpace.HasSignedLength x A δ) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (l : ℝ → ℍ) (q₀ q₁ : Puncture ι)
      (g₀ g₁ : SL(2, ℝ)), FiniteAreaSpace.mk p hp = x.forget ∧ ContinuousOn l (Ioo 0 1) ∧
      InjOn (fun t => p (l t)) (Ioo 0 1) ∧ (fun t => p (l t)) '' Ioo 0 1 = A ∧
      IsCuspCoordinate ι p q₀ g₀ ∧ IsCuspCoordinate ι p q₁ g₁ ∧
      Tendsto (fun t => g₀⁻¹ • l t) (𝓝[>] 0) atImInfty ∧
      Tendsto (fun t => g₁⁻¹ • l t) (𝓝[<] 1) atImInfty ∧
      |det (of ![Penner.cuspVector g₀ (x.horocycleLength q₀),
        Penner.cuspVector g₁ (x.horocycleLength q₁)])| = Real.exp (δ / 2) := by
  obtain ⟨p, hp, a, l, γ, g₀, g₁, q₀, q₁, hx, ha, rfl, hl, hg₀, hg₁, hγ, hl₀, hl₁, hγ₀, hγ₁, he₀,
    he₁⟩ := h
  let L : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t)
  have hL : ContinuousOn L (Ioo 0 1) := fun t ht => by
    have h0 : t ≠ 0 := ht.1.ne'
    have h1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    exact ((continuousAt_id.log h0).sub
      ((continuousAt_const.sub continuousAt_id).log h1)).continuousWithinAt
  have hL₀ : Tendsto L (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 - t)) (𝓝[>] 0) (𝓝 (-Real.log (1 - 0))) :=
      ((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg.tendsto.mono_left
        nhdsWithin_le_nhds
    exact Real.tendsto_log_nhdsGT_zero.atBot_add h1
  have hL₁ : Tendsto L (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0
        (sub_self _)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => sub_pos.2 (show t < 1 from ht)⟩
    exact (tendsto_neg_atBot_atTop.comp (hL₀.comp h1)).congr fun t => by simp [L]
  have hσ : ∀ s, L (Real.sigmoid s) = s := fun s => by
    simp only [L]
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
      Real.log_mul (Real.sigmoid_pos s).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hinj : InjOn L (Ioo 0 1) := by
    rw [← Real.range_sigmoid]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ e
    rw [hσ, hσ] at e
    rw [e]
  have hsurj : L '' Ioo 0 1 = univ := by
    rw [← Real.range_sigmoid, ← range_comp]
    exact eq_univ_of_forall fun s => ⟨s, hσ s⟩
  refine ⟨p, hp, fun t => l (L t), q₀, q₁, g₀, g₁, hx, l.continuous.comp_continuousOn hL, ?_, ?_,
    hg₀, hg₁, hl₀.comp hL₀, hl₁.comp hL₁, abs_det_cuspVector hγ hγ₀ hγ₁ he₀ he₁⟩
  · simp only [hl]
    exact ha.injective.comp_injOn hinj
  · simp only [hl]
    rw [← image_image, hsurj, image_univ]

end Published2.ArcLifts
