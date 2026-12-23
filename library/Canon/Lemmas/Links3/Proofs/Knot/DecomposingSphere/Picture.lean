import Canon.Lemmas.Knot.SumPrinciple.GermAdjust
import Canon.Lemmas.Knot.SumPrinciple.LevelPush
import Canon.Lemmas.Links3.Proofs.Knot.DecomposingSphere.Carried
import Canon.Lemmas.Links3.Proofs.Knot.DecomposingSphere.Isotopies

/-!
# Pictures of a knot that a sphere cuts

A knot that crosses a sphere twice is carried by an isotopy of the 3-sphere to a knot that crosses
the plane twice, and there runs along the unit circle.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Published3.Links.DecomposingSphere

open Knot Manifold

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {j k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The knot `k`, which crosses the plane from one side to the other where `cos t = 0`, is a picture
of the knot `j` and the sphere `S`: an isotopy of the 3-sphere takes the plane to `S` and `k`
to `j`. -/
def IsPicture (S : Set (EuclideanSpace ℝ (Fin 3)))
    (j k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  (∀ t, Real.cos t < 0 → k 0 t 0 < 0) ∧ (∀ t, 0 < Real.cos t → 0 < k 0 t 0) ∧
    ∃ P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl P ∧
        P '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} = stereoInv '' S ∧
          ∀ t, P (stereoInv (k 0 t)) = stereoInv (j 0 t)

/-- A picture may be moved along the plane. -/
theorem IsPicture.exists_move (h : IsPicture S j k)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : ContDiff ℝ ∞ T)
    (hTi : Injective T) (hTd : ∀ x, 0 < (fderiv ℝ T x).det)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hTC : ∀ x, x ∉ C → T x = x)
    (hT0 : ∀ x, T x 0 = 0 ↔ x 0 = 0) (hTp : ∀ x, 0 < T x 0 ↔ 0 < x 0) :
    ∃ k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, k' 0 t = T (k 0 t)) ∧
      IsPicture S j k' := by
  obtain ⟨hn, hp, P, hP, hPS, hPk⟩ := h
  obtain ⟨k', hk', -⟩ := Link.exists_comp_isotopic_of_det_pos hT hTi hTd k
  obtain ⟨Q, hQ, hQT, hQp⟩ := exists_isSmoothlyIsotopicRefl_of_compact hT hTi hTd hC hTC
  have hQ0 : ∀ x, (Q x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ↔ (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    fun x => by
      rcases eq_spherePole_or_exists_stereoInv x with rfl | ⟨y, rfl⟩
      · rw [hQp]
      · rw [hQT, stereoInv_apply_zero_eq_zero_iff, stereoInv_apply_zero_eq_zero_iff, hT0]
  refine ⟨k', fun t => hk' 0 t, fun t ht => ?_, fun t ht => ?_, Q.symm.trans P, hQ.symm.trans hP,
    ?_, fun t => ?_⟩
  · rw [hk']
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => (hn t ht).ne ((hT0 _).1 h)
    exact (hn t ht).not_gt ((hTp _).1 h)
  · rw [hk']
    exact (hTp _).2 (hp t ht)
  · rw [image_symm_trans hQ0, hPS]
  · rw [hk', ← hQT]
    exact (congrArg P (Q.symm_apply_apply _)).trans (hPk t)

/-- A curve that crosses the plane with the unit circle does so in the same direction. -/
theorem mul_deriv_pos {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : Real.cos t₀ = 0)
    (hn : ∀ t, Real.cos t < 0 → f t < 0) (hp : ∀ t, 0 < Real.cos t → 0 < f t) (h0 : f t₀ = 0)
    (hd : deriv f t₀ ≠ 0) : 0 < deriv f t₀ * -Real.sin t₀ := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have h2 := hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_cos t₀)
  refine lt_of_le_of_ne (ge_of_tendsto (h1.mul h2) (.of_forall fun t => ?_))
    (mul_ne_zero hd (neg_ne_zero.2 fun h => ?_)).symm
  · rw [slope_def_field, slope_def_field, h0, ht₀, sub_zero, sub_zero, div_mul_div_comm]
    refine div_nonneg ?_ (mul_self_nonneg _)
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · exact (mul_pos_of_neg_of_neg (hn t h) h).le
    · rw [h, mul_zero]
    · exact (mul_pos (hp t h) h).le
  · have := Real.sin_sq_add_cos_sq t₀
    rw [h, ht₀] at this
    norm_num at this

/-- The knot of a picture crosses the plane. -/
theorem IsPicture.deriv_ne_zero (h : IsPicture S j k)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S (j 0) τ)
    {t : ℝ} (ht : Real.cos t = 0) : k 0 t 0 = 0 ∧ deriv (fun s => k 0 s 0) t ≠ 0 := by
  obtain ⟨-, -, P, hP, hPS, hPk⟩ := h
  obtain ⟨g, q, -, hgP, hqP, hg, -, -, hgS⟩ := exists_reading P hP hPS
  have hk : ∀ t, k 0 t ≠ q := fun t h => stereoInv_ne_spherePole (j 0 t) (by rw [← hPk, h, hqP])
  have hgk : ∀ t, g (k 0 t) = j 0 t := fun t => stereoInv_injective (by rw [hgP _ (hk t), hPk])
  refine ⟨(hgS _ (hk t)).1 (by rw [hgk]; exact (hτ.mem_iff t).2 ht), ?_⟩
  exact deriv_apply_zero_ne_zero_of_isFramedChart (a := q) (b := q) (by rwa [pair_eq_singleton])
    (fun x hx => hgS x (by simpa using hx)) hτ (fun t => by simpa using hk t) hgk t ht

/-- At a crossing on the unit circle the knot of a picture may be bent onto the circle. -/
theorem IsPicture.exists_bend (h : IsPicture S j k)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S (j 0) τ)
    {t₀ : ℝ} (ht₀ : Real.cos t₀ = 0) (hk : k 0 t₀ = unknotCurve t₀) :
    ∃ k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsPicture S j k' ∧
      (∀ᶠ t in 𝓝 t₀, k' 0 t = unknotCurve t) ∧
        ∀ t, k 0 t ∉ closedBall (unknotCurve t₀) 1 → k' 0 t = k 0 t := by
  obtain ⟨h0, hd⟩ := h.deriv_ne_zero hτ ht₀
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hℓ : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ c →
      ℓ (deriv c t₀) = deriv (fun s => c s 0) t₀ := fun hc =>
    (ℓ.hasFDerivAt.comp_hasDerivAt t₀ (hc.differentiable (by simp) t₀).hasDerivAt).deriv.symm
  obtain ⟨T, hT, hTk⟩ := GermAdjust.exists_isAdjust_germ ℓ (k.contDiff 0) (unknot.contDiff 0) hk
    (by
      rw [hℓ (k.contDiff 0), hℓ (unknot.contDiff 0),
        show (fun s => unknot 0 s 0) = Real.cos from funext unknotCurve_apply_zero,
        Real.deriv_cos]
      exact mul_deriv_pos ht₀ h.1 h.2.1 h0 hd) one_pos
  rw [show ℓ (k 0 t₀) = 0 from h0, hk] at hT
  obtain ⟨k', hk', hp⟩ := h.exists_move hT.contDiff T.injective hT.det_pos
    (isCompact_closedBall _ _) hT.eq_self hT.eq_iff hT.lt_iff
  refine ⟨k', hp, ?_, fun t ht => (hk' t).trans (hT.eq_self _ ht)⟩
  filter_upwards [hTk] with t ht
  rw [hk', ht]
  rfl

/-- A crossing of the knot of a picture may be moved inside the plane. -/
theorem IsPicture.exists_push (h : IsPicture S j k) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hc : IsPreconnected Ω) {t₀ : ℝ} (ht₀ : k 0 t₀ 0 = 0) (h₀ : planeCoord (k 0 t₀) ∈ Ω) {z : ℂ}
    (hz : z ∈ Ω) :
    ∃ k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsPicture S j k' ∧ k' 0 t₀ = levelPoint 0 z ∧
      ∀ t, k 0 t 0 = 0 → planeCoord (k 0 t) ∉ Ω → k' 0 t = k 0 t := by
  obtain ⟨Ψ, K, hΨ, hi, hd, hneg, h0, hK, hKΩ, hfix, -, hmove⟩ :=
    exists_levelPush (a := 0) hΩ hc isOpen_univ (fun _ _ => mem_univ _) h₀ hz
  obtain ⟨k', hk', hp⟩ := h.exists_move hΨ hi hd hK hfix h0 fun x => by
    rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq, hneg, h0]
  refine ⟨k', hp, ?_, fun t ht htΩ => (hk' t).trans (hfix _ fun h => htΩ ((hKΩ h).2 ht))⟩
  rw [hk', ← hmove, ← ht₀, levelPoint_planeCoord]

/-- The knot of a picture may be taken to run along the unit circle near the crossings. -/
theorem IsPicture.exists_circle (h : IsPicture S j k)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S (j 0) τ) :
    ∃ k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsPicture S j k' ∧
      ∃ η > 0, ∀ t, |Real.cos t| < η → k' 0 t = unknotCurve t := by
  have h₁ : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have h₂ : Real.cos (-(Real.pi / 2)) = 0 := by simp
  have hc₁ : unknotCurve (Real.pi / 2) = levelPoint 0 1 := by
    ext i
    fin_cases i <;> simp [unknotCurve, levelPoint]
  have hc₂ : unknotCurve (-(Real.pi / 2)) = levelPoint 0 (-1) := by
    ext i
    fin_cases i <;> simp [unknotCurve, levelPoint]
  obtain ⟨k₁, hp₁, hk₁, -⟩ := h.exists_push isOpen_univ isPreconnected_univ
    (h.deriv_ne_zero hτ h₁).1 (mem_univ _) (mem_univ 1)
  have h0 : ∀ t, Real.cos t = 0 → k₁ 0 t 0 = 0 := fun t ht => (hp₁.deriv_ne_zero hτ ht).1
  obtain ⟨k₂, hp₂, hk₂, hk₂'⟩ := hp₁.exists_push (isOpen_compl_singleton (x := (1 : ℂ)))
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected (h0 _ h₂)
    (fun h => by
      have h3 : k₁ 0 (-(Real.pi / 2)) = k₁ 0 (Real.pi / 2) := by
        rw [hk₁, ← levelPoint_planeCoord (k₁ 0 (-(Real.pi / 2))), h0 _ h₂, h]
      obtain ⟨-, n, hn⟩ := k₁.injective h3
      have h4 : (-1 : ℝ) = n * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have h5 : (-1 : ℤ) = n * 2 := by exact_mod_cast h4
      omega) (z := -1) (by simp; norm_num)
  have hfar : ∀ x y : EuclideanSpace ℝ (Fin 3), 1 < |x 1 - y 1| → x ∉ closedBall y 1 :=
    fun x y hxy h => (hxy.trans_le (PiLp.norm_apply_le (x - y) 1)).not_ge
      (mem_closedBall_iff_norm.1 h)
  obtain ⟨k₃, hp₃, hk₃, hk₃'⟩ := hp₂.exists_bend hτ h₁ ((hk₂' _ (h0 _ h₁) (by simp [hk₁])).trans
    (hk₁.trans hc₁.symm))
  obtain ⟨k₄, hp₄, hk₄, hk₄'⟩ := hp₃.exists_bend hτ h₂ ((hk₃' _ (hfar _ _ (by
    rw [hk₂, hc₁]
    norm_num [levelPoint]))).trans (hk₂.trans hc₂.symm))
  have hk₅ : ∀ᶠ t in 𝓝 (Real.pi / 2), k₄ 0 t = unknotCurve t := by
    filter_upwards [hk₃, Real.continuous_sin.continuousAt.eventually
      (lt_mem_nhds (show 0 < Real.sin (Real.pi / 2) by simp))] with t ht ht'
    rw [← ht]
    refine hk₄' t (hfar _ _ ?_)
    rw [ht, hc₂]
    exact lt_abs.2 (Or.inl (by simpa [levelPoint, unknotCurve] using ht'))
  refine ⟨k₄, hp₄, exists_pos_forall_abs_cos_lt (fun t => ?_) fun t ht => ?_⟩
  · rw [k₄.periodic 0, periodic_unknotCurve]
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, t - m * (2 * Real.pi) = Real.pi / 2 ∨
        t - m * (2 * Real.pi) = -(Real.pi / 2) := by
      obtain ⟨n, rfl⟩ := Real.cos_eq_zero_iff.1 ht
      obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
      · exact ⟨m, Or.inl (by push_cast; ring)⟩
      · exact ⟨m + 1, Or.inr (by push_cast; ring)⟩
    have h3 : ∀ᶠ s in 𝓝 (t - m * (2 * Real.pi)), k₄ 0 s = unknotCurve s := by
      rcases hm with h | h <;> rw [h]
      exacts [hk₅, hk₄]
    filter_upwards [((continuous_sub_right _).tendsto t).eventually h3] with s hs
    rwa [(k₄.periodic 0).sub_int_mul_eq m, periodic_unknotCurve.sub_int_mul_eq m] at hs

/-- A knot that a presented sphere cuts has a picture. -/
theorem exists_isPicture (hS : IsPresentedSphere S)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S (j 0) τ) :
    ∃ k, IsPicture S j k := by
  obtain ⟨P, hP, hPS, ha, hb⟩ := exists_image_plane hS (stereoInv (j 0 (Real.pi / 2)))
    (stereoInv (j 0 (3 * Real.pi / 2)))
  have hpole : ∀ t, P spherePole ≠ stereoInv (j 0 t) := fun t h => by
    have h1 : j 0 t ∈ S := by
      rw [← stereoInv_injective.mem_set_image, ← h, ← hPS]
      exact ⟨spherePole, by simp [spherePole], rfl⟩
    rcases apply_eq_or_eq_of_cos_eq_zero j ((hτ.mem_iff t).1 h1) with h2 | h2 <;> rw [h2] at h
    exacts [ha h, hb h]
  obtain ⟨g, q, -, hgP, hqP, hg, hgi, hgd, hgS⟩ := exists_reading P hP hPS
  obtain ⟨k, hkq, hk⟩ := Link.exists_comp_eq_of_forall_mem_image isOpen_compl_singleton hg hgi
    (fun x hx => (hgd x hx).ne') j fun i t => by
      rw [Subsingleton.elim i 0]
      rcases eq_spherePole_or_exists_stereoInv (P.symm (stereoInv (j 0 t))) with h | ⟨x, hx⟩
      · exact absurd (by rw [← h, P.apply_symm_apply]) (hpole t)
      · have hx' : P (stereoInv x) = stereoInv (j 0 t) := by rw [hx, P.apply_symm_apply]
        have hxq : x ≠ q := fun h => stereoInv_ne_spherePole (j 0 t) (by rw [← hx', h, hqP])
        exact ⟨x, hxq, stereoInv_injective (by rw [hgP x hxq, hx'])⟩
  have hPk : ∀ t, P (stereoInv (k 0 t)) = stereoInv (j 0 t) := fun t => by
    rw [← hgP _ (hkq 0 t), hk]
  have hk0 : ∀ t, k 0 t 0 = 0 ↔ Real.cos t = 0 := fun t => by
    rw [← hgS _ (hkq 0 t), hk, hτ.mem_iff]
  rcases lt_or_gt_of_ne (deriv_apply_zero_ne_zero_of_isFramedChart (a := q) (b := q)
    (by rwa [pair_eq_singleton]) (fun x hx => hgS x (by simpa using hx)) hτ
    (fun t => by simpa using hkq 0 t) (hk 0) (Real.pi / 2) Real.cos_pi_div_two) with hd | hd
  · obtain ⟨h1, h2⟩ := forall_neg_pos_of_deriv_neg (contDiff_apply_zero k).continuous
      (periodic_apply_zero k) hk0 hd
    exact ⟨k, h1, h2, P, hP, hPS, hPk⟩
  -- the other direction: a half turn exchanges the sides of the plane
  · obtain ⟨h1, h2⟩ := forall_pos_neg_of_deriv_pos (contDiff_apply_zero k).continuous
      (periodic_apply_zero k) hk0 hd
    obtain ⟨H, hH, hHx⟩ := exists_turn (show (0 : Fin 4) ≠ 1 by decide) Real.pi
    have hHr : ∀ x, H (stereoInv x) = stereoInv (rotZ Real.pi x) := fun x => by
      have h3 : ‖rotZ Real.pi x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [rotZ_pi]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      refine Subtype.ext ((hHx _).trans ?_)
      ext i
      rw [InnerProductGeometry.coordRotation_apply, stereoInv_apply, stereoInv_apply, h3, rotZ_pi]
      fin_cases i <;> simp [neg_div]
    obtain ⟨k', hk', -⟩ := Link.exists_comp_isotopic_of_det_pos (rotZ Real.pi).contDiff
      (LeftInverse.injective (rotZ_neg_rotZ Real.pi))
      (fun x => by rw [ContinuousLinearMap.fderiv, det_rotZ_pi]; exact one_pos) k
    refine ⟨k', fun t ht => ?_, fun t ht => ?_, H.symm.trans P, hH.symm.trans hP, ?_, fun t => ?_⟩
    · rw [hk', rotZ_pi]
      simpa using h1 t ht
    · rw [hk', rotZ_pi]
      simpa using h2 t ht
    · rw [image_symm_trans fun x => ?_, hPS]
      rw [hHx, InnerProductGeometry.coordRotation_apply]
      simp
    · rw [hk', ← hHr]
      exact (congrArg P (H.symm_apply_apply _)).trans (hPk t)

end Published3.Links.DecomposingSphere
