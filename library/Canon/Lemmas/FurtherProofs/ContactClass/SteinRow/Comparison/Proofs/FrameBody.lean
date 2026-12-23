/-
The body of the surface of a surgery on a binding has a column.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnLevels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.FrameTurn

/-!
# The tube with tunnels of a surgery on a binding as a body with a column

The tube with tunnels whose boundary is the surface of a surgery on a binding consists of the tube
and of parts of the columns over the page.  So a level function of it is one of a body about the
binding, for a disc that is the rest of the page.

## Main result

* `FurtherProofs.ContactClass.BookFrame.exists_isColumnBody`
-/

open Set Function Filter Metric HeegaardFloer Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery FarFloer.LensSpace
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- If a function is not positive where another one is positive, then at a common zero, where its
differential does not vanish, it grows in the directions in which the other one decreases. -/
theorem fderiv_pos_of_fderiv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (hf0 : fderiv ℝ f p ≠ 0) (hfp : f p = 0)
    (hg : DifferentiableAt ℝ g p) (hgp : g p = 0) (h : ∀ q, 0 < g q → f q ≤ 0) {v : E}
    (hv : fderiv ℝ g p v < 0) : 0 < fderiv ℝ f p v := by
  have h1 := neg_of_forall_nonpos hf0
    (isOpen_lt continuous_const (fderiv ℝ g p).continuous : IsOpen {w | 0 < fderiv ℝ g p w})
    (fun w hw => ?_) (v := -v) (by simpa using hv)
  · rw [map_neg] at h1
    linarith
  · have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hF : HasDerivAt (fun t : ℝ => f (p + t • w)) (fderiv ℝ f p w) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => p + t • w) (0 : ℝ)
        (by simpa using hf.hasFDerivAt) hline
    have hG : HasDerivAt (fun t : ℝ => g (p + t • w)) (fderiv ℝ g p w) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => p + t • w) (0 : ℝ)
        (by simpa using hg.hasFDerivAt) hline
    refine neg_nonneg.1 (nonneg_of_hasDerivAt hF.neg (by simpa using hfp) ?_)
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 hG).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)
    filter_upwards [h2.eventually_const_lt (show 0 < fderiv ℝ g p w from hw), self_mem_nhdsWithin]
      with t ht ht0
    refine neg_nonneg.2 (h _ ?_)
    rw [zero_add, zero_smul, add_zero, hgp, sub_zero, smul_eq_mul] at ht
    exact (pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 ht0)

/-- On the side of a tunnel the defining function of the model grows away from the page. -/
theorem exists_fderiv_modelDefect {q : E3} (hq : q ∈ tunnelSide) :
    DifferentiableAt ℝ modelDefect q ∧
      ∃ a > 0, fderiv ℝ modelDefect q (EuclideanSpace.single 0 1) = a * q 0 := by
  have hψ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd : DifferentiableAt ℝ modelDefect q := by
    unfold modelDefect
    fun_prop
  refine ⟨hd, 4 * deriv Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2), ?_, ?_⟩
  · obtain ⟨hz, h0⟩ := hq
    have hz2 := (sq_lt_one_iff_abs_lt_one (q 2)).2 hz
    rw [modelDefect] at h0
    refine mul_pos four_pos (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos
      (not_le.1 fun h => ?_) (not_le.1 fun h => ?_))
    · rw [Real.smoothTransition.zero_of_nonpos h] at h0
      linarith [sq_nonneg (q 2)]
    · rw [Real.smoothTransition.one_of_one_le h] at h0
      linarith
  · have h1 : HasDerivAt (fun t : ℝ => (q 0 + t) ^ 2 + q 1 ^ 2) (2 * q 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).pow 2).add_const (q 1 ^ 2)
    have h2 := ((((hψ ((q 0 + 0) ^ 2 + q 1 ^ 2)).hasDerivAt.comp (0 : ℝ) h1).const_sub 1).const_mul
      2).const_sub (1 - q 2 ^ 2)
    have h3 : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add q
    have h4 := HasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => q + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (0 : ℝ)
      (by simpa using hd.hasFDerivAt) h3
    refine (h4.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))).trans ?_
    · simp [modelDefect]
    · rw [add_zero]
      ring

namespace BookFrame

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ}

/-- The reversed tube has the same body. -/
theorem tunnelBody_backTube (B : BookFrame S) :
    tunnelBody (backTube B.tube) B.tunnel = tunnelBody B.tube B.tunnel := by
  rw [tunnelBody, tunnelBody, closedTube_backTube]

/-- A function that is negative off the tube with tunnels grows at its zeros on the side of a tunnel
when the pages turn towards the middle page of the tunnel. -/
theorem exists_hasDerivAt_turn (B : BookFrame S) {k : X.carrier → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {i : Fin B.number} {q : E3}
    (hk2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (B.tunnel i q) ≠ 0)
    (hk0 : ∀ y ∉ tunnelBody B.tube B.tunnel, k y < 0) (hq : q ∈ tunnelSide)
    (h0 : k (B.tunnel i q) = 0) {σ : ℝ} (hσ : σ * q 0 < 0) :
    ∃ a > 0, HasDerivAt (fun s : ℝ => k (B.turn (σ * s) (B.tunnel i q))) a 0 := by
  have hT := B.isPageTunnels
  obtain ⟨hd, a, ha, hda⟩ := exists_fderiv_modelDefect hq
  have hφ := (hT.isTunnelCharts.1 i).1 q
  have hφd := hφ.contMDiffAt.mdifferentiableAt (by simp)
  have hkd := hk.mdifferentiableAt (x := B.tunnel i q) (by simp)
  have hf : DifferentiableAt ℝ (k ∘ B.tunnel i) q :=
    mdifferentiableAt_iff_differentiableAt.1 (hkd.comp q hφd)
  have hf0 : fderiv ℝ (k ∘ B.tunnel i) q ≠ 0 := fun h => hk2 (by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective v
    rw [← mfderiv_eq_fderiv] at h
    exact (mfderiv_comp_apply q hkd hφd w).symm.trans (DFunLike.congr_fun h w))
  have hpos := fderiv_pos_of_fderiv_neg hf hf0 h0 hd hq.2 (fun p hp => (hk0 _
    fun hm => not_le.2 hp (mem_tunnelModel_iff.1
      ((Set.ext_iff.1 (preimage_tunnelBody hT.isTunnelCharts i) p).1 hm))).le)
    (v := σ • EuclideanSpace.single 0 1) (by
      rw [map_smul, hda, smul_eq_mul]
      nlinarith)
  have hcos := Real.cos_arctan_pos (q 0)
  have h1 : HasDerivAt (fun s : ℝ => Real.arctan (q 0) + σ * s) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add (Real.arctan (q 0))
  have h2 := HasDerivAt.comp (h := fun s : ℝ => Real.arctan (q 0) + σ * s) (0 : ℝ)
    (by simpa using Real.hasDerivAt_tan hcos.ne') h1
  have h3 := ((h2.sub_const (q 0)).smul_const (EuclideanSpace.single (0 : Fin 3)
    (1 : ℝ))).const_add q
  have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf.hasFDerivAt) h3
  refine ⟨_, ?_, h4.congr_of_eventuallyEq ?_⟩
  · rw [mul_smul, map_smul]
    exact mul_pos (by positivity) hpos
  · have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), Real.arctan (q 0) + σ * s ∈ Ioo (-(π / 2)) (π / 2) :=
      h1.continuousAt.eventually_mem (Ioo_mem_nhds
        (by simpa using Real.neg_pi_div_two_lt_arctan (q 0))
        (by simpa using Real.arctan_lt_pi_div_two (q 0)))
    filter_upwards [h5] with s hs
    have h6 : B.tunnel i (q + (Real.tan (Real.arctan (q 0) + σ * s) - q 0) •
        EuclideanSpace.single 0 1) = B.turn (σ * s) (B.tunnel i q) := by
      simp [pageTunnel, ← hT.turn_add, Real.arctan_tan hs.1 hs.2, add_comm (σ * s)]
    exact congrArg k h6.symm

/-- The columns over the page off the tunnels lie in the exterior. -/
theorem turn_mem_tunnelExterior (B : BookFrame S) {x : X.carrier}
    (hx : x ∈ cutPage ρ B.tube \ pageProfile B.strip) {s : ℝ} (hs : s ∈ Ioo (-π) π) :
    B.turn s x ∈ tunnelExterior B.tube B.tunnel := by
  have := X.t2Space
  have hT := B.isPageTunnels
  rw [hT.tunnelExterior_eq]
  refine ⟨fun hm => hx.1.2 ((hT.turn_mem_tube_iff _ _).1.1 hm), fun hm => hx.2 ?_⟩
  obtain ⟨i, v, ⟨hv1, hv2⟩, e⟩ := mem_iUnion.1 hm
  have h1 := congrArg ρ e
  rw [hT.angle_turn hx.1.1 (notMem_binding hx.1.2), pageTunnel,
    hT.angle_turn (hT.mem_page i _).1 (hT.mem_page i _).2, neg_inj] at h1
  have h2 := congrArg Complex.arg h1
  rw [Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan (v 0), Real.pi_pos])
    (by linarith [Real.arctan_lt_pi_div_two (v 0), Real.pi_pos]), Circle.arg_exp hs.1 hs.2.le] at h2
  rw [← h2] at e
  exact (B.turn _).injective e ▸ mem_iUnion.2 ⟨i, _, ⟨hv1, by nlinarith [sq_nonneg (v 0)]⟩, rfl⟩

/-- **The tube with tunnels is a body with a column**, for the tube of a radius a little larger:
each level function of it is one of a body about the binding, whose disc in the page is the rest of
the page off the tunnels. -/
theorem exists_isColumnBody (B : BookFrame S)
    {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hH : ∀ t, ⇑(H t) = B.turn t)
    (h : IsSmoothTurn ρ B.tube H) {g : ℂ → X.carrier} (hg : IsPageChart K ρ g)
    (hg1 : g '' closedBall 0 1 = cutPage ρ B.tube \ pageProfile B.strip) {k : X.carrier → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hk0 : ∀ y, k y < 0 ↔ y ∉ tunnelBody (backTube B.tube) B.tunnel)
    (hk1 : ∀ y, k y ≤ 0 ↔ y ∈ tunnelExterior (backTube B.tube) B.tunnel)
    (hk2 : ∀ y, k y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y ≠ 0) :
    ∃ (c : ℝ) (hc : c ≠ 0), 1 < c ∧ c ≤ 3 / 2 ∧ IsSmoothTurn ρ (B.tube.scale c hc) H ∧
      IsColumnBody ρ (B.tube.scale c hc) H g c⁻¹ k := by
  have := X.t2Space
  have hT := B.isPageTunnels
  have hext : tunnelExterior (backTube B.tube) B.tunnel = tunnelExterior B.tube B.tunnel := by
    rw [tunnelExterior, tunnelExterior, tunnelBody_backTube]
  simp only [tunnelBody_backTube] at hk0
  simp only [hext, hT.tunnelExterior_eq] at hk1
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → g z ∈ cutPage ρ B.tube \ pageProfile B.strip := fun z hz =>
    hg1 ▸ mem_image_of_mem g (mem_closedBall_zero_iff.2 hz)
  -- the centre of the disc is off the tube
  have hcen : g 0 ∉ B.tube.closedTube := fun hm => by
    have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    rw [← B.tube.closure_openTube] at hm
    obtain ⟨_, ⟨p, hp, rfl⟩, hpT⟩ := mem_closure_iff.1 hm _
      ((h.isLocalDiffeomorph_turnBox hg).isOpenMap _ ho)
      ⟨(0, 0), by simp, by simp [turnBox, h.turn_zero]⟩
    rw [turnBox, hH, (hT.turn_mem_tube_iff _ _).1] at hpT
    exact (hdisc _ (le_of_lt hp)).1.2 hpT
  obtain ⟨c, hc1, hc2, hcg⟩ : ∃ c : ℝ, 1 < c ∧ c ≤ 3 / 2 ∧ ∀ t (w : ℂ), ‖w‖ ≤ c →
      B.tube 0 (t, w) ≠ g 0 := by
    by_cases he : ∃ t w, B.tube 0 (t, w) = g 0
    · obtain ⟨t, w, he⟩ := he
      have hw : 1 < ‖w‖ := not_le.1 fun hw => hcen
        (he ▸ (apply_mem_closedTube_iff B.tube (t, w)).2 hw)
      obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hw (by norm_num : (1 : ℝ) < 3 / 2))
      refine ⟨c, hc1, (hc2.trans_le (min_le_right _ _)).le, fun t' w' hw' e => ?_⟩
      rw [(B.tube.injective (e.trans he.symm)).2.1] at hw'
      exact (hw'.trans_lt (hc2.trans_le (min_le_left _ _))).false
    · exact ⟨3 / 2, by norm_num, le_rfl, fun t w _ e => he ⟨t, w, e⟩⟩
  have hc0 : 0 < c := one_pos.trans hc1
  have hcn : ∀ w : ℂ, ‖(c : ℂ) * w‖ = c * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hmem : ∀ x ∈ B.tube.closedTube, ∃ s w, ‖w‖ ≤ c⁻¹ ∧ B.tube.scale c hc0.ne' 0 (s, w) = x := by
    intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    refine ⟨t, (c : ℂ)⁻¹ * w, ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      exact mul_le_of_le_one_right (inv_pos.2 hc0).le (mem_closedBall_zero_iff.1 hw)
    · rw [B.tube.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc0.ne')]
  have hang : ∀ i q, ρ (B.tunnel i q) = -(Circle.exp (Real.arctan (q 0)) : ℂ) := fun i q =>
    hT.angle_turn (hT.mem_page i _).1 (hT.mem_page i _).2 _
  refine ⟨c, hc0.ne', hc1, hc2, ⟨h.angle, fun i t w hw => ?_, h.contMDiff, h.add, h.isPageTurn,
    fun i p hp u => ?_⟩, hk, hk2, inv_pos.2 hc0, inv_lt_one_of_one_lt₀ hc1, fun s w hw => ?_,
    fun s w hw => ?_, fun x hx hre hkx => ?_, fun x hx hkx him hxT => ?_, fun z hz s hs => ?_,
    fun x hx hkx => ?_, fun hm => ?_⟩
  · have hc' := Complex.ofReal_ne_zero.2 hc0.ne'
    rw [B.tube.scale_apply, h.angle_tube i t _ (mul_ne_zero hc' hw), hcn, Complex.ofReal_mul,
      mul_div_mul_left _ _ hc']
  · obtain rfl := Subsingleton.elim i 0
    rw [hH, B.tube.scale_apply, B.tube.scale_apply, B.turn_tube _ _ _ ?_, mul_left_comm]
    rw [hcn]
    nlinarith
  · refine not_lt.1 fun h0 => (hk0 _).1 h0 (Or.inl ?_)
    rw [B.tube.scale_apply, apply_mem_closedTube_iff, hcn]
    exact (mul_le_mul_of_nonneg_left hw hc0.le).trans_eq (mul_inv_cancel₀ hc0.ne')
  · refine not_le.1 fun h0 => ((hk1 _).1 h0).1 ?_
    rw [B.tube.scale_apply, B.tube.apply_mem_openTube_iff, hcn]
    exact (mul_lt_mul_of_pos_left hw hc0).trans_eq (mul_inv_cancel₀ hc0.ne')
  · refine hmem x (by_contra fun hxT => ?_)
    obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1
      ((not_not.1 fun h0 => not_lt.2 hkx ((hk0 _).2 h0) : x ∈ tunnelBody _ _).resolve_left hxT)
    rw [hang, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
    linarith [Real.cos_arctan_pos (q 0)]
  · -- the point is on the side of a tunnel
    have hxT' : x ∉ B.tube.closedTube := fun hm => by
      obtain ⟨s, w, hw, e⟩ := hmem x hm
      exact hxT s w hw e
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1
      ((not_not.1 fun h0 => hkx.not_lt ((hk0 _).2 h0) : x ∈ tunnelBody _ _).resolve_left hxT')
    have hz : |q 2| < 1 := not_le.1 fun hz =>
      hxT' ((Set.ext_iff.1 (hT.isTunnelCharts.2.2 i) q).2 hz)
    have hside : q ∈ tunnelSide := ⟨hz, (mem_tunnelModel_iff.1 hq).antisymm (not_lt.1 fun h0 =>
      ((hk1 _).1 hkx.le).2 (mem_iUnion.2 ⟨i, q, ⟨hz.le, (modelDefect_neg_iff hz.le).1 h0⟩, rfl⟩))⟩
    have hσ : (SignType.sign (ρ (B.tunnel i q)).im : ℝ) * q 0 < 0 := by
      have h1 := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (q 0)))
      have h2 := Real.sin_arctan (q 0)
      rw [eq_div_iff h1.ne'] at h2
      rw [hang, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him ⊢
      have h3 := sign_mul_self (-Real.sin (Real.arctan (q 0)))
      have h4 := mul_pos (abs_pos.2 him) h1
      linear_combination h4 - √(1 + q 0 ^ 2) * h3 -
        (SignType.sign (-Real.sin (Real.arctan (q 0))) : ℝ) * h2
    simpa only [hH] using B.exists_hasDerivAt_turn hk (hk2 _ hkx) (fun y => (hk0 y).2) hside hkx hσ
  · rw [hk1, ← hT.tunnelExterior_eq, hH]
    exact B.turn_mem_tunnelExterior (hdisc z hz) hs
  · obtain ⟨hx1, hx2⟩ := (hk1 _).1 hkx
    have hx3 : x ∈ g '' closedBall 0 1 := hg1 ▸ ⟨⟨hx.1, hx1⟩, fun hm => hx2 ?_⟩
    · obtain ⟨z, hz, e⟩ := hx3
      exact ⟨z, mem_closedBall_zero_iff.1 hz, e⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨i, WithLp.toLp 2 ![0, p.1, p.2], ?_, hT.pageTunnel_flat i p⟩
      simpa using hp
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
    obtain rfl := Subsingleton.elim i 0
    refine hcg t (c * w) ?_ e
    rw [hcn]
    exact mul_le_of_le_one_right hc0.le (mem_closedBall_zero_iff.1 hw)

end BookFrame

end FurtherProofs.ContactClass

end
