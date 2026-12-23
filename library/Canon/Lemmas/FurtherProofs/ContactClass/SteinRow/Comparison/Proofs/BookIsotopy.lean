/-
The surface of a surgery on a binding is carried to the pages of the open book.
-/
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnBend
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameBody
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PageMotion
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.LevelFunction
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PagePlane

/-!
# The surface of a surgery on a binding and the pages

The complement of the tube with tunnels of a surgery on a binding is carried to the half of the open
book below the page of the tunnels, with a column through the other half.  The part of the surface
below the page goes to the page, along the turn of the pages and, in the tube, along the rays.

## Main results

* `FurtherProofs.ContactClass.IsPageColumn.isColumnHeight`: the column, turned by a quarter turn.
* `FurtherProofs.ContactClass.BookFrame.exists_bookIsotopy`: the isotopy.
-/

open Set Function Filter Metric HeegaardFloer Manifold3 FloerAnalysis.Surgery FarFloer.LensSpace
open FarFloer.Contact ContactClass
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

section Column

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} {π : M → ℂ} {T : Knot.Tube L}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {g : ℂ → M} {ε ν l : ℝ} {c m : M → ℝ}
  (hp : IsPageColumn π T H g ε ν l c m) (h : IsSmoothTurn π T H) (hg : IsPageChart L π g)

include h in
/-- A quarter turn carries the page of angle `π / 2` to the page of angle `π`. -/
theorem IsSmoothTurn.quarter_turn_mem {x : M} (hx : x ∉ ⋃ i, range (L i))
    (hπ : π x = Complex.I) : H (Real.pi / 2) x ∈ openPage L π := by
  refine ⟨?_, h.turn_notMem _ hx⟩
  change π (H (Real.pi / 2) x) = -1
  rw [h.angle_turn _ hx, hπ, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]

include hp h hg

/-- A point of the page in the support of the height is in the disc. -/
theorem IsPageColumn.exists_chart_eq {x : M} (hx : x ∈ openPage L π) (hc : c x ≠ 0) :
    ∃ z, g z = x := by
  obtain ⟨s, hs, z, -, h2⟩ := hp.exists_of_mem _ (subset_tsupport c hc)
  have h3 := h.arg_neg_angle_turn (hg.mem_page z) (Ioo_subset_Ioc_self hs)
  rw [h2, show π x = -1 from hx.1, neg_neg, Complex.arg_one] at h3
  exact ⟨z, by rw [← h2, ← h3, h.turn_zero]⟩

/-- The points of the page of angle `π / 2` at which the turned column has height at least one are a
disc. -/
theorem IsPageColumn.one_le_iff {x : M} (hx : x ∉ ⋃ i, range (L i)) (hπ : π x = Complex.I) :
    1 ≤ c (H (Real.pi / 2) x) ↔
      x ∈ (fun z => H (-(Real.pi / 2)) (g ((ε / Real.sqrt 2 : ℝ) * z))) '' closedBall 0 1 := by
  have hr : 0 < ε / Real.sqrt 2 := div_pos hp.pos (by positivity)
  have hx' := h.quarter_turn_mem hx hπ
  constructor
  · intro h1
    obtain ⟨z, h2⟩ := hp.exists_chart_eq h hg hx' (by linarith)
    rw [← h2, hp.apply_chart, one_le_dome_iff hp.pos] at h1
    refine ⟨((ε / Real.sqrt 2)⁻¹ : ℝ) * z, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_one₀ hr]
      exact h1
    · beta_reduce
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul,
        h2, ← h.add, neg_add_cancel, h.turn_zero]
  · rintro ⟨z, hz, rfl⟩
    rw [← h.add, add_neg_cancel, h.turn_zero, hp.apply_chart, one_le_dome_iff hp.pos, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)

omit hg in
/-- The side of the level of the page with the column, turned by a quarter turn. -/
theorem IsPageColumn.neg_re_lt_iff {x : M} :
    -(bookFunction π T (H (Real.pi / 2) x)).re < c (H (Real.pi / 2) x) ↔
      x ∉ (⋃ i, range (L i)) ∧ (π x).im < c (H (Real.pi / 2) x) := by
  have hF : -(bookFunction π T (H (Real.pi / 2) x)).re = (bookFunction π T x).im := by
    rw [h.bookFunction_turn, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.I_mul_re, neg_neg]
  have h0 : x ∈ T.closedTube → c (H (Real.pi / 2) x) = 0 := fun hx =>
    hp.eq_zero_of_mem h (h.turn_mem_closedTube hx _)
  rw [hF]
  by_cases hx : x ∈ ⋃ i, range (L i)
  · have h1 : x ∈ T.closedTube := by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, T.core i t⟩
    rw [h.bookFunction_eq_zero_iff.2 hx, h0 h1]
    simp [hx]
  · rw [and_iff_right hx, (h.bookFunction_eq hx).1, Complex.im_ofReal_mul]
    by_cases h1 : x ∈ T.openTube
    · rw [h0 (T.closedTube_eq ▸ Or.inl h1), ← mul_zero ‖bookFunction π T x‖,
        mul_lt_mul_iff_right₀ (norm_pos_iff.2 (h.bookFunction_eq hx).2), mul_zero]
    · rw [h.norm_bookFunction_of_notMem h1, one_mul]

/-- **The turned column** is a column over a disc in the page of angle `π / 2`. -/
theorem IsPageColumn.isColumnHeight [IsManifold (𝓡 3) ∞ M] :
    IsColumnHeight L π H fun x => c (H (Real.pi / 2) x) where
  contMDiff := hp.contMDiff.comp (H _).contMDiff
  nonneg x := hp.nonneg _
  turn := ⟨2 * Real.arctan 2, by
    have h1 := Real.arctan_strictMono one_lt_two
    rw [Real.arctan_one] at h1
    linarith, fun x hx hπ s hs => by
      rw [← h.add, add_comm, h.add, hp.apply_turn _ (h.quarter_turn_mem hx hπ) s hs]⟩
  binding x hx := by
    have h1 : H (Real.pi / 2) x ∈ T.openTube := by
      rw [h.turn_binding _ hx]
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, T.core i t⟩
    exact ((H _).continuous.continuousAt.eventually_mem (T.isOpen_openTube.mem_nhds h1)).mono
      fun y hy => hp.eq_zero_of_mem h (T.closedTube_eq ▸ Or.inl hy)
  regular x hx hπ h1 := by
    obtain ⟨z, h2⟩ := hp.exists_chart_eq h hg (h.quarter_turn_mem hx hπ) (h1.trans_ne one_ne_zero)
    have hG := h.isPagePlane hg
    obtain rfl : H (-(Real.pi / 2)) (g z) = x := by
      rw [h2, ← h.add, neg_add_cancel, h.turn_zero]
    have hc : (fun x => c (H (Real.pi / 2) x)) ∘ (fun z => H (-(Real.pi / 2)) (g z)) = dome ε :=
      funext fun z => by rw [comp_apply, ← h.add, add_neg_cancel, h.turn_zero, hp.apply_chart]
    rw [← h.add, add_neg_cancel, h.turn_zero, hp.apply_chart] at h1
    refine ⟨mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => H (-(Real.pi / 2)) (g z)) z z,
      hG.mfderiv_angle_mfderiv h z z, ?_⟩
    have h3 := mfderiv_comp_apply z
      ((hp.contMDiff.comp (H (Real.pi / 2)).contMDiff).mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (x := z) (by simp)) z
    have h4 : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) z 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z)
      simpa using this
    obtain ⟨a, -, h5, h6⟩ := exists_hasDerivAt_dome hp.pos z
    have h7 := h5.unique (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((1 + s : ℝ) : ℂ) * z)
      (0 : ℝ) (l := dome ε) (l' := fderiv ℝ (dome ε) z) (by
        simpa using ((contDiff_dome ε).differentiable (by simp) z).hasFDerivAt) h4)
    rw [← mfderiv_eq_fderiv, ← hc] at h7
    refine fun h8 => (h6 ?_ ?_).ne (h7.trans (h3.trans h8))
    · rintro rfl
      rw [dome, norm_zero, zero_pow two_ne_zero, zero_div, radialWeight_of_le (by norm_num)] at h1
      norm_num at h1
    · by_contra! h9
      rw [dome_eq_zero hp.pos h9] at h1
      exact zero_ne_one h1

end Column

/-- An isotopy may be followed by the turn of the pages. -/
theorem IsSmoothTurn.isCompactlySupportedIsotopy {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsSmoothTurn π T H)
    {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) (a : ℝ) :
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) fun t => (ψ t).trans (H (a * t)) := by
  refine ⟨h.contMDiff.comp (((contDiff_const.mul contDiff_id).contMDiff.comp
    contMDiff_fst).prodMk hψ.1), ?_, univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩
  refine Diffeomorph.ext fun x => ?_
  show H (a * 0) (ψ 0 x) = x
  rw [mul_zero, h.turn_zero, hψ.2.1]
  rfl

namespace BookFrame

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ}

/-- **The isotopy of the surface to the pages.** -/
theorem exists_bookIsotopy (B : BookFrame S)
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) :
    ∃ (H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (g : ℂ → X.carrier) (c : X.carrier → ℝ) (r : ℝ),
      (∀ t, ⇑(H t) = B.turn t) ∧ IsSmoothTurn ρ B.tube H ∧ IsPageChart K ρ g ∧
      g '' closedBall 0 1 = cutPage ρ B.tube \ pageProfile B.strip ∧
      g '' sphere 0 1 = range (B.inclusion ∘ B.lower (Fin.last B.number)) ∧
      0 < r ∧ r < 1 ∧ IsColumnHeight K ρ H c ∧
      IsPagePlane K ρ (fun z => H (-(Real.pi / 2)) (g (r * z))) ∧
      (∀ x ∉ ⋃ i, range (K i), ρ x = Complex.I →
        (1 ≤ c x ↔ x ∈ (fun z => H (-(Real.pi / 2)) (g (r * z))) '' closedBall 0 1)) ∧
      ∀ η > (0 : ℝ), ∃ ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
        Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
        ψ 1 '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ =
          {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < c x} ∧
        B.MovesToPage c (ψ 1) η := by
  have := X.t2Space
  obtain ⟨H, hH, h⟩ := exists_isSmoothTurn hB B
  obtain ⟨g, hgs, hgi, hgm, hg1, hg2⟩ := B.exists_pagePlane hB
  have hg : IsPageChart K ρ g := ⟨hgs, hgi, fun z => (hgm z).1, fun z => (hgm z).2⟩
  obtain ⟨k, hk, hk0, hk1, hk2⟩ := exists_levelFunction B.isCollar
  obtain ⟨c₀, hc₀, h1c, hc32, h', hbody⟩ := B.exists_isColumnBody hH h hg hg1 hk hk0 hk1 hk2
  obtain ⟨ε, ν, l, c, m, hp⟩ := h'.exists_isPageColumn hg hbody.center_notMem
  have hr : 0 < ε / Real.sqrt 2 := div_pos hp.pos (by positivity)
  refine ⟨H, g, fun x => c (H (Real.pi / 2) x), ε / Real.sqrt 2, hH, h, hg, hg1, hg2, hr, ?_,
    hp.isColumnHeight h' hg, ?_, fun x hx hπ => hp.one_le_iff h' hg hx hπ, fun η hη => ?_⟩
  · rw [div_lt_one (by positivity)]
    exact hp.lt_one.trans (Real.one_lt_sqrt_two)
  · exact (h.isPagePlane hg).comp_equiv (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hr.ne'))
  obtain ⟨ψ, hψ, hψU, hψx⟩ := hp.exists_isotopy h' hg hbody hη hη
  have h1 : ∀ x, (ψ 1).trans (H (-(Real.pi / 2) * 1)) x = H (-(Real.pi / 2)) (ψ 1 x) := fun x => by
    rw [mul_one]
    rfl
  refine ⟨_, h.isCompactlySupportedIsotopy hψ (-(Real.pi / 2)), ?_, fun p hpη => ?_⟩
  · have h2 : (tunnelBody (backTube B.tube) B.tunnel)ᶜ = {x | k x < 0} := by
      ext x
      exact (hk0 x).symm
    ext y
    refine Iff.trans ?_ (hp.neg_re_lt_iff h')
    change _ ↔ H (Real.pi / 2) y ∈ {x | -(bookFunction ρ (B.tube.scale c₀ hc₀) x).re < c x}
    rw [h2, ← hψU]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [h1, ← h.add, add_neg_cancel, h.turn_zero]⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by rw [h1, hxy, ← h.add, neg_add_cancel, h.turn_zero]⟩
  set x := B.inclusion p with hx
  have hx0 : k x = 0 := le_antisymm
    ((hk1 x).2 ((B.isCollar.mem_exterior_iff (B.toLevel p) 0).2 le_rfl))
    (not_lt.1 fun h2 => (hk0 x).1 h2 ((B.isCollar.mem_body_iff (B.toLevel p) 0).2 le_rfl))
  obtain ⟨hc, s, hs, hpage, hoff, htube⟩ := hψx x hx0 hpη
  have h2 : (fun x => c (H (Real.pi / 2) x)) =ᶠ[𝓝 (H (-(Real.pi / 2)) (ψ 1 x))] 0 := by
    have h3 := (H (Real.pi / 2)).continuous.tendsto (H (-(Real.pi / 2)) (ψ 1 x))
    rw [← h.add, add_neg_cancel, h.turn_zero] at h3
    exact h3.eventually (notMem_tsupport_iff_eventuallyEq.1 hc)
  rw [h1]
  by_cases hxT : x ∈ (B.tube.scale c₀ hc₀).openTube
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, htw⟩ := mem_iUnion.1 hxT
    obtain rfl := Subsingleton.elim i 0
    replace hw : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    obtain ⟨l', hl, hll, hl1, h3⟩ := htube t w hw htw
    have hw0 : w ≠ 0 := by
      rintro rfl
      have h4 : x ∈ ⋃ i, range (K i) := mem_iUnion.2 ⟨0, t, by
        rw [← (B.tube.scale c₀ hc₀).core 0 t]
        exact htw⟩
      exact hpage.2 ((h.turn_binding (-s) h4).symm ▸ h4)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h4 : (Circle.exp (-s) : ℂ) * w = -(‖w‖ : ℝ) := by
      have h5 := hpage.1
      change ρ (H (-s) x) = -1 at h5
      rw [← htw, h'.rotation 0 _ hw.le,
        h'.angle_tube 0 t _ (mul_ne_zero (Circle.coe_ne_zero _) hw0), norm_mul, Circle.norm_coe,
        one_mul, div_eq_iff (Complex.ofReal_ne_zero.2 hwn.ne'), neg_one_mul] at h5
      exact h5
    have hcw : ‖(c₀ : ℂ) * w‖ = c₀ * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_pos.trans h1c).le]
    have hlw : 0 < l' * (c₀ * ‖w‖) := by positivity
    have h5 : H (-(Real.pi / 2)) (ψ 1 x) = B.tube 0 (t, -(l' * ‖(c₀ : ℂ) * w‖ : ℝ)) := by
      rw [h3, ← h.add, show -(Real.pi / 2) + (Real.pi / 2 - s) = -s by ring, h'.rotation 0 _ (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
        exact hl1.le), mul_left_comm, h4, B.tube.scale_apply, hcw]
      congr 2
      push_cast
      ring
    have hne : (-(l' * ‖(c₀ : ℂ) * w‖ : ℝ) : ℂ) ≠ 0 := by
      rw [hcw, neg_ne_zero, Complex.ofReal_ne_zero]
      exact hlw.ne'
    have h6 := norm_bookFunction_tube (π := ρ) (T := B.tube) t hne
    rw [h5] at h2 ⊢
    refine ⟨?_, fun h7 => ?_, h2, Or.inr ⟨t, c₀ * w, l', hl, hll,
      mul_ne_zero (Complex.ofReal_ne_zero.2 hc₀) hw0, ?_, ?_, ?_, rfl⟩⟩
    · rw [h.angle_tube 0 t _ hne, norm_neg, Complex.norm_real, hcw, Real.norm_of_nonneg hlw.le,
        neg_div, div_self (Complex.ofReal_ne_zero.2 hlw.ne')]
    · rw [h.bookFunction_eq_zero_iff.2 h7, norm_zero] at h6
      exact (radialWeight_pos (norm_pos_iff.2 hne)).ne h6
    · rw [hcw]
      nlinarith
    · rw [hcw]
      nlinarith
    · rw [← B.tube.scale_apply c₀ hc₀]
      exact htw.symm
  · have h3 : H (-(Real.pi / 2)) (ψ 1 x) = H (-s) x := by
      rw [hoff hxT, ← h.add]
      congr 2
      ring
    rw [h3] at h2 ⊢
    exact ⟨hpage.1, hpage.2, h2, Or.inl ⟨-s, ⟨neg_lt_neg hs.2, neg_neg_of_pos hs.1⟩, by rw [← hH]⟩⟩

end BookFrame

end FurtherProofs.ContactClass
