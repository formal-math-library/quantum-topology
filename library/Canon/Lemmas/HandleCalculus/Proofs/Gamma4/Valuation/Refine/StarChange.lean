/-
Balls of revolution, and star values read through the charts of cuts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Capsule
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Affine
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Coordinates

/-!
# Star values in changed coordinates

A ball of revolution about the vertical axis is star-like from the middle of its heights, so the
standard marking of the puck is a star value. Changes of coordinates which are affine in the
height keep star-like balls, and the chart of a cut, being joined through such changes to the
identity or to the flip, carries star values to star values.

## Main results

* `HandleCalculus.Gamma4.isStarAt_of_revolution`
* `HandleCalculus.Gamma4.isStarValue_puckBall`
* `HandleCalculus.Gamma4.IsStarValue.image_cut`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm roundSphere)

/-! ## Balls of revolution -/

variable {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A ball of revolution is star-like from the middle of its heights. -/
theorem isStarAt_of_revolution {r : ℝ → ℝ} (hr : ∀ u, 0 < r u) (hrs : ContDiff ℝ ∞ r) {c m : ℝ}
    (hm : 0 < m) (hφ : ∀ p, φ p = (r p.2 • p.1, c + m * p.2)) :
    IsStarAt (φ '' unitBall) c := by
  have hB : IsBall (φ '' unitBall) := isBall_image φ
  refine ⟨?_, fun x τ hτ => ?_⟩
  · have e : frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {c} =
        φ '' (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}) := by
      ext y
      obtain ⟨⟨u, v⟩, rfl⟩ : ∃ q, φ q = y := φ.surjective y
      have hi : Injective ⇑φ := φ.injective
      rw [frontier_image, mem_inter_iff, hi.mem_set_image, hi.mem_set_image,
        mem_preimage, mem_singleton_iff, hφ, mem_prod, mem_singleton_iff,
        mem_sphere_zero_iff_norm]
      show sqNorm (u, v) = 1 ∧ _ ↔ _
      simp only [sqNorm, add_eq_left, mul_eq_zero, hm.ne', false_or]
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨(sq_eq_one_iff.1 (by simpa using h)).resolve_right ?_, rfl⟩
        linarith [norm_nonneg u]
      · rintro ⟨h, rfl⟩
        simp [h]
    rw [e]
    exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).prod
      isConnected_singleton).image _ φ.continuous.continuousOn
  set v : ℝ → ℝ := fun z => (z - c) / m
  have hv : ContDiff ℝ ∞ v := (contDiff_id.sub contDiff_const).div_const m
  set k : ℝ → ℝ := fun z => r (v z) ^ 2 * (1 - v z ^ 2)
  have hk : ContDiff ℝ ∞ k :=
    ((hrs.comp hv).pow 2).mul (contDiff_const.sub (hv.pow 2))
  have hinv : ∀ p, φ.symm p = ((r (v p.2))⁻¹ • p.1, v p.2) := fun p => by
    have e1 : c + m * v p.2 = p.2 := by simp only [v]; field_simp; ring
    conv_lhs => rw [show p = φ ((r (v p.2))⁻¹ • p.1, v p.2) by
      rw [hφ]; exact Prod.ext (smul_inv_smul₀ (hr _).ne' _).symm e1.symm]
    exact φ.symm_apply_apply _
  have hzero : ∀ p, ballFun φ p = 0 ↔ ‖p.1‖ ^ 2 = k p.2 := fun p => by
    show sqNorm (φ.symm p) - 1 = 0 ↔ _
    rw [hinv, sqNorm]
    simp only [norm_smul, norm_inv, Real.norm_of_nonneg (hr _).le, mul_pow, inv_pow, k]
    have := (hr (v p.2)).ne'
    constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]; field_simp; ring
  obtain ⟨hx0, -, -⟩ := isTangency_image_iff.1 hτ
  have hx1 : x.1 = 0 := fst_eq_zero_of_isTangency hk hτ ((hzero x).1 hx0)
    (Eventually.of_forall fun y hy => (hzero y).2 (sub_eq_zero.1 hy))
  have hmem : ∀ y ∈ φ '' unitBall, c - m ≤ y.2 ∧ y.2 ≤ c + m := by
    rintro _ ⟨⟨u, w⟩, hu, rfl⟩
    replace hu : ‖u‖ ^ 2 + w ^ 2 ≤ 1 := hu
    rw [hφ]
    constructor <;> nlinarith [sq_nonneg ‖u‖, sq_nonneg (w - 1), sq_nonneg (w + 1)]
  have hxB : x ∈ φ '' unitBall := by rw [image_unitBall_eq]; exact hx0.le
  have hv1 : v x.2 ^ 2 = 1 := by
    have h0 := (hzero x).1 hx0
    rw [hx1] at h0
    simp only [norm_zero, zero_pow two_ne_zero, k, zero_eq_mul, pow_eq_zero_iff two_ne_zero,
      (hr _).ne', false_or] at h0
    linarith
  rcases sq_eq_one_iff.1 hv1 with h | h
  · have hx2 : x.2 = c + m := by simp only [v] at h; rw [div_eq_one_iff_eq hm.ne'] at h; linarith
    obtain ⟨τ', hτ', h'⟩ := exists_isTangency_of_le hB hxB
      (Eventually.of_forall fun y hy => by rw [hx2]; exact (hmem y hy).2)
    exact mul_pos (by linarith) (pos_of_mul_pos_left (hτ.mul_pos h') hτ'.le)
  · have hx2 : x.2 = c - m := by simp only [v] at h; rw [div_eq_iff hm.ne'] at h; linarith
    obtain ⟨τ', hτ', h'⟩ := exists_isTangency_of_ge hB hxB
      (Eventually.of_forall fun y hy => by rw [hx2]; exact (hmem y hy).1)
    exact mul_pos_of_neg_of_neg (by linarith) (neg_of_mul_pos_left (hτ.mul_pos h') hτ'.le)

/-- **The standard marking of the puck is its star value.** -/
theorem isStarValue_puckBall :
    IsStarValue puckBall (capsuleMap (-3) (-2) (by norm_num)) := by
  set σ := Real.smoothTransition
  set r : ℝ × ℝ → ℝ := fun q =>
    (1 - σ q.1) * (3 / 2) + σ q.1 * capsuleRadius (-3) (-2) (-5 / 2 + 3 / 2 * q.2) with hrdef
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hr : ∀ q, 0 < r q := fun q => by
    have h := capsuleRadius_pos (show (-3 : ℝ) ≤ -2 by norm_num) (-5 / 2 + 3 / 2 * q.2)
    rcases (Real.smoothTransition.nonneg q.1).lt_or_eq with hs | hs
    · exact add_pos_of_nonneg_of_pos (mul_nonneg
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (by norm_num)) (mul_pos hs h)
    · simp only [r, σ, ← hs]; norm_num
  have hrs : ContDiff ℝ ∞ r := ((contDiff_const.sub hσ).mul contDiff_const).add
    (hσ.mul (contDiff_capsuleRadius contDiff_const contDiff_const
      (contDiff_const.add (contDiff_const.mul contDiff_snd))))
  let Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := fun p => (r (t, p.2) • p.1, -5 / 2 + 3 / 2 * p.2)
      invFun := fun p => ((r (t, 2 / 3 * (p.2 + 5 / 2)))⁻¹ • p.1, 2 / 3 * (p.2 + 5 / 2))
      left_inv := fun p => by
        have e : 2 / 3 * (-5 / 2 + 3 / 2 * p.2 + 5 / 2) = p.2 := by ring
        exact Prod.ext (by show _ • _ = _; rw [e, inv_smul_smul₀ (hr _).ne']) e
      right_inv := fun p => by
        have e : -5 / 2 + 3 / 2 * (2 / 3 * (p.2 + 5 / 2)) = p.2 := by ring
        exact Prod.ext (smul_inv_smul₀ (hr _).ne' _) e
      contMDiff_toFun := (((hrs.comp (contDiff_const.prodMk contDiff_snd)).smul contDiff_fst).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
      contMDiff_invFun := ((((hrs.comp (contDiff_const.prodMk (contDiff_const.mul
        (contDiff_snd.add contDiff_const)))).inv fun p => (hr _).ne').smul contDiff_fst).prodMk
          (contDiff_const.mul (contDiff_snd.add contDiff_const))).contMDiff }
  have hz : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => 2 / 3 * (q.2.2 + 5 / 2) :=
    contDiff_const.mul ((contDiff_snd.comp contDiff_snd).add contDiff_const)
  have hΦ : IsDiffeoPath Φ :=
    ⟨((hrs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).smul
        (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))),
      (((hrs.comp (contDiff_fst.prodMk hz)).inv fun q => (hr _).ne').smul
        (contDiff_fst.comp contDiff_snd)).prodMk hz⟩
  refine ⟨Φ, hΦ, fun t _ => ⟨isBall_image _, -5 / 2,
      isStarAt_of_revolution (r := fun u => r (t, u)) (fun u => hr _)
        (hrs.comp (contDiff_const.prodMk contDiff_id)) (by norm_num) fun p => rfl⟩,
    ⟨(0, -5 / 2), 3 / 2, by norm_num, fun p => ?_⟩,
    (image_capsuleMap _).trans capsule_eq_puckBall, .of_eqOn fun p _ => ?_⟩
  · show (r (0, p.2) • p.1, -5 / 2 + 3 / 2 * p.2) = _
    simp [r, σ, Real.smoothTransition.zero, Prod.ext_iff]
  · show (r (1, p.2) • p.1, -5 / 2 + 3 / 2 * p.2) = _
    have h2 : (capsuleMap (-3) (-2) (by norm_num) p).2 = -5 / 2 + 3 / 2 * p.2 := by
      rw [capsuleMap_snd]; norm_num
    refine Prod.ext ?_ h2.symm
    rw [capsuleMap_fst, h2]
    simp [r, σ, Real.smoothTransition.one]

/-! ## Changes of coordinates -/

variable {B : Set (ℂ × ℝ)} {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {a s : ℝ}

/-- Changes of coordinates affine in the height keep star-likeness. -/
theorem IsStarAt.image_affine (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2) {z₀ : ℝ}
    (h : IsStarAt B z₀) : IsStarAt (L '' B) (a + s * z₀) := by
  refine ⟨?_, fun y τ hτ => ?_⟩
  · have e : frontier (L '' B) ∩ Prod.snd ⁻¹' {a + s * z₀} =
        L '' (frontier B ∩ Prod.snd ⁻¹' {z₀}) := by
      rw [show frontier (L '' B) = L '' frontier B from (L.toHomeomorph.image_frontier B).symm]
      ext y
      obtain ⟨p, rfl⟩ : ∃ q, L q = y := L.surjective y
      simp [(show Injective ⇑L from L.injective).mem_set_image, hL, hs]
    rw [e]
    exact h.1.image L L.continuous.continuousOn
  · obtain ⟨p, rfl⟩ : ∃ q, L q = y := L.surjective y
    rw [← mul_div_cancel₀ τ hs] at hτ ⊢
    have := h.2 p _ ((isTangency_image_affine_iff hs hL).1 hτ)
    rw [hL]
    have h2 : 0 < s * s := mul_self_pos.2 hs
    linarith [mul_pos h2 this, show (a + s * p.2 - (a + s * z₀)) * (s * (τ / s)) =
      s * s * ((p.2 - z₀) * (τ / s)) by ring]

/-- Changes of coordinates affine in the height keep star-like balls. -/
theorem IsStar.image_affine (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2) (h : IsStar B) :
    IsStar (L '' B) := by
  obtain ⟨⟨ψ, -, rfl⟩, z₀, hz⟩ := h
  refine ⟨?_, a + s * z₀, IsStarAt.image_affine hs hL hz⟩
  rw [← image_trans]
  exact isBall_image _

/-- The flip carries star values to star values. -/
theorem IsStarValue.image_flip (h : IsStarValue B φ) :
    IsStarValue (flipSpace '' B) (φ.trans flipSpace) := by
  obtain ⟨Φ, hΦ, hst, ⟨c, r, hr, h0⟩, himg, h1⟩ := h
  have hU : flipSpace '' unitBall = unitBall := by
    obtain ⟨F, -, hF, -, hF1⟩ := exists_flip_path
    rw [← hF1]
    exact hF 1
  refine ⟨fun t => flipSpace.trans ((Φ t).trans flipSpace),
    IsDiffeoPath.const_trans _ (hΦ.trans_const _), fun t ht => ?_,
    ⟨flipSpace c, r, hr, fun p => ?_⟩,
    by rw [image_trans, himg], ?_⟩
  · rw [image_trans, hU, image_trans]
    exact IsStar.image_affine (a := 0) (by norm_num : (-1 : ℝ) ≠ 0)
      (fun p => by simp [Cut.flipPoint]) (hst t ht)
  · show flipSpace (Φ 0 (flipSpace p)) = _
    rw [h0]
    simp [Cut.flipPoint, Cut.conjPlane, map_add, Prod.ext_iff, mul_comm, add_comm]
  · exact (markingEquiv_flipSpace_trans _).trans (h1.comp_left _)

/-- An orientation-preserving diffeomorphism of the plane is the end of a path from the
identity. -/
theorem exists_planePath {g : ℂ ≃ₘ[ℝ] ℂ}
    (hg : ∀ x, 0 < LinearMap.det ((fderiv ℝ g x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :
    ∃ χ : ℝ → ℂ ≃ₘ[ℝ] ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => χ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (χ q.1).symm q.2) ∧ (∀ x, χ 0 x = x) ∧
        ∀ x, χ 1 x = g x := by
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.Plane.exists_smooth_isotopy_refl g.toHomeomorph
    g.contDiff g.symm.contDiff hg
  obtain ⟨χ, hχ, hχi, hχe⟩ := exists_plane_path (f := fun t => ⇑(F (1 - t)))
    (ContDiff.comp (g := fun p : ℝ × ℂ => F p.1 p.2) (f := fun q : ℝ × ℂ => (1 - q.1, q.2)) hFs
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
    (fun t => (F (1 - t)).bijective) fun t z => ((LinearMap.equivOfDetNeZero
      ((fderiv ℝ (F (1 - t)) z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ((hF (1 - t)).2.2 z).ne').injective)
  exact ⟨χ, hχ, hχi, fun x => by simp [hχe, hF1], fun x => by simp [hχe, hF0]⟩

/-- The chart of a cut with positive unit is joined to the identity through changes of
coordinates affine and increasing in the height. -/
theorem Cut.exists_path_map (c : Cut) (hc : 0 < c.scale) :
    ∃ Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Q ∧
      (∀ t, ∃ a, ∃ k > 0, ∀ p, (Q t p).2 = a + k * p.2) ∧ (∀ p, Q 0 p = p) ∧
        ∀ p, Q 1 p = c.map p := by
  obtain ⟨χ, hχ, hχi, hχ0, hχ1⟩ :=
    exists_planePath fun x => pos_of_mul_pos_left (c.positive x) hc.le
  set σ := Real.smoothTransition
  set k : ℝ → ℝ := fun t => (1 - σ t) + σ t * c.scale
  have hk0 : ∀ t, 0 < k t := fun t => by
    rcases (Real.smoothTransition.nonneg t).lt_or_eq with hs | hs
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one _)) (mul_pos hs hc)
    · simp only [k, σ, ← hs]; norm_num
  have hk : ContDiff ℝ ∞ k := (contDiff_const.sub Real.smoothTransition.contDiff).add
    (Real.smoothTransition.contDiff.mul contDiff_const)
  set e : ℝ → ℝ := fun t => σ t * c.height
  have he : ContDiff ℝ ∞ e := Real.smoothTransition.contDiff.mul contDiff_const
  let Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := fun p => (χ t p.1, e t + k t * p.2)
      invFun := fun p => ((χ t).symm p.1, (p.2 - e t) / k t)
      left_inv := fun p => by simp [(hk0 t).ne']
      right_inv := fun p => by simp [mul_div_cancel₀ _ (hk0 t).ne']
      contMDiff_toFun := (((χ t).contDiff.comp contDiff_fst).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
      contMDiff_invFun := (((χ t).symm.contDiff.comp contDiff_fst).prodMk
        ((contDiff_snd.sub contDiff_const).div_const _)).contMDiff }
  refine ⟨Q, ⟨(hχ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      ((he.comp contDiff_fst).add ((hk.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))),
    (hχi.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (((contDiff_snd.comp contDiff_snd).sub (he.comp contDiff_fst)).div (hk.comp contDiff_fst)
        fun q => (hk0 q.1).ne')⟩,
    fun t => ⟨e t, k t, hk0 t, fun p => rfl⟩, fun p => ?_, fun p => ?_⟩
  · show (χ 0 p.1, e 0 + k 0 * p.2) = p
    simp [hχ0, e, k, σ, Real.smoothTransition.zero]
  · show (χ 1 p.1, e 1 + k 1 * p.2) = c.map p
    simp [hχ1, e, k, σ, Real.smoothTransition.one]

/-- **The chart of a cut carries star values to star values.** -/
theorem IsStarValue.image_cut (h : IsStarValue B φ) (c : Cut) :
    IsStarValue (c.map '' B) (φ.trans c.map) := by
  wlog hc : 0 < c.scale generalizing B φ c with key
  · have hc' : 0 < c.flip.scale :=
      neg_pos.2 (lt_of_le_of_ne (not_lt.1 hc) c.scale_ne_zero)
    have := key h.image_flip c.flip hc'
    have e : flipSpace.trans c.flip.map = c.map := Diffeomorph.ext fun p => by
      show c.flip.map (flipSpace p) = _
      rw [Cut.map_flip, flipSpace_apply, Cut.flipPoint_flipPoint]
    rw [← image_trans, e] at this
    exact this.congr (.of_eqOn fun p _ => DFunLike.congr_fun e (φ p))
  obtain ⟨Q, hQ, hQa, hQ0, hQ1⟩ := c.exists_path_map hc
  obtain ⟨Φ, -, hst, -, himg, h1⟩ := id h
  have hB : IsStar B := by
    have := hst 1 ⟨zero_le_one, le_rfl⟩
    rwa [h1.image_eq, himg] at this
  have e1 : φ.trans (Q 1) = φ.trans c.map := Diffeomorph.ext fun p => hQ1 (φ p)
  have himg' : φ.trans c.map '' unitBall = c.map '' B := by rw [image_trans, himg]
  rw [← himg', ← e1]
  refine IsStarValue.transport (hQ.const_trans φ) (fun t _ => ?_) (φ := φ) ?_
    (.of_eqOn fun p _ => (hQ0 (φ p)).symm)
  · obtain ⟨a, k, hk, hkQ⟩ := hQa t
    rw [image_trans, himg]
    exact hB.image_affine hk.ne' hkQ
  · rw [image_trans, himg, show ⇑(Q 0) = id from funext hQ0, image_id]
    exact h

end HandleCalculus.Gamma4

end
