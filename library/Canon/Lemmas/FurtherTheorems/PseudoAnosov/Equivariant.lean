/-
The map between two flat covers commutes with the deck transformations and the stretch maps.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.AffineMap
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Proportional
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.RegularMap

/-!
# The map on the regular points is equivariant

* `FurtherTheorems.PseudoAnosov.IsAffineAt.eq_of_vdist_eq_zero`: continuous maps at distance zero
  agree.
* `FurtherTheorems.PseudoAnosov.IsStretchPair.exists_map`: the map on the regular points commutes with
  the deck transformations and carries one stretch map to the other.
* `FurtherTheorems.PseudoAnosov.IsStretchPair.eq_self_of_commute`: such a map of one flat cover is the
  identity.
* `FurtherTheorems.PseudoAnosov.IsStretchPair.exists_inverse_maps`: the map has an inverse.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {a b : ℝ} {S T : X → X} {x : X}

/-- Near a regular point all points are regular. -/
theorem eventually_point_ne (hx : ∀ q, D.point q ≠ some x) :
    ∀ᶠ y in 𝓝 x, ∀ q, D.point q ≠ some y := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
  filter_upwards [e.open_source.mem_nhds hxe] with y hy using point_ne_of_mem_source he hy

/-- A stretch map keeps the regular points. -/
theorem point_ne_of_isStretch {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : c ≠ 0) (h : D.IsStretch Φ θ c)
    (hx : ∀ q, D.point q ≠ some x) : ∀ q, D.point q ≠ some (Φ x) := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
  have := point_ne_of_isNatural (h.2 _ _ (D.isNatural_symm he))
    (mem_image_of_mem _ (e.map_source hxe))
  simpa [mul_div_cancel_left₀ _ hc, div_mul_cancel₀ _ hc, e.left_inv hxe] using this

/-- The points which a map linear in natural coordinates carries to points on complete leaves of
both foliations are dense. -/
theorem IsAffineAt.exists_mem_leaves [T2Space X] (ha : 0 < a) (hb : 0 < b)
    (h : IsAffineAt D D' a b S x) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ y ∈ N, ∃ l m, D.IsHSeg l univ ∧ D.IsVSeg m univ ∧ S y ∈ range l ∧ S y ∈ range m := by
  obtain ⟨r, hr, f, F, σ, hf, rfl, hF, hfF⟩ := h
  have hQo : IsOpen (Ioo (-r) r ×ℂ Ioo (-r) r) := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hQ : (0 : ℂ) ∈ Ioo (-r) r ×ℂ Ioo (-r) r := ⟨by simpa using hr, by simpa using hr⟩
  set M : ℂ → ℂ := fun w => ⟨w.re / a, (σ : ℤ) * (w.im / b)⟩
  have hM : Continuous M := equivRealProdCLM.symm.continuous.comp (f := fun w : ℂ =>
    (w.re / a, (σ : ℤ) * (w.im / b))) (by fun_prop)
  have hM0 : M 0 = 0 := by simp [M, Complex.ext_iff]
  have hMt : Tendsto M (𝓝 0) (𝓝 0) := by simpa only [hM0] using hM.tendsto 0
  obtain ⟨w, ⟨hwQ, hwN⟩, l, m, hl, hm, hwl, hwm⟩ := exists_mem_leaves (mul_pos ha hr)
    (mul_pos hb hr) hF ((hMt.eventually (hQo.mem_nhds hQ)).and
      (hMt.eventually ((hf.continuousOn.continuousAt (hQo.mem_nhds hQ)).eventually hN)))
  have h1 := hfF _ hwQ.1 _ hwQ.2
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have h2 : ((a * (M w).re : ℝ) : ℂ) + ((σ : ℤ) * (b * (M w).im) : ℝ) * I = w := by
    apply Complex.ext
    · simp [M, mul_div_cancel₀ _ ha.ne']
    · simp only [M, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      rw [mul_left_comm b, mul_div_cancel₀ _ hb.ne', ← mul_assoc, hσ, one_mul]
  rw [re_add_im, h2] at h1
  exact ⟨f (M w), hwN, l, m, hl, hm, h1 ▸ hwl, h1 ▸ hwm⟩

/-- **Uniqueness.** A continuous map at distance zero from a map linear in natural coordinates has
the same value. -/
theorem IsAffineAt.eq_of_vdist_eq_zero [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (P : D.IsIrreducible) (ha : 0 < a) (hb : 0 < b)
    (h : IsAffineAt D D' a b S x) (hT : ContinuousAt T x)
    (hST : ∀ᶠ y in 𝓝 x, (∀ q, D.point q ≠ some (T y)) ∧
      vdist D (S y) (T y) = 0 ∧ vdist D.rotate (S y) (T y) = 0) : T x = S x := by
  by_contra hne
  obtain ⟨U, V, hU, hV, h0U, h0V, hUV⟩ := t2_separation hne
  obtain ⟨y, ⟨⟨h1, h2, h3⟩, h4, h5⟩, l, m, hl, hm, hyl, hym⟩ := h.exists_mem_leaves ha hb
    (hST.and ((hT.eventually (hU.mem_nhds h0U)).and
      ((h.continuousAt ha hb).eventually (hV.mem_nhds h0V))))
  exact disjoint_left.1 hUV h4 (PseudoAnosov.eq_of_vdist_eq_zero P hl hm hyl hym h1 h2 h3 ▸ h5)

/-- A map which fixes the regular points of an irreducible flat cover does not scale. -/
theorem IsAffineAt.factor_eq_one [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : D.IsIrreducible) (ha : 0 < a) (hb : 0 < b) (h : IsAffineAt D D a b T x)
    (hT : ∀ y, (∀ q, D.point q ≠ some y) → T y = y) : b = 1 := by
  obtain ⟨r, hr, f, F, σ, hf, rfl, hF, hfF⟩ := h
  have hr2 := half_pos hr
  have hf' : D.IsVSeg (fun t : ℝ => f (((1 : ℤˣ) : ℤ) * (t * I) + 0)) (Icc 0 (r / 2)) :=
    isVSeg_comp hf 1 0 fun t ht =>
      ⟨by simpa using hr, by simp; constructor <;> linarith [ht.1, ht.2]⟩
  have hF' : D.IsVSeg (fun t : ℝ => F (((σ : ℤ) : ℂ) * (t * I) + 0)) (Icc 0 (b * (r / 2))) :=
    isVSeg_comp hF σ 0 fun t ht => by
      have h1 := mul_pos hb hr
      refine ⟨by simpa using mul_pos ha hr, abs_lt.1 ?_⟩
      have h2 : |(((σ : ℤ) : ℂ) * (t * I) + 0).im| = t := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_nonneg ht.1]
      rw [h2]
      linarith [ht.2]
  have h1 := vdist_vseg P hf' ordConnected_Icc (left_mem_Icc.2 hr2.le) (right_mem_Icc.2 hr2.le)
  have h2 := vdist_vseg P hF' ordConnected_Icc (left_mem_Icc.2 (mul_pos hb hr2).le)
    (right_mem_Icc.2 (mul_pos hb hr2).le)
  have h3 : ∀ t ∈ Icc 0 (r / 2), f (((1 : ℤˣ) : ℤ) * (t * I) + 0) =
      F (((σ : ℤ) : ℂ) * ((b * t : ℝ) * I) + 0) := fun t ht => by
    have h4 := hfF 0 ⟨by linarith, hr⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hT] at h4
    · simpa [mul_assoc] using h4
    · exact point_ne_of_isNatural hf
        ⟨by simpa using hr, by simp; constructor <;> linarith [ht.1, ht.2]⟩
  rw [h3 0 (left_mem_Icc.2 hr2.le), h3 (r / 2) (right_mem_Icc.2 hr2.le), mul_zero, h2, zero_sub,
    zero_sub, abs_neg, abs_neg, abs_of_pos (mul_pos hb hr2), abs_of_pos hr2] at h1
  exact (mul_eq_right₀ hr2.ne').1 h1

namespace IsStretchPair

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X] {Φ Ψ : X ≃ₜ X} {θ : G ≃* G} {c c' : ℝ}
  (h : IsStretchPair D D' Φ Ψ θ c c')

include h

/-- **The map on the regular points** commutes with the deck transformations and carries one
stretch map to the other. -/
theorem exists_map : ∃ (T : X → X) (a b : ℝ), 0 < a ∧ 0 < b ∧ (∀ (γ : G) x, T (γ • x) = γ • T x) ∧
    ∀ x, (∀ q, D'.point q ≠ some x) →
      (∀ q, D.point q ≠ some (T x)) ∧ IsAffineAt D D' a b T x ∧ T (Ψ x) = Φ (T x) := by
  classical
  obtain ⟨b, hB⟩ := h.exists_approximates
  obtain ⟨a, hA⟩ := h.rotate.exists_approximates
  obtain ⟨T, hT⟩ := exists_regular_map h.irreducible hB hA
  have key : ∀ (S : X → X) x, (∀ q, D'.point q ≠ some x) → ContinuousAt S x →
      (∀ᶠ y in 𝓝 x, (∀ q, D.point q ≠ some (S y)) ∧
        Corresponds D (comparison Φ.symm Ψ.symm) (comparison Φ Ψ) y (S y)) → S x = T x :=
    fun S x hx hS hev => (hT x hx).2.2.eq_of_vdist_eq_zero h.irreducible hA.pos hB.pos hS <| by
      filter_upwards [hev, eventually_point_ne hx] with y hy hyx
      exact ⟨hy.1, (hT y hyx).2.1.vdist_eq_zero hy.2⟩
  have hTc : ∀ x, (∀ q, D'.point q ≠ some x) → ContinuousAt T x := fun x hx =>
    (hT x hx).2.2.continuousAt hA.pos hB.pos
  have hG : ∀ (γ : G) x, (∀ q, D'.point q ≠ some x) → T (γ • x) = γ • T x := fun γ x hx => by
    rw [← inv_smul_eq_iff]
    refine key (fun y => γ⁻¹ • T (γ • y)) x hx ?_ ?_
    · exact (continuous_const_smul γ⁻¹).continuousAt.comp
        ((hTc _ (point_ne_smul hx γ)).comp (continuous_const_smul γ).continuousAt)
    · filter_upwards [eventually_point_ne hx] with y hy
      have h1 := hT _ (point_ne_smul hy γ)
      refine ⟨point_ne_smul h1.1 _, h1.2.1.1.congr fun n => ?_, h1.2.1.2.congr fun n => ?_⟩
      · rw [h.comparison_smul, ← vdist_smul D γ⁻¹, inv_smul_smul]
      · rw [h.rotate.comparison_smul, ← vdist_smul D.rotate γ⁻¹, inv_smul_smul]
  have hc := one_pos.trans h.one_lt
  have hc' := one_pos.trans h.one_lt'
  have hΦ : ∀ x, (∀ q, D'.point q ≠ some x) → T (Ψ x) = Φ (T x) := fun x hx => by
    rw [← Φ.symm_apply_eq]
    refine key (fun y => Φ.symm (T (Ψ y))) x hx ?_ ?_
    · exact Φ.symm.continuous.continuousAt.comp
        ((hTc _ (point_ne_of_isStretch hc'.ne' h.stretch' hx)).comp Ψ.continuous.continuousAt)
    · filter_upwards [eventually_point_ne hx] with y hy
      have h1 := hT _ (point_ne_of_isStretch hc'.ne' h.stretch' hy)
      refine ⟨point_ne_of_isStretch (inv_ne_zero hc.ne') h.stretch_symm h1.1, ?_, ?_⟩
      · refine squeeze_zero (fun _ => vdist_nonneg _ _ _) (fun n => ?_)
          (by simpa using ((tendsto_add_atTop_iff_nat 1).2 h1.2.1.1).const_mul c)
        have h2 := vdist_stretch_le (inv_pos.2 hc) h.stretch_symm (Φ (comparison Φ Ψ n y)) (T (Ψ y))
        rwa [Φ.symm_apply_apply, inv_inv, ← Ψ.symm_apply_apply y, ← comparison_succ',
          Ψ.symm_apply_apply] at h2
      · refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero (fun _ => vdist_nonneg _ _ _)
          (fun n => ?_) (by simpa using h1.2.1.2.const_mul c⁻¹))
        rw [comparison_succ']
        exact vdist_stretch_le hc h.rotate.stretch _ _
  refine ⟨fun x => if ∀ q, D'.point q ≠ some x then T x else x, a, b, hA.pos, hB.pos,
    fun γ x => ?_, fun x hx => ?_⟩
  · by_cases hx : ∀ q, D'.point q ≠ some x
    · simp only [if_pos hx, if_pos (point_ne_smul hx γ), hG γ x hx]
    · exact (if_neg fun h' => hx (by simpa using point_ne_smul h' γ⁻¹)).trans
        (congrArg (γ • ·) (if_neg hx).symm)
  · simp only [if_pos hx, if_pos (point_ne_of_isStretch hc'.ne' h.stretch' hx)]
    exact ⟨(hT x hx).1, (hT x hx).2.2.congr fun y hy => (if_pos hy).symm, hΦ x hx⟩

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X] in
/-- A map which commutes with the stretch map on the regular points commutes with its inverse. -/
theorem apply_symm_of_commute {u : X → X} (hu : ∀ x, (∀ q, D.point q ≠ some x) → u (Φ x) = Φ (u x))
    (hx : ∀ q, D.point q ≠ some x) :
    (∀ q, D.point q ≠ some (Φ.symm x)) ∧ u (Φ.symm x) = Φ.symm (u x) := by
  have h1 := point_ne_of_isStretch (inv_ne_zero (one_pos.trans h.one_lt).ne') h.stretch_symm hx
  exact ⟨h1, by rw [Φ.eq_symm_apply, ← hu _ h1, Φ.apply_symm_apply]⟩

omit [LocallyPathConnectedSpace X] in
/-- A map of one flat cover which commutes with the deck transformations and the stretch map moves
no regular point vertically. -/
theorem vdist_eq_zero_of_commute {u : X → X} (ha : 0 < a) (hb : 0 < b)
    (hG : ∀ (γ : G) x, u (γ • x) = γ • u x)
    (hu : ∀ x, (∀ q, D.point q ≠ some x) → IsAffineAt D D a b u x)
    (hΦ : ∀ x, (∀ q, D.point q ≠ some x) → u (Φ x) = Φ (u x)) (hx : ∀ q, D.point q ≠ some x) :
    vdist D (u x) x = 0 := by
  obtain ⟨K, hK⟩ := exists_displacement_le D D hG
    (fun x hx => ((hu x hx).continuousAt ha hb).continuousWithinAt) fun q k => by
      refine ⟨b * D.radius, fun z hz z' hz' => ?_⟩
      have hI : ∀ w : ℂ, I ^ k * w / I ^ k = w := fun w =>
        mul_div_cancel_left₀ _ (zpow_ne_zero _ I_ne_zero)
      have hr := half_le_self D.radius_pos.le
      have h1 := vdist_le_of_isAffineAt ha hb (D.quarter_natural q k)
        ((convex_quarterDisc D.radius).linear_image (LinearMap.mulLeft ℝ (I ^ k : ℂ)))
        (fun w hw => hu _ (point_ne_of_isNatural (D.quarter_natural q k) hw))
        (mem_image_of_mem _ (quarterDisc_mono hr hz)) (mem_image_of_mem _ (quarterDisc_mono hr hz'))
      simp only [hI] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hb.le)
      rw [← sub_im, ← mul_sub]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_zpow, norm_I, one_zpow, one_mul]
      linarith [norm_sub_le z z', hz.2.2.2, hz'.2.2.2]
  have hiter : ∀ n : ℕ, ∀ x, (∀ q, D.point q ≠ some x) →
      (∀ q, D.point q ≠ some (Φ.symm^[n] x)) ∧ u (Φ.symm^[n] x) = Φ.symm^[n] (u x) := fun n => by
    induction n with
    | zero => exact fun x hx => ⟨hx, rfl⟩
    | succ n ih =>
      intro x hx
      obtain ⟨h1, h2⟩ := h.apply_symm_of_commute hΦ hx
      obtain ⟨h3, h4⟩ := ih _ h1
      exact ⟨h3, by rw [Function.iterate_succ_apply, h4, h2, Function.iterate_succ_apply]⟩
  have hlim : Tendsto (fun n : ℕ => K / c ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt h.one_lt)
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (vdist_nonneg _ _ _)
  obtain ⟨h1, h2⟩ := hiter n x hx
  have hinv : ∀ z, Φ^[n] (Φ.symm^[n] z) = z :=
    (show Function.LeftInverse Φ Φ.symm from Φ.apply_symm_apply).iterate n
  rw [← hinv (u x), ← hinv x, h.vdist_iterate, hinv, ← h2]
  exact div_le_div_of_nonneg_right (hK _ h1) (pow_nonneg (one_pos.trans h.one_lt).le n)

/-- **Uniqueness.** A map of one flat cover which commutes with the deck transformations and the
stretch map fixes the regular points. -/
theorem eq_self_of_commute {u : X → X} (ha : 0 < a) (hb : 0 < b)
    (hG : ∀ (γ : G) x, u (γ • x) = γ • u x)
    (hu : ∀ x, (∀ q, D.point q ≠ some x) → IsAffineAt D D a b u x)
    (hΦ : ∀ x, (∀ q, D.point q ≠ some x) → u (Φ x) = Φ (u x)) (hx : ∀ q, D.point q ≠ some x) :
    u x = x := by
  refine ((hu x hx).eq_of_vdist_eq_zero h.irreducible ha hb continuousAt_id ?_).symm
  filter_upwards [eventually_point_ne hx] with y hy
  exact ⟨hy, h.vdist_eq_zero_of_commute ha hb hG hu hΦ hy,
    h.rotate.vdist_eq_zero_of_commute hb ha hG (fun z hz => (hu z hz).rotate)
      (fun z hz => (h.apply_symm_of_commute hΦ hz).2) hy⟩

/-- **The map has an inverse.** -/
theorem exists_inverse_maps : ∃ (T T' : X → X) (a b : ℝ), 0 < a ∧ 0 < b ∧
    (∀ (γ : G) x, T (γ • x) = γ • T x) ∧
    (∀ x, (∀ q, D'.point q ≠ some x) →
      (∀ q, D.point q ≠ some (T x)) ∧ IsAffineAt D D' a b T x ∧ T' (T x) = x) ∧
    ∀ x, (∀ q, D.point q ≠ some x) →
      (∀ q, D'.point q ≠ some (T' x)) ∧ IsAffineAt D' D a⁻¹ b⁻¹ T' x ∧ T (T' x) = x := by
  obtain ⟨T, a, b, ha, hb, hG, hT⟩ := h.exists_map
  obtain ⟨T', a', b', ha', hb', hG', hT'⟩ := h.swap.exists_map
  have h1 : ∀ x, (∀ q, D'.point q ≠ some x) → IsAffineAt D' D' (a' * a) (b' * b) (T' ∘ T) x :=
    fun x hx => (hT x hx).2.1.comp ha hb ha' hb' (hT' _ (hT x hx).1).2.1
  have h1' : ∀ x, (∀ q, D.point q ≠ some x) → IsAffineAt D D (a * a') (b * b') (T ∘ T') x :=
    fun x hx => (hT' x hx).2.1.comp ha' hb' ha hb (hT _ (hT' x hx).1).2.1
  have h2 : ∀ x, (∀ q, D'.point q ≠ some x) → T' (T x) = x := fun x hx =>
    h.swap.eq_self_of_commute (u := T' ∘ T) (mul_pos ha' ha) (mul_pos hb' hb)
      (fun γ x => by simp [hG, hG']) h1
      (fun x hx => by simp [(hT x hx).2.2, (hT' _ (hT x hx).1).2.2]) hx
  have h2' : ∀ x, (∀ q, D.point q ≠ some x) → T (T' x) = x := fun x hx =>
    h.eq_self_of_commute (u := T ∘ T') (mul_pos ha ha') (mul_pos hb hb')
      (fun γ x => by simp [hG, hG']) h1'
      (fun x hx => by simp [(hT' x hx).2.2, (hT _ (hT' x hx).1).2.2]) hx
  refine ⟨T, T', a, b, ha, hb, hG, fun x hx => ⟨(hT x hx).1, (hT x hx).2.1, h2 x hx⟩,
    fun x hx => ⟨(hT' x hx).1, ?_, h2' x hx⟩⟩
  have h3 := (h1' x hx).factor_eq_one h.irreducible (mul_pos ha ha') (mul_pos hb hb') h2'
  have h4 := (h1' x hx).rotate.factor_eq_one h.irreducible.rotate (mul_pos hb hb') (mul_pos ha ha')
    h2'
  rw [inv_eq_of_mul_eq_one_right h3, inv_eq_of_mul_eq_one_right h4]
  exact (hT' x hx).2.1

end IsStretchPair

end FurtherTheorems.PseudoAnosov
