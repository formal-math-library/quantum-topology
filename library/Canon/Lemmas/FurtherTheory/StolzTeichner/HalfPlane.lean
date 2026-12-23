import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry

/-!
# The sides of a collar are half planes

In a chart that meets the core the sides of a collar are the half planes above and below the real
line, so that a bordism is, locally and on each fibre, convex.

## Main results

* `FurtherTheory.Collar.exists_sign`: the sides of a collar in a chart.
* `FurtherTheory.Collar.exists_convex`: the complement of the image of a side is locally convex.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S : CSManifold.{0}}

/-- Near a point of the core the sides of a collar are given by the sign of the imaginary part of
`z` in a chart. -/
theorem Collar.exists_sign (Y : Collar S) {y : Y.total.space} (hy : y ∈ range Y.incl)
    {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) (hyc : y ∈ c.domain) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ x in 𝓝 y, ∀ w, Y.total.HasValue c.coords.z x w →
      (x ∈ Y.plus ↔ 0 < σ * w.im) ∧ (x ∈ Y.minus ↔ σ * w.im < 0) := by
  obtain ⟨W, hyW, hW⟩ := Y.exists_mem_core_iff hc hy hyc
  obtain ⟨r, hr⟩ := (hW y hyW).1 hy
  have hf := (Y.isOpenEmbedding c hc).isOpenEmbedding_position
  let f := c.position Y.proj
  have hfo : f '' (Subtype.val ⁻¹' W) ∈ 𝓝 (f ⟨y, hyc⟩) := hf.isOpenMap.image_mem_nhds
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (W.2.mem_nhds hyW))
  have hfy : f ⟨y, hyc⟩ = (Y.proj y, (r : ℂ)) := c.position_eq _ hr
  rw [hfy, mem_nhds_prod_iff] at hfo
  obtain ⟨V, hV, D, hD, hVD⟩ := hfo
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.1 hD
  have hcore : ∀ x ∈ W, ∀ w, Y.total.HasValue c.coords.z x w → x ∈ c.domain →
      (x ∈ range Y.incl ↔ w.im = 0) := by
    intro x hx w hw hxc
    rw [hW x hx]
    constructor
    · rintro ⟨a, ha⟩
      rw [hw.unique hxc ha, Complex.ofReal_im]
    · intro h
      exact ⟨w.re, by rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl (by simp [h])]⟩
  have hpos : ∀ {x : c.domain} {t w}, f x = (t, w) →
      Y.proj x.1 = t ∧ Y.total.HasValue c.coords.z x.1 w := by
    intro x t w h
    obtain ⟨w', hw'⟩ := exists_hasValue x.2 c.coords.z
    have := h.symm.trans (c.position_eq x hw')
    rw [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2 ▸ hw'⟩
  have hmem : ∀ {x : c.domain} {t w}, f x = (t, w) → t ∈ V → w ∈ Metric.ball (r : ℂ) ε →
      x.1 ∈ W := by
    intro x t w h ht hw
    obtain ⟨x', hx', h'⟩ := hVD (mk_mem_prod ht (hεD hw))
    exact hf.injective (h.trans h'.symm) ▸ hx'
  have hd : ∀ {U U' : Opens Y.total.space} {x}, (U = Y.plus ∨ U = Y.minus) →
      (U' = Y.plus ∨ U' = Y.minus) → x ∈ U → x ∈ U' → U = U' := by
    rintro _ _ x (rfl | rfl) (rfl | rfl) h h'
    exacts [rfl, (disjoint_left.1 Y.disjoint_sides h h').elim,
      (disjoint_left.1 Y.disjoint_sides h' h).elim, rfl]
  have key : ∀ σ : ℝ, |σ| = 1 → ∃ U : Opens Y.total.space, (U = Y.plus ∨ U = Y.minus) ∧
      ∀ᶠ x in 𝓝 y, ∀ w, Y.total.HasValue c.coords.z x w → 0 < σ * w.im → x ∈ U := by
    intro σ hσ
    let B : Set ℂ := Metric.ball (r : ℂ) ε ∩ {w | 0 < σ * w.im}
    have hB : IsPreconnected B := ((convex_ball _ _).inter
      (convex_halfSpace_gt (σ • Complex.imLm).isLinear 0)).isPreconnected
    obtain ⟨w₀, hw₀⟩ : B.Nonempty := by
      refine ⟨(r + (σ * (ε / 2) : ℝ) * Complex.I : ℂ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · change 0 < σ * _
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        rw [← mul_assoc, ← abs_mul_abs_self, hσ, one_mul, one_mul]
        exact half_pos hε
    have h : ∀ t ∈ V, ∃ U : Opens Y.total.space, (U = Y.plus ∨ U = Y.minus) ∧ ∀ x : c.domain,
        f x ∈ ({t} : Set S.space) ×ˢ B → x.1 ∈ U := by
      intro t ht
      have hP := ((isPreconnected_singleton (x := t)).prod hB).preimage_of_isOpenMap hf.injective
        hf.isOpenMap (by
          rintro ⟨_, w⟩ ⟨rfl, hw⟩
          exact image_subset_range _ _ (hVD (mk_mem_prod ht (hεD hw.1))))
      have hP' : Subtype.val '' (f ⁻¹' ({t} ×ˢ B)) ⊆ Y.plus ∪ Y.minus := by
        rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
        have e : f x = (t, (f x).2) := Prod.ext hx rfl
        refine Y.compl_core.subset fun h => ?_
        rw [hcore x (hmem e ht hx'.1) _ (hpos e).2 x.2] at h
        have h' : 0 < σ * (f x).2.im := hx'.2
        rw [h, mul_zero] at h'
        exact h'.false
      rcases (hP.image _ continuous_subtype_val.continuousOn).subset_or_subset Y.plus.2 Y.minus.2
        Y.disjoint_sides hP' with h | h
      · exact ⟨_, .inl rfl, fun x hx => h ⟨x, hx, rfl⟩⟩
      · exact ⟨_, .inr rfl, fun x hx => h ⟨x, hx, rfl⟩⟩
    obtain ⟨U, hU, hU'⟩ := h _ (mem_of_mem_nhds hV)
    obtain ⟨x₀, -, hx₀⟩ := hVD (mk_mem_prod (mem_of_mem_nhds hV) (hεD hw₀.1))
    have hx₀U := hU' x₀ (by rw [hx₀]; exact ⟨rfl, hw₀⟩)
    have hn : f '' (Subtype.val ⁻¹' U) ∈ 𝓝 (Y.proj y, w₀) :=
      (hf.isOpenMap _ (U.2.preimage continuous_subtype_val)).mem_nhds ⟨x₀, hx₀U, hx₀⟩
    have hn' : V ∩ {t | (t, w₀) ∈ f '' (Subtype.val ⁻¹' U)} ∈ 𝓝 (Y.proj y) :=
      inter_mem hV ((Continuous.prodMk_left w₀).continuousAt.preimage_mem_nhds hn)
    refine ⟨U, hU, ?_⟩
    rw [← c.domain.isOpenEmbedding'.map_nhds_eq ⟨y, hyc⟩, eventually_map]
    have hy' := hf.continuous.continuousAt.preimage_mem_nhds
      (hfy.symm ▸ prod_mem_nhds hn' (Metric.ball_mem_nhds _ hε) : _ ∈ 𝓝 (f ⟨y, hyc⟩))
    filter_upwards [hy'] with x hx w hw hσw
    have hx' : f x = (Y.proj x.1, w) := c.position_eq x hw
    rw [mem_preimage, show c.position Y.proj x = _ from hx'] at hx
    obtain ⟨⟨hxV, x', hx'U, hx''⟩, hxw⟩ := hx
    obtain ⟨U', hU₁, hU₂⟩ := h _ hxV
    rw [hd hU hU₁ hx'U (hU₂ x' (by rw [hx'']; exact ⟨rfl, hw₀⟩))]
    exact hU₂ x (by rw [hx']; exact ⟨rfl, hxw, hσw⟩)
  obtain ⟨U₁, hU₁, h₁⟩ := key 1 abs_one
  obtain ⟨U₂, hU₂, h₂⟩ := key (-1) (by rw [abs_neg, abs_one])
  have h : ∀ᶠ x in 𝓝 y, ∀ w, Y.total.HasValue c.coords.z x w → (0 < w.im → x ∈ U₁) ∧
      (w.im < 0 → x ∈ U₂) ∧ (w.im = 0 → x ∈ range Y.incl) := by
    filter_upwards [h₁, h₂, W.2.mem_nhds hyW, c.domain.2.mem_nhds hyc] with x h₁ h₂ hxW hxc w hw
    exact ⟨fun h => h₁ w hw (by rwa [one_mul]), fun h => h₂ w hw (by linarith),
      (hcore x hxW w hw hxc).2⟩
  have hpm : ∀ {x}, x ∈ Y.plus → x ∉ Y.minus := @disjoint_left.1 Y.disjoint_sides
  have hc' : ∀ {x}, x ∈ range Y.incl → x ∉ Y.plus ∧ x ∉ Y.minus := fun hx =>
    ⟨fun h => Y.compl_core.symm.subset (.inl h) hx, fun h => Y.compl_core.symm.subset (.inr h) hx⟩
  have hcl := Y.core_subset_closure hy
  rw [mem_inter_iff, mem_closure_iff_frequently, mem_closure_iff_frequently] at hcl
  have hne : ∀ U : Opens Y.total.space, (∃ᶠ x in 𝓝 y, x ∉ U ∧ x ∉ range Y.incl) → U₁ = U →
      U₂ ≠ U := by
    rintro U hU rfl rfl
    obtain ⟨x, ⟨hxU, hxY⟩, hx, hxc⟩ := (hU.and_eventually (h.and (c.domain.2.mem_nhds hyc))).exists
    obtain ⟨w, hw⟩ := exists_hasValue hxc c.coords.z
    rcases lt_trichotomy w.im 0 with h | h | h
    exacts [hxU ((hx w hw).2.1 h), hxY ((hx w hw).2.2 h), hxU ((hx w hw).1 h)]
  have hp := hne Y.plus (hcl.2.mono fun x hx => ⟨fun h => hpm h hx, fun h => (hc' h).2 hx⟩)
  have hm := hne Y.minus (hcl.1.mono fun x hx => ⟨hpm hx, fun h => (hc' h).1 hx⟩)
  rcases hU₁ with rfl | rfl <;> rcases hU₂ with rfl | rfl
  · exact (hp rfl rfl).elim
  · refine ⟨1, .inl rfl, h.mono fun x h w hw => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := h w hw
    rw [one_mul]
    refine ⟨⟨fun hx => ?_, h₁⟩, fun hx => ?_, h₂⟩ <;> rcases lt_trichotomy w.im 0 with h | h | h
    exacts [(hpm hx (h₂ h)).elim, ((hc' (h₃ h)).1 hx).elim, h, h, ((hc' (h₃ h)).2 hx).elim,
      (hpm (h₁ h) hx).elim]
  · refine ⟨-1, .inr rfl, h.mono fun x h w hw => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := h w hw
    rw [neg_one_mul, neg_pos, neg_lt_zero]
    refine ⟨⟨fun hx => ?_, h₂⟩, fun hx => ?_, h₁⟩ <;> rcases lt_trichotomy w.im 0 with h | h | h
    exacts [h, ((hc' (h₃ h)).1 hx).elim, (hpm hx (h₁ h)).elim, (hpm (h₂ h) hx).elim,
      ((hc' (h₃ h)).2 hx).elim, h]
  · exact (hm rfl rfl).elim

/-- Near a point of the core each side of a collar is mapped, on each fibre, to a half plane. -/
theorem Collar.exists_halfPlane (Y : Collar S) {Z : EuclideanFamily S}
    (φ : EuclideanFamily.Isometry (.id S) Y.toEuclideanFamily Z) {y : Y.total.space}
    (hy : y ∈ range Y.incl)
    {c' : PlaneChart Z.total} (hc' : c' ∈ Z.atlas) (hyc' : φ.map y ∈ c'.domain)
    {U : Opens Y.total.space} (hU : U = Y.plus ∨ U = Y.minus) :
    ∃ A : Opens Y.total.space, y ∈ A ∧ ∃ H : S.space → Set ℂ, (∀ t, Convex ℝ (H t)) ∧
      ∀ᶠ q in 𝓝 (φ.map y), ∀ w, Z.total.HasValue c'.coords.z q w →
        (q ∈ φ.map '' (A ∩ U) ↔ w ∉ H (Z.proj q)) := by
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ᶠ x in 𝓝 y, ∀ w, Y.total.HasValue c.coords.z x w →
      (x ∈ U ↔ 0 < σ * w.im) := by
    obtain ⟨σ, -, hσ⟩ := Y.exists_sign hy hc hyc
    rcases hU with rfl | rfl
    · exact ⟨σ, hσ.mono fun x h w hw => (h w hw).1⟩
    · exact ⟨-σ, hσ.mono fun x h w hw => by rw [neg_mul, neg_pos, (h w hw).2]⟩
  obtain ⟨V, g, W, h, h', hV, hyW, e⟩ := φ.isometricAt c hc c' hc' y hyc hyc'
  choose α hα using fun s : V => exists_hasValue s.2 g.shift.z
  choose β hβ hβ' using fun s : V => g.norm_spin s.1 s.2
  have hβ0 : ∀ s, β s ^ 2 ≠ 0 := fun s =>
    pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hβ]; exact one_ne_zero))
  obtain ⟨N, hN, hNi⟩ := isLocallyInjective_iff_nhds.1 φ.isLocalHomeomorph.isLocallyInjective y
  obtain ⟨A, hA, hAo, hyA⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hN (W.2.mem_nhds hyW)) hσ)
  refine ⟨⟨A, hAo⟩, hyA, fun t => ⋂ ht : t ∈ V, {w | σ * ((β ⟨t, ht⟩ ^ 2)⁻¹ * w).im ≤
    σ * ((β ⟨t, ht⟩ ^ 2)⁻¹ * α ⟨t, ht⟩).im}, fun t => convex_iInter fun ht => convex_halfSpace_le
      (σ • Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (β ⟨t, ht⟩ ^ 2)⁻¹).isLinear _, ?_⟩
  filter_upwards [φ.isLocalHomeomorph.isOpenMap.image_mem_nhds (hAo.mem_nhds hyA)] with q hq w hw
  obtain ⟨x, hxA, rfl⟩ := hq
  obtain ⟨⟨hxN, hxW⟩, hx⟩ := hA hxA
  obtain ⟨w₀, hw₀⟩ := exists_hasValue (h hxW) c.coords.z
  have hp : Z.proj (φ.map x) = Y.proj x := φ.proj_apply x
  have hw' : w = α ⟨_, hV hxW⟩ + β ⟨_, hV hxW⟩ ^ 2 * w₀ :=
    ((hw.pullback φ.map).restrict h' hxW).unique hxW
      (e.hasValue hxW (hα ⟨_, hV hxW⟩) (hβ' ⟨_, hV hxW⟩) (hw₀.restrict h hxW))
  have hU' : φ.map x ∈ φ.map '' (A ∩ U) ↔ x ∈ U := by
    refine ⟨?_, fun h => ⟨x, ⟨hxA, h⟩, rfl⟩⟩
    rintro ⟨x', ⟨hx', hxU⟩, h⟩
    exact hNi (hA hx').1.1 hxN h ▸ hxU
  refine Iff.trans hU' ?_
  rw [hx w₀ hw₀, hp, ← not_le, not_iff_not, mem_iInter, hw']
  refine Iff.trans ?_ (forall_prop_of_true (hV hxW)).symm
  rw [mem_ofPred, mul_add, inv_mul_cancel_left₀ (hβ0 _), Complex.add_im, mul_add,
    add_le_iff_nonpos_right]

/-- On each fibre the complement of the image of a side of a collar, taken near the core, is,
locally, convex. -/
theorem Collar.exists_convex (Y : Collar S) {Z : EuclideanFamily S}
    (φ : EuclideanFamily.Isometry (.id S) Y.toEuclideanFamily Z) {x : Z.total.space}
    {c : PlaneChart Z.total} (hc : c ∈ Z.atlas) (hxc : x ∈ c.domain) {U : Opens Y.total.space}
    (hU : U = Y.plus ∨ U = Y.minus) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧ ∃ H : S.space → Set ℂ, (∀ t, Convex ℝ (H t)) ∧
      ∀ᶠ q in 𝓝 x, ∀ w, Z.total.HasValue c.coords.z q w →
        (q ∈ φ.map '' (V ∩ U) ↔ w ∉ H (Z.proj q)) := by
  have hg : IsProperMap fun y => φ.map (Y.incl y) :=
    Y.isProperMap_image φ.isIsometry fun _ _ => trivial
  let K : Set Y.core.space := {y | φ.map (Y.incl y) = x}
  have hK : K.Finite := by
    refine (hg.isCompact_preimage (isCompact_singleton (x := x))).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun y hy => ?_)
    obtain ⟨N, hN, hNi⟩ :=
      isLocallyInjective_iff_nhds.1 φ.isLocalHomeomorph.isLocallyInjective (Y.incl y)
    obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
    exact ⟨Y.incl ⁻¹' O, hO.preimage Y.incl.toContinuousMap.continuous,
      eq_singleton_iff_unique_mem.2 ⟨⟨hyO, hy⟩, fun z hz => Y.isEmbedding_incl.1.injective
        (hNi (hON hz.1) (hON hyO) (hz.2.trans hy.symm))⟩⟩
  choose! A hA H hH hAH using fun y (hy : y ∈ K) => Y.exists_halfPlane φ ⟨y, rfl⟩ hc
    (show φ.map (Y.incl y) ∈ c.domain from (show _ = x from hy).symm ▸ hxc) hU
  let W : Opens Y.total.space := ⨆ y ∈ K, A y
  have hW : ∀ {z}, z ∈ W ↔ ∃ y ∈ K, z ∈ A y := by simp [W]
  have hT : IsClosed ((fun y => φ.map (Y.incl y)) '' {y | Y.incl y ∉ W}) :=
    hg.isClosedMap _ (W.2.isClosed_compl.preimage Y.incl.toContinuousMap.continuous)
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1 (RegularSpace.regular hT (a := x) (by
    rintro ⟨y, hy, h⟩
    exact hy (hW.2 ⟨y, h, hA y h⟩)))
  obtain ⟨O, hO, hTO, hOs⟩ := mem_nhdsSet_iff_exists.1 hs
  refine ⟨W ⊔ Opens.comap φ.map.toContinuousMap ⟨O, hO⟩, ?_, fun t => ⋂ y ∈ K, H y t,
    fun t => convex_iInter₂ fun y hy => hH y hy t, ?_⟩
  · rintro _ ⟨y, rfl⟩
    by_cases h : Y.incl y ∈ W
    · exact .inl h
    · exact .inr (hTO ⟨y, h, rfl⟩)
  have h := (eventually_all_finite hK).2 fun y (hy : y ∈ K) => show ∀ᶠ q in 𝓝 x, _ from
    (show φ.map (Y.incl y) = x from hy) ▸ hAH y hy
  filter_upwards [ht, h] with q hq h w hw
  simp only [mem_iInter, not_forall]
  constructor
  · rintro ⟨y', ⟨hy' | hy', hyU⟩, rfl⟩
    · obtain ⟨y, hy, hyA⟩ := hW.1 hy'
      exact ⟨y, hy, (h y hy w hw).1 ⟨y', ⟨hyA, hyU⟩, rfl⟩⟩
    · exact (disjoint_left.1 hst (hOs hy') hq).elim
  · rintro ⟨y, hy, hw'⟩
    exact image_mono (inter_subset_inter_left _ fun z hz => .inl (hW.2 ⟨y, hy, hz⟩))
      ((h y hy w hw).2 hw')

end FurtherTheory

end
