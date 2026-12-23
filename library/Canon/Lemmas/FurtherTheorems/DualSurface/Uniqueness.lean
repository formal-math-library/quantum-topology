import Canon.Lemmas.Checks.DualSurface.Duality
import Canon.Lemmas.FurtherTheorems.DualSurface.Submanifold
import Canon.Lemmas.Topology.CircleFibre

/-!
# The class dual to a connected surface

A surface dual to a class of a 3-manifold is a fibre of a map to the circle in that class, over a
point near which the map is a product.  A connected surface determines the class up to sign: the
angles of two such maps with the surface as a fibre increase across it in the same direction
everywhere, or in opposite directions everywhere, so the quotient or the product of the maps lifts
to the line.

## Main results

* `FurtherTheorems.DualSurface.fundamentalGroupEquiv_map_eq_of_sign_eq`: two maps to the circle with
  the same fibre that cross it in the same direction have the same class.
* `FurtherTheorems.DualSurface.eq_or_eq_inv_of_isDualSurface`: a connected, locally connected subset is
  dual to at most one class, up to sign.
* `FurtherTheorems.DualSurface.locallyConnectedSpace_of_hasChiMinus`: compact orientable surfaces are
  locally connected.
-/

open Set Topology Filter Manifold3 Real

namespace FurtherTheorems.DualSurface

variable {N : Type*} [TopologicalSpace N]

/-- Near a point where a map to the circle has the value `1`, its imaginary part vanishes only where
the value is `1`. -/
theorem eventually_im_eq_zero_iff {f : C(N, Circle)} {s : N} (hs : f s = 1) :
    ∀ᶠ x in 𝓝 s, (f x : ℂ).im = 0 ↔ f x = 1 := by
  have h : ContinuousAt (fun x => (f x : ℂ).re) s := by fun_prop
  filter_upwards [h.eventually (lt_mem_nhds (show (0 : ℝ) < (f s : ℂ).re by simp [hs]))] with x hx
  refine ⟨fun h0 => ?_, fun h1 => by simp [h1]⟩
  have h1 := Circle.normSq_coe (f x)
  rw [Complex.normSq_apply, h0, mul_zero, add_zero] at h1
  have h2 : (f x : ℂ).re = 1 := by nlinarith
  exact Circle.ext (Complex.ext (by simpa using h2) (by simpa using h0))

/-- Two maps to the circle with the same fibre over `1`, across which their angles increase in the
same direction, have the same class. -/
theorem fundamentalGroupEquiv_map_eq_of_sign_eq {f g : C(N, Circle)}
    (hfg : ∀ x, f x = 1 ↔ g x = 1)
    (h : ∀ s, f s = 1 → ∀ᶠ x in 𝓝 s, SignType.sign (g x : ℂ).im = SignType.sign (f x : ℂ).im)
    (x₀ : N) (γ : FundamentalGroup N x₀) :
    Circle.fundamentalGroupEquiv (g x₀) (FundamentalGroup.map g x₀ γ) =
      Circle.fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) := by
  classical
  let D : N → ℝ := fun x =>
    if f x = 1 then 0 else Complex.arg ((-g x : Circle) : ℂ) - Complex.arg ((-f x : Circle) : ℂ)
  have hexp : ∀ x, Circle.exp (D x) = (g * f⁻¹) x := fun x => by
    by_cases hx : f x = 1
    · simp [D, hx, (hfg x).1 hx]
    · simp only [D, if_neg hx]
      rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_arg, neg_div_neg_eq]
      exact div_eq_mul_inv _ _
  have harg : ∀ {k : C(N, Circle)} {s : N}, k s ≠ -1 →
      ContinuousAt (fun x => Complex.arg ((k x : Circle) : ℂ)) s := fun {k s} hk =>
    ContinuousAt.comp (f := fun x => ((k x : Circle) : ℂ))
      (Complex.continuousAt_arg (Circle.coe_mem_slitPlane hk)) (by fun_prop)
  have hne : (1 : Circle) ≠ -1 := fun h1 => by
    have h2 := congrArg (fun w : Circle => (w : ℂ)) h1
    norm_num at h2
  have hcont : Continuous D := continuous_iff_continuousAt.2 fun s => by
    by_cases hs : f s = 1
    · refine ((harg (k := g) (by rwa [(hfg s).1 hs])).sub
        (harg (k := f) (by rwa [hs]))).congr ?_
      filter_upwards [h s hs, eventually_im_eq_zero_iff hs] with x hx hx0
      by_cases hx1 : f x = 1
      · simp [D, hx1, (hfg x).1 hx1]
      · simp only [D, if_neg hx1, Circle.coe_neg]
        rcases lt_trichotomy (f x : ℂ).im 0 with h1 | h1 | h1
        · rw [sign_neg h1, sign_eq_neg_one_iff] at hx
          rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h1,
            Complex.arg_neg_eq_arg_add_pi_of_im_neg hx, add_sub_add_right_eq_sub]
          rfl
        · exact absurd (hx0.1 h1) hx1
        · rw [sign_pos h1, sign_eq_one_iff] at hx
          rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1,
            Complex.arg_neg_eq_arg_sub_pi_of_im_pos hx, sub_sub_sub_cancel_right]
          rfl
    · refine ((harg (k := -g) fun h1 => hs ((hfg s).2 (neg_injective h1))).sub
        (harg (k := -f) fun h1 => hs (neg_injective h1))).congr ?_
      filter_upwards [f.continuous.continuousAt.eventually_ne hs] with x hx
      simp only [D, if_neg hx]
      rfl
  have h1 := Circle.fundamentalGroupEquiv_map_mul g f⁻¹ x₀ γ
  rw [Circle.map_eq_one_of_lift (g * f⁻¹) ⟨D, hcont⟩ hexp x₀ γ, map_one,
    Circle.fundamentalGroupEquiv_map_inv'] at h1
  exact mul_inv_eq_one.1 h1.symm

variable {S : Set N}

/-- A product neighbourhood of the fibre over `1` of a map to the circle gives a collar of the fibre
along which the angle of the map increases. -/
theorem exists_collar {f : C(N, Circle)} {U : Set Circle} (hU : IsOpen U) (h1 : (1 : Circle) ∈ U)
    (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥S) (hf : ∀ x, ((h x).1 : Circle) = f x) :
    ∃ c : ↥S × ℝ → N, IsOpenEmbedding c ∧ (∀ x, f x = 1 → ∃ y, c (y, 0) = x) ∧
      (∀ y, f (c (y, 0)) = 1) ∧ ∀ y r, SignType.sign (f (c (y, r)) : ℂ).im = SignType.sign r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage Circle.exp.continuous) 0
    (show Circle.exp 0 ∈ U by rwa [Circle.exp_zero])
  let k := min (δ / 2) 1
  have hk : 0 < k := lt_min (by linarith) one_pos
  have hk1 : k ≤ 1 := min_le_right _ _
  have hkδ : k ≤ δ / 2 := min_le_left _ _
  have hsmall : ∀ r, |k * arctan r| < δ ∧ |k * arctan r| < π := fun r => by
    have h1 : |arctan r| < π / 2 := abs_lt.2 ⟨neg_pi_div_two_lt_arctan r, arctan_lt_pi_div_two r⟩
    rw [abs_mul, abs_of_pos hk]
    have h2 : k * |arctan r| ≤ δ / 2 * |arctan r| := by gcongr
    have h3 : k * |arctan r| ≤ 1 * |arctan r| := by gcongr
    exact ⟨by nlinarith [pi_le_four], by linarith [pi_pos]⟩
  obtain ⟨E, hE, hEr⟩ : ∃ E : ℝ → ↥U, IsOpenEmbedding E ∧
      ∀ r, (E r : Circle) = Circle.exp (k * arctan r) :=
    ⟨fun r => ⟨Circle.exp (0 + k * arctan r), hball (by
      rw [Metric.mem_ball, dist_eq, zero_add, sub_zero]
      exact (hsmall r).1)⟩,
      .of_comp _ hU.isOpenEmbedding_subtypeVal
        (Checks.DualSurface.isOpenEmbedding_exp_arctan hk (by linarith)),
      fun r => by simp only [zero_add]⟩
  have hfc : ∀ y r, f (h.symm (E r, y)) = Circle.exp (k * arctan r) := fun y r => by
    rw [← hf, h.apply_symm_apply, hEr]
  refine ⟨fun z => h.symm (E z.2, z.1), ?_, fun x hx => ?_, fun y => ?_, fun y r => ?_⟩
  · exact (hU.preimage f.continuous).isOpenEmbedding_subtypeVal.comp (h.symm.isOpenEmbedding.comp
      ((hE.prodMap .id).comp (Homeomorph.prodComm _ _).isOpenEmbedding))
  · have hxU : x ∈ f ⁻¹' U := by
      rw [mem_preimage, hx]
      exact h1
    refine ⟨(h ⟨x, hxU⟩).2, ?_⟩
    have e : (E 0, (h ⟨x, hxU⟩).2) = h ⟨x, hxU⟩ := Prod.ext (Subtype.ext (by
      rw [hEr, hf, hx, arctan_zero, mul_zero, Circle.exp_zero])) rfl
    simp only [e, h.symm_apply_apply]
  · rw [hfc, arctan_zero, mul_zero, Circle.exp_zero]
  · rw [hfc, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h2 := abs_lt.1 (hsmall r).2
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [sign_neg hr, sign_neg]
      exact sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hk (arctan_lt_zero.2 hr)) h2.1
    · simp
    · rw [sign_pos hr, sign_pos]
      exact sin_pos_of_pos_of_lt_pi (mul_pos hk (arctan_pos.2 hr)) h2.2

/-- Two maps to the circle with a common fibre that is locally connected cross it near each of its
points in the same direction or in opposite directions. -/
theorem exists_eventually_sign_eq [LocallyConnectedSpace ↥S] {f g : C(N, Circle)}
    (hfg : ∀ x, f x = 1 ↔ g x = 1) {c d : ↥S × ℝ → N} (hc : IsOpenEmbedding c)
    (hd : IsOpenEmbedding d) (hcf : ∀ y r, SignType.sign (f (c (y, r)) : ℂ).im = SignType.sign r)
    (hdg : ∀ y r, SignType.sign (g (d (y, r)) : ℂ).im = SignType.sign r)
    (hc0 : ∀ y, f (c (y, 0)) = 1) {s : N} {y z : ↥S} (hy : c (y, 0) = s) (hz : d (z, 0) = s) :
    (∀ᶠ x in 𝓝 s, SignType.sign (g x : ℂ).im = SignType.sign (f x : ℂ).im) ∨
      ∀ᶠ x in 𝓝 s, SignType.sign (g x : ℂ).im = -SignType.sign (f x : ℂ).im := by
  have hgs : g s = 1 := by rw [← hfg, ← hy, hc0]
  obtain ⟨O, hO, hOopen, hsO⟩ := eventually_nhds_iff.1 (eventually_im_eq_zero_iff hgs)
  obtain ⟨V, T, hV, hT, hyV, h0T, hVT⟩ := isOpen_prod_iff.1 (hOopen.preimage hc.continuous) y 0
    (by rwa [mem_preimage, hy])
  obtain ⟨V', hV'V, hV', hyV', hV'c⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› y V (hV.mem_nhds hyV)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT 0 h0T
  have him : ∀ y' ∈ V', ∀ r ∈ Ioo (-δ) δ, r ≠ 0 → (g (c (y', r)) : ℂ).im ≠ 0 := by
    intro y' hy' r hr hr0 h0
    have h1 := (hO _ (hVT (mk_mem_prod (hV'V hy') (hball (by
      rwa [Real.ball_eq_Ioo, zero_sub, zero_add]))))).1 h0
    have h2 := hcf y' r
    rw [(hfg _).2 h1, Circle.coe_one, Complex.one_im, sign_zero] at h2
    exact hr0 (sign_eq_zero_iff.1 h2.symm)
  -- the sign of the imaginary part of `g` is constant on each side
  have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ I →
      ∃ a : SignType, a ≠ 0 ∧ ∀ y' ∈ V', ∀ r ∈ I, SignType.sign (g (c (y', r)) : ℂ).im = a := by
    intro I hI hIδ h0I
    have hpre : IsPreconnected (c '' (V' ×ˢ I)) :=
      (hV'c.isPreconnected.prod hI).image _ hc.continuous.continuousOn
    have hcg : Continuous fun x => (g x : ℂ).im := by fun_prop
    rcases hpre.subset_or_subset (isOpen_lt continuous_const hcg) (isOpen_lt hcg continuous_const)
      (disjoint_left.2 fun x h1 h2 => lt_asymm (a := (0 : ℝ)) h1 h2) (by
        rintro _ ⟨⟨y', r⟩, ⟨hy', hr⟩, rfl⟩
        rcases lt_or_gt_of_ne (him y' hy' r (hIδ hr) fun h => h0I (h ▸ hr)) with h | h
        · exact .inr h
        · exact .inl h) with h | h
    · exact ⟨1, by decide, fun y' hy' r hr => sign_pos (h ⟨(y', r), ⟨hy', hr⟩, rfl⟩)⟩
    · exact ⟨-1, by decide, fun y' hy' r hr => sign_neg (h ⟨(y', r), ⟨hy', hr⟩, rfl⟩)⟩
  obtain ⟨a, ha0, ha⟩ := hside (Ioo 0 δ) isPreconnected_Ioo
    (fun r hr => ⟨by linarith [hr.1], hr.2⟩) fun h => lt_irrefl _ h.1
  obtain ⟨b, hb0, hb⟩ := hside (Ioo (-δ) 0) isPreconnected_Ioo
    (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) fun h => lt_irrefl _ h.2
  have hW : c '' (V' ×ˢ Ioo (-δ) δ) ∈ 𝓝 s :=
    (hc.isOpenMap _ (hV'.prod isOpen_Ioo)).mem_nhds ⟨(y, 0), ⟨hyV', by linarith, hδ⟩, hy⟩
  -- the two signs differ, since `g` takes values on both sides near `s`
  have hsome : ∀ t : SignType, t ≠ 0 → t = a ∨ t = b := by
    intro t ht
    have hlim : Tendsto (fun r : ℝ => d (z, r * (t : ℝ))) (𝓝[>] 0) (𝓝 s) := by
      have h1 : Continuous fun r : ℝ => d (z, r * (t : ℝ)) := hd.continuous.comp (by fun_prop)
      have h2 := h1.tendsto 0
      rw [zero_mul, hz] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨r, ⟨⟨y', r'⟩, ⟨hy', hr'⟩, he⟩, hr⟩ :=
      ((hlim.eventually hW).and self_mem_nhdsWithin).exists
    have h1 := hdg z (r * (t : ℝ))
    rw [← he, sign_mul, sign_pos hr, one_mul] at h1
    have h2 : SignType.sign (t : ℝ) = t := by cases t <;> simp
    rw [h2] at h1
    rcases lt_trichotomy r' 0 with h | rfl | h
    · exact .inr (h1.symm.trans (hb y' hy' r' ⟨hr'.1, h⟩))
    · rw [(hfg _).1 (hc0 y'), Circle.coe_one, Complex.one_im, sign_zero] at h1
      exact absurd h1.symm ht
    · exact .inl (h1.symm.trans (ha y' hy' r' ⟨h, hr'.2⟩))
  have hab : b = -a := by
    have h0 : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → (1 = a ∨ 1 = b) → (-1 = a ∨ -1 = b) → b = -a := by
      decide
    exact h0 a b ha0 hb0 (hsome 1 (by decide)) (hsome (-1) (by decide))
  have key : ∀ᶠ x in 𝓝 s, SignType.sign (g x : ℂ).im = a * SignType.sign (f x : ℂ).im := by
    filter_upwards [hW] with x hx
    obtain ⟨⟨y', r⟩, ⟨hy', hr⟩, rfl⟩ := hx
    rw [hcf]
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [hb y' hy' r ⟨hr.1, h⟩, hab, sign_neg h, mul_neg_one]
    · rw [(hfg _).1 (hc0 y'), sign_zero, mul_zero, Circle.coe_one, Complex.one_im, sign_zero]
    · rw [ha y' hy' r ⟨h, hr.2⟩, sign_pos h, mul_one]
  rcases SignType.trichotomy a with rfl | rfl | rfl
  · exact .inr (by simpa using key)
  · exact absurd rfl ha0
  · exact .inl (by simpa using key)

/-- A surface dual to a class is the fibre over `1` of a map to the circle in that class, with a
collar along which the angle of the map increases. -/
theorem exists_map_collar_of_isDualSurface {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : IsDualSurface φ S) :
    ∃ (f : C(N, Circle)) (c : ↥S × ℝ → N), (∀ x, f x = 1 ↔ x ∈ S) ∧
      (∀ γ : FundamentalGroup N x₀,
        Circle.fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) ∧
      IsOpenEmbedding c ∧ (∀ x ∈ S, ∃ y, c (y, 0) = x) ∧ (∀ y, f (c (y, 0)) = 1) ∧
      ∀ y r, SignType.sign (f (c (y, r)) : ℂ).im = SignType.sign r := by
  obtain ⟨f, p, U, h, hU, hpU, hS, hf, hφ⟩ := h
  let f' : C(N, Circle) := f * ContinuousMap.const N p⁻¹
  have hf' : ∀ x, f' x = f x * p⁻¹ := fun _ => rfl
  have hfS : ∀ x, f' x = 1 ↔ x ∈ S := fun x => by
    rw [hf', mul_inv_eq_one, ← hS]
    rfl
  have hpre : f' ⁻¹' {z | z * p ∈ U} = f ⁻¹' U := by
    ext x
    simp [hf']
  have hk : ∀ z : Circle, z ∈ U ↔ Homeomorph.mulRight p⁻¹ z ∈ {z | z * p ∈ U} := fun z => by simp
  obtain ⟨c, hc, hcS, hc0, hcf⟩ := exists_collar (f := f') (U := {z | z * p ∈ U}) (S := S)
    (hU.preimage (continuous_mul_const p)) (by simpa using hpU)
    ((Homeomorph.setCongr hpre).trans
      (h.trans (((Homeomorph.mulRight p⁻¹).subtype hk).prodCongr (Homeomorph.refl _))))
    fun x => by
      show ((h ⟨x, hpre ▸ x.2⟩).1 : Circle) * p⁻¹ = f x * p⁻¹
      rw [hf]
  refine ⟨f', c, hfS, fun γ => ?_, hc, fun x hx => hcS x ((hfS x).2 hx), hc0, hcf⟩
  rw [Circle.fundamentalGroupEquiv_map_mul,
    Circle.map_eq_one_of_forall_eq (ContinuousMap.const N p⁻¹) p⁻¹ fun _ => rfl, map_one, mul_one,
    ← hφ]
  exact (Circle.ofAdd_round_monodromy_exp _ _).symm

/-- **A connected surface is dual to one class, up to sign.**  A connected and locally connected
subset that is dual to the classes `φ` and `ψ` determines them up to sign: `ψ = ± φ`. -/
theorem eq_or_eq_inv_of_isDualSurface [PreconnectedSpace ↥S] [LocallyConnectedSpace ↥S] {x₀ : N}
    {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : IsDualSurface φ S)
    (hψ : IsDualSurface ψ S) : ψ = φ ∨ ψ = φ⁻¹ := by
  obtain ⟨f, c, hfS, hf, hc, hcS, hc0, hcf⟩ := exists_map_collar_of_isDualSurface hφ
  obtain ⟨g, d, hgS, hg, hd, hdS, -, hdg⟩ := exists_map_collar_of_isDualSurface hψ
  have hfg : ∀ x, f x = 1 ↔ g x = 1 := fun x => (hfS x).trans (hgS x).symm
  have hopen : ∀ p : N → Prop, IsOpen {s : ↥S | ∀ᶠ x in 𝓝 (s : N), p x} := fun p =>
    isOpen_setOfPred_eventually_nhds.preimage continuous_subtype_val
  have hcover : (univ : Set ↥S) ⊆
      {s : ↥S | ∀ᶠ x in 𝓝 (s : N), SignType.sign (g x : ℂ).im = SignType.sign (f x : ℂ).im} ∪
      {s : ↥S | ∀ᶠ x in 𝓝 (s : N),
        SignType.sign (g x : ℂ).im = -SignType.sign (f x : ℂ).im} := fun s _ => by
    obtain ⟨y, hy⟩ := hcS s s.2
    obtain ⟨z, hz⟩ := hdS s s.2
    exact exists_eventually_sign_eq hfg hc hd hcf hdg hc0 hy hz
  have hdisj : Disjoint
      {s : ↥S | ∀ᶠ x in 𝓝 (s : N), SignType.sign (g x : ℂ).im = SignType.sign (f x : ℂ).im}
      {s : ↥S | ∀ᶠ x in 𝓝 (s : N),
        SignType.sign (g x : ℂ).im = -SignType.sign (f x : ℂ).im} := by
    refine disjoint_left.2 fun s h1 h2 => ?_
    obtain ⟨y, hy⟩ := hcS s s.2
    have hlim : Tendsto (fun r : ℝ => c (y, r)) (𝓝[>] 0) (𝓝 s) := by
      have h3 : Continuous fun r : ℝ => c (y, r) := hc.continuous.comp (by fun_prop)
      have h4 := h3.tendsto 0
      rw [hy] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨r, ⟨h5, h6⟩, hr⟩ :=
      ((hlim.eventually (Filter.Eventually.and h1 h2)).and self_mem_nhdsWithin).exists
    have h7 := h5.symm.trans h6
    rw [hcf, sign_pos hr] at h7
    exact absurd h7 (by decide)
  rcases isPreconnected_univ.subset_or_subset (hopen _) (hopen _) hdisj hcover with h | h
  · refine .inl (MonoidHom.ext fun γ => ?_)
    rw [← hg, ← hf]
    exact fundamentalGroupEquiv_map_eq_of_sign_eq hfg
      (fun s hs => h (mem_univ (⟨s, (hfS s).1 hs⟩ : ↥S))) x₀ γ
  · refine .inr (MonoidHom.ext fun γ => ?_)
    rw [MonoidHom.inv_apply, ← hg, ← hf, ← Circle.fundamentalGroupEquiv_map_inv']
    refine fundamentalGroupEquiv_map_eq_of_sign_eq (f := f⁻¹)
      (fun x => (inv_eq_one (a := f x)).trans (hfg x)) (fun s hs => ?_) x₀ γ
    filter_upwards [h (mem_univ (⟨s, (hfS s).1 (inv_eq_one.1 hs)⟩ : ↥S))] with x hx
    rw [hx, ← Left.sign_neg]
    exact congrArg SignType.sign (by simp)

/-- Compact orientable surfaces, with or without boundary, are locally connected. -/
theorem locallyConnectedSpace_of_hasChiMinus {F : Type*} [TopologicalSpace F] {c : ℕ}
    (h : Surface.HasChiMinus F c) : LocallyConnectedSpace F := by
  choose ψ hψ using exists_halfPlane_chart h
  let _ : ChartedSpace (EuclideanHalfSpace 2) F :=
    { atlas := range ψ
      chartAt := ψ
      mem_chart_source := hψ
      chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) F
  infer_instance

end FurtherTheorems.DualSurface
