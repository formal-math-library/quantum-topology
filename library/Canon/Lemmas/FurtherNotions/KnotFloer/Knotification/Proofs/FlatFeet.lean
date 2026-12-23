/-
The side of a diagram of a link made flat at the feet of a one-handle.
-/
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.Feet
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.FlatGerm
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.Slope

/-!
# Flat feet

A one-handle joins two components of a link at two balls in which the link is a diameter.  A placed
diagram of the link is moved so that its surface crosses the link at the two centres and is flat
near them.

## Main result

* `FurtherNotions.KnotFloer.exists_isPlacedFor_hasFlatFeet`.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.MOV

variable {M N : Canon.ClosedOrientedManifold 3} {r l : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}
  {U : Set M.carrier} {b : EuclideanSpace ℝ (Fin 3) → M.carrier}

/-- A function which is zero at a point and not negative after it does not fall there. -/
private theorem nonneg_of_hasDerivAt {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) (h0 : f s = 0)
    (h : ∀ᶠ t in 𝓝[>] s, 0 ≤ f t) : 0 ≤ f' := by
  have h1 : Tendsto (slope f s) (𝓝[>] s) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hts
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg ht (sub_nonneg.2 (le_of_lt hts))

/-- In a ball in which the link is the first axis a smooth function which grows along the link, run
with the sign `σ`, grows along the axis. -/
private theorem fderiv_pos (hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0)
    (hL : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0)
    (hbi : InjOn b (ball 0 1)) {h : M.carrier → ℝ} (hh : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ h (b 0))
    (h0 : h (b 0) = 0) {c : Fin r} {s σ : ℝ} (hs : L c s = b 0) (hd : deriv (h ∘ L c) s ≠ 0)
    (hσ0 : σ ≠ 0)
    (hσ : ∀ᶠ t in 𝓝[>] s, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, L c t = b y ∧ 0 ≤ σ * y 0)
    (hσ' : ∀ᶠ t in 𝓝[>] s, 0 ≤ σ * h (L c t)) :
    0 < fderiv ℝ (h ∘ b) 0 (EuclideanSpace.single 0 1) := by
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => hb.localInverse (L c t)
  have hys : y s = 0 := by
    show hb.localInverse (L c s) = 0
    rw [hs, hb.localInverse_left_inv hb.localInverse_mem_target]
  have hyd : DifferentiableAt ℝ y s := by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ hb.localInverse (L c s) := hs ▸ hb.localInverse_contMDiffAt
    exact ((h1.comp s (L.contMDiff c).contMDiffAt).mdifferentiableAt (by simp)).differentiableAt
  have hby : ∀ᶠ t in 𝓝 s, L c t = b (y t) ∧ y t ∈ ball 0 1 := by
    have h1 : ∀ᶠ t in 𝓝 s, L c t ∈ hb.localInverse.source :=
      (L.contMDiff c).continuous.continuousAt (by
        rw [hs]; exact hb.localInverse.open_source.mem_nhds hb.localInverse_mem_source)
    have h2 : Tendsto y (𝓝 s) (𝓝 0) := hys ▸ hyd.continuousAt.tendsto
    filter_upwards [h1, h2.eventually (ball_mem_nhds 0 one_pos)] with t ht ht'
    exact ⟨(hb.localInverse_right_inv ht).symm, ht'⟩
  have hy0 : HasDerivAt (fun t => y t 0) (deriv y s 0) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hyd.hasDerivAt
  have hax : y =ᶠ[𝓝 s] fun t => y t 0 • EuclideanSpace.single 0 1 := by
    filter_upwards [hby] with t ⟨ht, hm⟩
    obtain ⟨h1, h2⟩ := (hL _ hm).1 (ht ▸ L.apply_mem_carrier c t)
    ext i
    fin_cases i <;> simp [h1, h2]
  have hdy : deriv y s = deriv y s 0 • EuclideanSpace.single 0 1 := by
    conv_lhs => rw [hax.deriv_eq]
    exact (hy0.smul_const _).deriv
  have hhb : HasFDerivAt (h ∘ b) (fderiv ℝ (h ∘ b) 0) (y s) := by
    rw [hys]
    exact ((hh.comp 0 hb.contMDiffAt).mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
  set D := fderiv ℝ (h ∘ b) 0 (EuclideanSpace.single 0 1) with hD
  have hcomp : HasDerivAt (h ∘ L c) (deriv y s 0 * D) s := by
    have h1 := hhb.comp_hasDerivAt s hyd.hasDerivAt
    rw [hdy, map_smul, smul_eq_mul, ← hD] at h1
    exact h1.congr_of_eventuallyEq (hby.mono fun t ht => congrArg h ht.1)
  have e1 : 0 ≤ σ * deriv y s 0 := by
    refine nonneg_of_hasDerivAt (hy0.const_mul σ) (by simp [hys]) ?_
    filter_upwards [hσ, hby.filter_mono nhdsWithin_le_nhds] with t ⟨v, hv, hvt, hpos⟩ ⟨ht, hm⟩
    rwa [hbi hm hv (ht.symm.trans hvt)]
  have e2 : 0 ≤ σ * (deriv y s 0 * D) :=
    nonneg_of_hasDerivAt (hcomp.const_mul σ) (by simp [hs, h0]) hσ'
  have hne : deriv y s 0 * D ≠ 0 := hcomp.deriv ▸ hd
  by_contra! hle
  have h1 : σ * (deriv y s 0 * D) ≤ 0 := by
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos e1 hle
  exact mul_ne_zero hσ0 hne (le_antisymm h1 e2)

/-- **A flat foot.**  A set bounded by a surface across the first axis of a ball is made a
half-space near the centre, with the link at rest. -/
private theorem exists_diffeomorph_flatFoot
    (hb : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b y)
    (hbi : InjOn b (ball 0 1))
    (hL : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b y ∈ L.carrier ↔ y 1 = 0 ∧ y 2 = 0)
    {h : M.carrier → ℝ} (hh : ∀ᶠ y in 𝓝 (b 0), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ h y)
    (hU : ∀ᶠ y in 𝓝 (b 0), y ∈ U ↔ h y < 0) (h0 : h (b 0) = 0)
    (hd : 0 < fderiv ℝ (h ∘ b) 0 (EuclideanSpace.single 0 1)) :
    ∃ Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation Ψ ∧
      (∀ x ∉ b '' ball 0 1, Ψ x = x) ∧ (∀ x ∈ L.carrier, Ψ x = x) ∧
        ∀ᶠ y in 𝓝 0, b y ∈ Ψ '' U ↔ y 0 < 0 := by
  have h0b : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1 := mem_ball_self one_pos
  have hbc : ContinuousAt b 0 := (hb 0 h0b).contMDiffAt.continuousAt
  obtain ⟨Θ, hΘ, hfix, hflat⟩ := exists_isSupportedFamily_flatten (h := h ∘ b) (by
    filter_upwards [hbc.eventually hh, ball_mem_nhds 0 one_pos] with y hy hy'
    exact (hy.comp y (hb y hy').contMDiffAt).contDiffAt) h0 hd isOpen_ball h0b
  obtain ⟨hs, hs0, ⟨Θ', hΘ', hinv⟩, C, hC, hCb, hCfix⟩ := id hΘ
  obtain ⟨Ψ, hor, hout, hin⟩ := Manifold.exists_diffeomorph_implantOn
    (Manifold.Orientation.ofOther M.orientation) isOpen_ball hb hbi
    (C := C) (φ := Θ) ⟨hs, hs0, hC, hCfix, hΘ.bijective, hΘ.det_fderiv_pos⟩ hCb
  refine ⟨Ψ, (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hor,
    fun x hx => hout x fun hm => hx (image_mono hCb hm), fun x hx => ?_, ?_⟩
  · by_cases hxC : x ∈ b '' C
    · obtain ⟨y, hy, rfl⟩ := hxC
      obtain ⟨h1, h2⟩ := (hL y (hCb hy)).1 hx
      rw [hin y (hCb hy), hfix 1 y h1 h2]
    · exact hout x hxC
  · have h1 : Θ' 1 0 = 0 := by
      conv_lhs => rw [← hfix 1 0 rfl rfl]
      exact (hinv 1 0).1
    have hc : Tendsto (Θ' 1) (𝓝 0) (𝓝 0) :=
      (show Continuous (Θ' 1) from
        (hΘ'.comp (contDiff_const.prodMk contDiff_id)).continuous).tendsto' _ _ h1
    filter_upwards [hc.eventually hflat, hc.eventually (hbc.eventually hU),
      hc.eventually (ball_mem_nhds 0 one_pos)] with y hy hyU hyb
    rw [(hinv 1 y).2] at hy
    rw [← hy, comp_apply, ← hyU]
    conv_lhs => rw [← (hinv 1 y).2, ← hin _ hyb]
    exact Ψ.injective.mem_set_image

variable {k : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r} {e : P.D.Surface → M.carrier}

/-- A crossing is moved along its component to any given point, with the other components at
rest. -/
private theorem exists_isPlacedFor_turn (hP : P.IsPlacedFor L comp U e)
    (hs : ∀ x ∈ range P.w ∪ range P.z, HasSlope L U (e x)) {c : Fin r} {p q : M.carrier}
    (hp : p ∈ range (L c)) (hq : q ∈ range (L c)) :
    ∃ (U' : Set M.carrier) (e' : P.D.Surface → M.carrier), P.IsPlacedFor L comp U' e' ∧
      (∀ x ∈ range P.w ∪ range P.z, HasSlope L U' (e' x)) ∧ (∀ x, e x = p → e' x = q) ∧
        ∀ c' ≠ c, ∀ x, e x ∈ range (L c') → e' x = e x := by
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  obtain ⟨Ψ, hor, hΨ⟩ := exists_diffeomorph_turn L c (t - s)
  refine ⟨_, _, isPlacedFor_of_apply_add (hP.mapDiffeo Ψ hor) _ fun c v => hΨ c v,
    fun x hx => ((hs x hx).map Ψ).of_apply_add _ fun c v => hΨ c v, fun x hx => ?_,
    fun c' hc' x ⟨v, hv⟩ => ?_⟩
  · rw [comp_apply, hx, hΨ, if_pos rfl, add_sub_cancel]
  · rw [comp_apply, ← hv, hΨ, if_neg hc', add_zero]

variable {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}

/-- One foot made flat, where the link runs out of the set at the first foot and into it at the
second. -/
private theorem exists_flatFoot (h : IsLinkNeck i G b a L L') (j : Bool)
    (hsl : HasSlope L U (b j 0)) {θ : ℝ} (hθ : L (a j) θ = b j 0)
    (hcr : ∀ᶠ u in 𝓝[>] (0 : ℝ), L (a j) (θ + u) ∈ bif j then Uᶜ else U) :
    ∃ Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation Ψ ∧
      (∀ x ∉ b j '' ball 0 1, Ψ x = x) ∧ (∀ x ∈ L.carrier, Ψ x = x) ∧
        ∀ᶠ y in 𝓝 0, b j y ∈ Ψ '' U ↔ y 0 < 0 := by
  have hloc : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j) y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz =>
        (h.contMDiffOn_ball j).contMDiffAt (isOpen_ball.mem_nhds hz))
      (h.bijective_mfderiv_ball j y hy)
  obtain ⟨f, hf, hU, hf0, hd⟩ := hsl
  obtain ⟨s, hs, hray⟩ := h.centre j
  have h0b : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1 := mem_ball_self one_pos
  refine exists_diffeomorph_flatFoot hloc (h.injOn_ball j) (h.ball_mem_link j) hf hU hf0 ?_
  refine fderiv_pos (σ := bif j then 1 else -1) (hloc 0 h0b) (h.ball_mem_link j) (h.injOn_ball j)
    hf.self_of_nhds hf0 hs (hd _ s hs) (by cases j <;> simp) (hray.mono ?_) ?_
  · rintro t ⟨y, hy, hty, hpos⟩
    refine ⟨y, hy, hty, ?_⟩
    cases j <;> simpa using hpos.le
  · obtain ⟨-, n, hn⟩ := L.injective (hs.trans hθ.symm)
    have h1 : Tendsto (fun t => t - s) (𝓝[>] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right s).tendsto' s 0 (sub_self s)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : s < t) =>
          mem_Ioi.2 (sub_pos.2 ht)⟩
    have h2 : ∀ᶠ t in 𝓝 s, L (a j) t ∈ U ↔ f (L (a j) t) < 0 :=
      ((L.contMDiff (a j)).continuous.tendsto' s _ hs).eventually hU
    filter_upwards [h1.eventually hcr, h2.filter_mono nhdsWithin_le_nhds] with t ht ht'
    rw [show θ + (t - s) = t - n * (2 * Real.pi) by linarith,
      (L.periodic (a j)).sub_int_mul_eq n] at ht
    cases j
    · simpa using (ht'.1 ht).le
    · simpa using not_lt.1 fun hlt => ht (ht'.2 hlt)

/-- **Flat feet.**  A placed diagram is moved so that its side is flat at the feet of a handle.  The
feet are put at the basepoint of a pair on the one component and at the further point of a pair on
the other. -/
theorem exists_isPlacedFor_hasFlatFeet (h : IsLinkNeck i G b a L L') {comp : Fin k → Fin (l + 1)}
    (hP : P.IsPlacedFor L comp U e) {m : Bool → Fin k} (hm : ∀ j, comp (m j) = a j) :
    ∃ (U' : Set M.carrier) (e' : P.D.Surface → M.carrier), ∃ r ∈ Ioc (0 : ℝ) 1,
      P.IsPlacedFor L comp U' e' ∧ HasFlatFeet P U' e' (fun j y => b j (r • y)) m := by
  have hne : a true ≠ a false := h.injective_component.ne (by simp)
  choose s hs hray using h.centre
  -- the crossings are moved to the centres
  obtain ⟨U₁, e₁, hP₁, hs₁⟩ := exists_isPlacedFor_hasSlope hP
  obtain ⟨U₂, e₂, hP₂, hs₂, hw₂, -⟩ := exists_isPlacedFor_turn hP₁ hs₁ (c := a true)
    (p := e₁ (P.w (m true))) (q := b true 0) (by
      obtain ⟨θ, hθ, -⟩ := hP₁.crossesOut (m true)
      exact hm true ▸ ⟨θ, (L.toCircle_exp _ θ).symm.trans hθ⟩) ⟨s true, hs true⟩
  obtain ⟨U₃, e₃, hP₃, hs₃, hz₃, hw₃⟩ := exists_isPlacedFor_turn hP₂ hs₂ (c := a false)
    (p := e₂ (P.z (m false))) (q := b false 0) (by
      obtain ⟨θ, hθ, -⟩ := hP₂.crossesIn (m false)
      exact hm false ▸ ⟨θ, (L.toCircle_exp _ θ).symm.trans hθ⟩) ⟨s false, hs false⟩
  have hw : e₃ (P.w (m true)) = b true 0 := by
    rw [hw₃ _ hne _ ⟨s true, (hs true).trans (hw₂ _ rfl).symm⟩, hw₂ _ rfl]
  have hz : e₃ (P.z (m false)) = b false 0 := hz₃ _ rfl
  have hLk : ∀ {Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}, (∀ x ∈ L.carrier, Ψ x = x) →
      L.mapDiffeo Ψ = L := fun hΨ => Knot.Link.ext fun c t => hΨ _ (L.apply_mem_carrier c t)
  have hmem : ∀ j, b j 0 ∈ L.carrier := fun j => hs j ▸ L.apply_mem_carrier _ _
  -- the first foot
  obtain ⟨θ, hθ, hcr⟩ := hm true ▸ hP₃.crossesOut (m true)
  obtain ⟨Ψ, hor, hΨ, hΨL, hflat⟩ := exists_flatFoot h true (hw ▸ hs₃ _ (.inl ⟨_, rfl⟩))
    ((L.toCircle_exp _ θ).symm.trans (hθ.trans hw)) (hcr.mono fun u hu hm =>
      hu.1 (subset_closure (by rwa [Knot.Link.toCircle_exp])))
  have hP₄ := hLk hΨL ▸ hP₃.mapDiffeo Ψ hor
  have hz' : Ψ (e₃ (P.z (m false))) = b false 0 := by rw [hz, hΨL _ (hmem _)]
  have hs₄ : HasSlope L (Ψ '' U₃) (b false 0) := by
    have := (hs₃ (P.z (m false)) (.inr ⟨_, rfl⟩)).map Ψ
    rwa [hLk hΨL, hz'] at this
  -- the second foot
  obtain ⟨θ', hθ', hcr'⟩ := hm false ▸ hP₄.crossesIn (m false)
  obtain ⟨Ψ', hor', hΨ', hΨL', hflat'⟩ := exists_flatFoot h false hs₄
    ((L.toCircle_exp _ θ').symm.trans (hθ'.trans hz')) (hcr'.mono fun u hu =>
      L.toCircle_exp (a false) (θ' + u) ▸ hu.1)
  have hflat₁ : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), b true y ∈ Ψ' '' (Ψ '' U₃) ↔ y 0 < 0 := by
    filter_upwards [hflat, ball_mem_nhds 0 one_pos] with y hy hyb
    rw [← hy]
    conv_lhs => rw [← hΨ' (b true y) fun hm =>
      disjoint_left.1 h.disjoint_ball (mem_image_of_mem _ hyb) hm]
    exact Ψ'.injective.mem_set_image
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1 hflat₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 hflat'
  have hr : 0 < min 1 (min r₁ r₂) := lt_min one_pos (lt_min hr₁ hr₂)
  refine ⟨_, _, min 1 (min r₁ r₂), ⟨hr, min_le_left _ _⟩, hLk hΨL' ▸ hP₄.mapDiffeo Ψ' hor', ?_, ?_,
    fun j y hy => ?_⟩
  · simp only [comp_apply, hw, smul_zero, hΨL _ (hmem _), hΨL' _ (hmem _)]
  · simp only [comp_apply, hz, smul_zero, hΨL _ (hmem _), hΨL' _ (hmem _)]
  · have hy' : min 1 (min r₁ r₂) • y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (min r₁ r₂) := by
      rw [mem_ball_zero_iff] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith [min_le_right 1 (min r₁ r₂), norm_nonneg y]
    have hs : (min 1 (min r₁ r₂) • y) 0 < 0 ↔ y 0 < 0 := by
      rw [PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun h => by by_contra! h'; exact absurd h (not_lt.2 (mul_nonneg hr.le h')),
        fun h => mul_neg_of_pos_of_neg hr h⟩
    rw [← hs]
    cases j
    · exact hball₂ _ (ball_subset_ball (min_le_right _ _) hy')
    · exact hball₁ _ (ball_subset_ball (min_le_left _ _) hy')

end FurtherNotions.KnotFloer

end
