/-
The turns of the paths of a one-manifold, and its ends.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MovedTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.WeightedEnds

/-!
# Paths over a one-manifold that pass the origin

Let each point of an oriented one-manifold have a path in the plane.  The number of turns of this
path about the origin only changes where it passes the origin.  So the turns near the ends of the
one-manifold, with the signs of the ends, add up to the signed number of these passages.

## Main definitions

* `SymplecticKhovanov.IsPassage C γ w κ T L`: at the point `w` the path passes the origin.

## Main results

* `SymplecticKhovanov.IsPassage.of_hasFDerivAt`: passages from differentials.
* `SymplecticKhovanov.IsPassage.hasJump`: the change of the turns at such a point.
* `SymplecticKhovanov.finite_setOf_exists_eq_zero`: there are finitely many such points.
* `SymplecticKhovanov.sum_sign_mul_turnsBetween_eq`: **the turns at the ends** of the one-manifold.
-/

open Set Filter Topology ContinuousLog FloerAnalysis

noncomputable section

namespace SymplecticKhovanov

variable {M : Type*} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))} {γ : M → ℝ → ℂ} {p q : ℂ}
  {w : M} {κ : ℝ → M} {T : Finset ℝ} {L : ℝ → ℂ →L[ℝ] ℂ}

/-- The turns of a path without the origin are those of the paths nearby. -/
theorem eventually_turnsBetween_eq
    (hγ : ContinuousOn (fun x : M × ℝ => γ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ w, 0 < (γ w 0 / p).re) (hq : ∀ w, 0 < (γ w 1 / q).re)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, γ w t ≠ 0) :
    ∀ᶠ u in 𝓝 w, turnsBetween p q (γ u) = turnsBetween p q (γ w) := by
  set P : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPm : ∀ t, P t ∈ Icc (0 : ℝ) 1 := fun t => Subtype.prop _
  have hPi : ∀ t ∈ Icc (0 : ℝ) 1, P t = t := fun t ht => by simp [P, projIcc_of_mem _ ht]
  have hγ' : Continuous fun x : M × ℝ => γ x.1 (P x.2) :=
    hγ.comp_continuous (f := fun x : M × ℝ => (x.1, P x.2)) (by fun_prop) fun x =>
      ⟨mem_univ _, hPm _⟩
  have hw' : Continuous fun x : M × ℝ => γ w (P x.2) :=
    hγ'.comp (by fun_prop : Continuous fun x : M × ℝ => (w, x.2))
  have hc : ∀ u, ContinuousOn (γ u) (Icc 0 1) := fun u =>
    hγ.comp (by fun_prop : Continuous fun t : ℝ => (u, t)).continuousOn fun t ht => ⟨mem_univ u, ht⟩
  filter_upwards [(isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := w) (P := fun u t => ‖γ u (P t) - γ w (P t)‖ < ‖γ w (P t)‖) fun t ht =>
      (hγ'.sub hw').norm.continuousAt.eventually_lt hw'.norm.continuousAt
        (by simpa using hw _ (hPm t))] with u hu
  exact turnsBetween_eq (hc w) (hc u) (fun t ht => by simpa [hPi t ht] using hu t ht) (hp w) (hp u)
    (hq w) (hq u)

/-- Along the curve `κ`, which runs through the one-manifold in the direction of its coordinates,
the path over the point `w` passes the origin, transversally with the differentials `L`, at the
times `T`, and no other path nearby does. -/
structure IsPassage (C : Set (Set M × (M → ℝ))) (γ : M → ℝ → ℂ) (w : M) (κ : ℝ → M) (T : Finset ℝ)
    (L : ℝ → ℂ →L[ℝ] ℂ) : Prop where
  apply_zero : κ 0 = w
  continuousAt : ∀ᶠ s in 𝓝 0, ContinuousAt κ s
  isDirectedAt : GLUB.IsDirectedAt C κ 1 0
  eq_zero : ∀ᶠ s in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, γ (κ s) t = 0 → s = 0 ∧ t ∈ T
  hasFDerivAt : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1 ∧ γ w t = 0 ∧ planeDet (L t) ≠ 0 ∧
    HasFDerivAt (fun z : ℂ => γ (κ z.re) z.im) (L t) (t * Complex.I)

/-- A curve through a point whose path passes the origin finitely often, each time with an
invertible differential. -/
theorem IsPassage.of_hasFDerivAt (h0 : κ 0 = w) (hκ : ∀ᶠ s in 𝓝 0, ContinuousAt κ s)
    (hd : GLUB.IsDirectedAt C κ 1 0)
    (hγ : ContinuousOn (fun x : M × ℝ => γ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, γ w t = 0 → t ∈ T)
    (hL : ∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1 ∧ γ w t = 0 ∧ planeDet (L t) ≠ 0 ∧
      HasFDerivAt (fun z : ℂ => γ (κ z.re) z.im) (L t) (t * Complex.I)) :
    IsPassage C γ w κ T L := by
  refine ⟨h0, hκ, hd, ?_, hL⟩
  have key : ∀ᶠ s in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → γ (κ s) t = 0 →
      s = 0 ∧ t ∈ T := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    by_cases htT : t ∈ T
    · obtain ⟨-, -, hdet, hder⟩ := hL t htT
      obtain ⟨k, -, hk⟩ := (L t).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2
        fun z hz => by_contra fun h => apply_ne_zero hdet h hz)
      have h1 := eventually_nhdsWithin_iff.1 (hder.eventually_ne (c := 0) ⟨k, hk⟩)
      have h2 : Tendsto (fun x : ℝ × ℝ => (x.1 + x.2 * Complex.I : ℂ)) (𝓝 (0, t))
          (𝓝 (t * Complex.I)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [h2.eventually h1] with x hx _ hx0
      have h3 : (x.1 + x.2 * Complex.I : ℂ) = t * Complex.I := by
        by_contra hne
        exact hx hne (by simpa using hx0)
      have h4 : x.2 = t := by simpa using congrArg Complex.im h3
      exact ⟨by simpa using congrArg Complex.re h3, h4 ▸ htT⟩
    · have h1 : Tendsto (fun x : ℝ × ℝ => (κ x.1, x.2)) (𝓝[univ ×ˢ Icc 0 1] (0, t))
          (𝓝[univ ×ˢ Icc 0 1] (w, t)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_mem_nhdsWithin.mono fun x hx => ⟨mem_univ _, hx.2⟩)
        have h2 := hκ.self_of_nhds.tendsto
        rw [h0] at h2
        exact ((h2.comp (continuous_fst.tendsto' ((0 : ℝ), t) 0 rfl)).prodMk_nhds
          (continuous_snd.tendsto' ((0 : ℝ), t) t rfl)).mono_left nhdsWithin_le_nhds
      have h2 := ((hγ (w, t) ⟨mem_univ _, ht⟩).tendsto.comp h1).eventually_ne
        fun h => htT (hT t ht h)
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with x hx hx1 hx0
      exact absurd hx0 (hx ⟨mem_univ _, hx1⟩)
  exact key.mono fun s hs t ht => hs t ht ht

/-- No other path near a path that passes the origin does so. -/
theorem IsPassage.eventually_ne_zero (h : IsPassage C γ w κ T L)
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) (hC : GLUB.IsOrientingFamily C) :
    ∀ᶠ u in 𝓝 w, u ≠ w → ∀ t ∈ Icc (0 : ℝ) 1, γ u t ≠ 0 := by
  obtain ⟨c, hc, hwc⟩ := hC.exists_mem w
  obtain ⟨δ₁, hδ₁, hmono⟩ := h.isDirectedAt c hc (h.apply_zero.symm ▸ hwc)
  obtain ⟨δ₂, hδ₂, hnear⟩ := Metric.eventually_nhds_iff_ball.1 (h.continuousAt.and h.eq_zero)
  have h0 : (0 : ℝ) ∈ Metric.ball 0 δ₂ ∩ Ioo (0 - δ₁) (0 + δ₁) :=
    ⟨Metric.mem_ball_self hδ₂, by linarith, by linarith⟩
  have ho := GLUB.isOpen_image_of_injOn_line (fun t => ⟨.refl ℝ, mem_univ t⟩) hM
    (Metric.isOpen_ball.inter isOpen_Ioo) (fun s hs => (hnear s hs.1).1.continuousWithinAt)
    fun s hs s' hs' hss => hmono.injOn hs.2 hs'.2 (congrArg (fun u => ((1 : ℤ) : ℝ) * c.2 u) hss)
  filter_upwards [h.apply_zero ▸ ho.mem_nhds (mem_image_of_mem κ h0)] with u hu hne t ht hut
  obtain ⟨s, hs, rfl⟩ := hu
  exact hne (((hnear s hs.1).2 t ht hut).1 ▸ h.apply_zero)

/-- **The change of the turns** at a point whose path passes the origin. -/
theorem IsPassage.hasJump (h : IsPassage C γ w κ T L)
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) (hC : GLUB.IsOrientingFamily C)
    (hγ : ContinuousOn (fun x : M × ℝ => γ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ w, 0 < (γ w 0 / p).re) (hq : ∀ w, 0 < (γ w 1 / q).re) :
    GLUB.HasJump C (fun u => turnsBetween p q (γ u)) w (∑ t ∈ T, orientationSign (L t)) := by
  classical
  obtain ⟨c, hc, hwc⟩ := hC.exists_mem w
  obtain ⟨δ₁, hδ₁, hmono⟩ := h.isDirectedAt c hc (h.apply_zero.symm ▸ hwc)
  obtain ⟨δ₂, hδ₂, hnear⟩ := Metric.eventually_nhds_iff.1 (h.continuousAt.and h.eq_zero)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hnear' : ∀ s ∈ Ioo (-δ) δ, _ := fun s hs => hnear (y := s) (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.2 hs).trans_le (min_le_right _ _))
  have hκ : ContinuousOn κ (Ioo (-δ) δ) := fun s hs => (hnear' s hs).1.continuousWithinAt
  have hmono' : StrictMonoOn (fun s => c.2 (κ s)) (Ioo (-δ) δ) :=
    (hmono.congr fun s _ => by simp).mono (by
      rw [zero_sub, zero_add]
      exact Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have key : ∀ a ∈ Ioo (-δ) 0, ∀ b ∈ Ioo 0 δ, turnsBetween p q (γ (κ b)) -
      turnsBetween p q (γ (κ a)) = ∑ t ∈ T, orientationSign (L t) := fun a ha b hb => by
    have hsub : Icc a b ⊆ Ioo (-δ) δ := fun s hs =>
      ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hκ' : ContinuousOn (fun z : ℂ => (κ z.re, z.im)) (Icc a b ×ℂ Icc 0 1) :=
      (hκ.comp (by fun_prop) fun z hz => hsub hz.1).prodMk (by fun_prop)
    have h1 := turnsBetween_sub_turnsBetween (p := p) (q := q) (f := fun z => γ (κ z.re) z.im)
      (ha.2.trans hb.1).le (hγ.comp hκ' fun z hz => ⟨mem_univ _, hz.2⟩)
      (fun s _ => by simpa using hp (κ s)) (fun s _ => by simpa using hq (κ s))
      (T.image fun t : ℝ => t * Complex.I) (fun z hz => ?_) (fun z hz hz0 => ?_)
      (fun z => L z.im) fun z hz => ?_
    · rw [Finset.sum_image fun t _ t' _ ht => by simpa using ht] at h1
      simpa using h1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      simpa [Complex.mem_reProdIm] using And.intro ⟨ha.2, hb.1⟩ (h.hasFDerivAt t ht).1
    · obtain ⟨h2, h3⟩ := (hnear' _ (hsub hz.1)).2 _ hz.2 hz0
      exact Finset.mem_image.2 ⟨_, h3, Complex.ext (by simp [h2]) (by simp)⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨-, h2, h3, h4⟩ := h.hasFDerivAt t ht
      simpa [h.apply_zero] using ⟨h2, h4, h3⟩
  have ho := GLUB.isOpen_image_of_injOn_line (fun t => ⟨.refl ℝ, mem_univ t⟩) hM isOpen_Ioo hκ
    fun s hs s' hs' hss => hmono'.injOn hs hs' (congrArg c.2 hss)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hnhds := ho.mem_nhds (mem_image_of_mem κ h0)
  rw [h.apply_zero] at hnhds
  have hδ' : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hδ'' : -(δ / 2) ∈ Ioo (-δ) 0 := ⟨neg_lt_neg hδ'.2, neg_lt_zero.2 hδ'.1⟩
  refine ⟨c, hc, hwc, turnsBetween p q (γ (κ (-(δ / 2)))), ?_, ?_⟩
  · filter_upwards [hnhds] with u hu hlt
    obtain ⟨s, hs, rfl⟩ := hu
    rw [← h.apply_zero] at hlt
    have h1 := key s ⟨hs.1, (hmono'.lt_iff_lt hs h0).1 hlt⟩ (δ / 2) hδ'
    have h2 := key (-(δ / 2)) hδ'' (δ / 2) hδ'
    linarith
  · filter_upwards [hnhds] with u hu hlt
    obtain ⟨s, hs, rfl⟩ := hu
    rw [← h.apply_zero] at hlt
    have h1 := key (-(δ / 2)) hδ'' s ⟨(hmono'.lt_iff_lt h0 hs).1 hlt, hs.2⟩
    linarith

/-- **Finitely many passages.**  If the paths at the ends of the one-manifold converge to paths
without the origin, then only finitely many paths pass it. -/
theorem finite_setOf_exists_eq_zero {ι : Type*} [Finite ι] {e : ι → ℝ → M}
    (he : GLUB.IsEndSystem e) (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    (hC : GLUB.IsOrientingFamily C)
    (hγ : ContinuousOn (fun x : M × ℝ => γ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hZ : ∀ w, (∃ t ∈ Icc (0 : ℝ) 1, γ w t = 0) → ∃ κ T L, IsPassage C γ w κ T L)
    (hend : ∀ i, ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, γ (e i t) s ≠ 0) :
    {w | ∃ t ∈ Icc (0 : ℝ) 1, γ w t = 0}.Finite := by
  set Z := {w | ∃ t ∈ Icc (0 : ℝ) 1, γ w t = 0}
  have hclosed : IsClosed Z := by
    convert isClosedMap_fst_of_compactSpace (X := M) (Y := Icc (0 : ℝ) 1) _
      (isClosed_singleton.preimage (hγ.comp_continuous (f := fun x : M × Icc (0 : ℝ) 1 =>
        (x.1, (x.2 : ℝ))) (by fun_prop) fun x => ⟨mem_univ _, x.2.2⟩) (t := {0}))
    ext w
    simp [Z]
  obtain ⟨T₀, hT₀, hc₀⟩ := he.isCompact
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hend)
  have hK : IsCompact Z := by
    refine (hc₀.union (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      ((he.continuousOn i).mono fun t (ht : t ∈ Icc T₀ T) => hT₀.trans_le ht.1))).of_isClosed_subset
        hclosed fun w hw => ?_
    by_cases h : w ∈ ⋃ i, e i '' Ioi T₀
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      obtain ⟨s, hs, h0⟩ := hw
      exact .inr (mem_iUnion.2 ⟨i, t, ⟨(mem_Ioi.1 ht).le, not_lt.1 fun ht' =>
        hT t ht'.le i s hs h0⟩, rfl⟩)
    · exact .inl h
  refine hK.finite (.of_nhdsWithin fun w hw => ?_)
  obtain ⟨κ, T, L, h⟩ := hZ w hw
  refine le_pure_iff.2 (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [h.eventually_ne_zero hM hC] with u hu ⟨t, ht, h0⟩
  exact by_contra fun hne => hu hne t ht h0

/-- The turns of paths that converge uniformly to a path without the origin. -/
theorem eventually_turnsBetween_eq_of_tendsto {α : Type*} {l : Filter α} {f : α → ℝ → ℂ}
    {δ : ℝ → ℂ} (hf : ∀ᶠ a in l, ContinuousOn (f a) (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (h : TendstoUniformlyOn f δ l (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ 0)
    (hp : 0 < (δ 0 / p).re) (hq : 0 < (δ 1 / q).re) :
    ∀ᶠ a in l, turnsBetween p q (f a) = turnsBetween p q δ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hδ.norm
  have hre : ∀ {t} {r : ℂ}, t ∈ Icc (0 : ℝ) 1 → 0 < (δ t / r).re → ∀ᶠ a in l, 0 < (f a t / r).re :=
    fun ht hr => (Complex.continuous_re.tendsto _).comp ((h.tendsto_at ht).div_const _)
      |>.eventually_const_lt hr
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 h _ (norm_pos_iff.2 (h0 t₀ ht₀)),
    hre (left_mem_Icc.2 zero_le_one) hp, hre (right_mem_Icc.2 zero_le_one) hq] with a ha h1 h2 h3
  refine turnsBetween_eq hδ ha (fun t ht => ?_) hp h2 hq h3
  rw [← dist_eq_norm, dist_comm]
  exact (h1 t ht).trans_le (hmin ht)

/-- **The turns at the ends.**  The paths over the points of a one-manifold converge, at its ends,
to paths without the origin.  The turns of these paths, with the signs of the ends, add up to the
signed number of the times at which the paths of the one-manifold pass the origin. -/
theorem sum_sign_mul_turnsBetween_eq {ι : Type*} [Finite ι] {e : ι → ℝ → M}
    (he : GLUB.IsEndSystem e) (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    [T2Space M] [SecondCountableTopology M] (hC : GLUB.IsOrientingFamily C) {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, GLUB.IsDirectedAt C (e i) (σ i) t)
    (hγ : ContinuousOn (fun x : M × ℝ => γ x.1 x.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ w, 0 < (γ w 0 / p).re) (hq : ∀ w, 0 < (γ w 1 / q).re) (Z : Finset M)
    (h0 : ∀ w ∉ Z, ∀ t ∈ Icc (0 : ℝ) 1, γ w t ≠ 0) {κ : M → ℝ → M} {T : M → Finset ℝ}
    {L : M → ℝ → ℂ →L[ℝ] ℂ} (hZ : ∀ w ∈ Z, IsPassage C γ w (κ w) (T w) (L w)) {δ : ι → ℝ → ℂ}
    (hδ : ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, δ i t ≠ 0) ∧
      0 < (δ i 0 / p).re ∧ 0 < (δ i 1 / q).re ∧
      TendstoUniformlyOn (fun t => γ (e i t)) (δ i) atTop (Icc 0 1)) :
    ∑ᶠ i, σ i * turnsBetween p q (δ i) = ∑ w ∈ Z, ∑ t ∈ T w, orientationSign (L w t) :=
  he.sum_sign_mul_eq_sum_jump hM hC hσ hend Z
    (fun w hw => eventually_turnsBetween_eq hγ hp hq (h0 w hw))
    (fun w hw => (hZ w hw).hasJump hM hC hγ hp hq) fun i =>
      eventually_turnsBetween_eq_of_tendsto (.of_forall fun t => hγ.comp (by fun_prop :
        Continuous fun s : ℝ => (e i t, s)).continuousOn fun s hs => ⟨mem_univ _, hs⟩) (hδ i).1
        (hδ i).2.2.2.2 (hδ i).2.1 (hδ i).2.2.1 (hδ i).2.2.2.1

end SymplecticKhovanov
