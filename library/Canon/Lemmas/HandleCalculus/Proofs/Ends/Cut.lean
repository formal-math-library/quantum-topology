/-
Cuts on a manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Limits

/-!
# Existence of standard cuts

If no orbit of a standard pseudo-gradient of a tame Morse function runs from a zero outside a set
`L` to one in `L`, some standard cut has exactly the zeros in `L` below it.  In the completion by
the two points at infinity the basin of `L` and the lower point is closed, and disjoint from the
closed basin of repulsion of the other zeros and the upper point; the cut is a profile of the
time of the orbits between the two.

## Main results

* `HandleCalculus.Ends.IsGradient.exists_isFlowCut`: the cut.
-/

noncomputable section

open Set Filter Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

/-- The profile of a cut as a function of the time: constant outside `[-1, 1]`. -/
def profile (t : ℝ) : ℝ := smoothTransition ((t + 1) / 2) - 1 / 2

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub contDiff_const

/-- The profile is `-1 / 2` up to time `-1`. -/
theorem profile_of_le {t : ℝ} (ht : t ≤ -1) : profile t = -(1 / 2) := by
  rw [profile, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The profile is `1 / 2` from time `1` on. -/
theorem profile_of_ge {t : ℝ} (ht : 1 ≤ t) : profile t = 1 / 2 := by
  rw [profile, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The profile vanishes only at the time `0`. -/
theorem eq_zero_of_profile {t : ℝ} (h : profile t = 0) : t = 0 := by
  rcases le_or_gt t (-1) with h1 | h1
  · rw [profile_of_le h1] at h; norm_num at h
  rcases le_or_gt 1 t with h2 | h2
  · rw [profile_of_ge h2] at h; norm_num at h
  have h3 := smoothTransition_strictMonoOn.injOn (x₁ := (t + 1) / 2) (x₂ := 1 / 2)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
    (by rw [smoothTransition_half]; exact sub_eq_zero.1 h)
  linarith

/-- The profile has unit slope at the time `0`. -/
theorem hasDerivAt_profile : HasDerivAt profile 1 0 := by
  have h : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2
  have h2 := (smoothTransition_hasDerivAt_half.comp_of_eq (0 : ℝ) h (by norm_num)).sub_const (1 / 2)
  exact h2.congr_deriv (by norm_num)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

open Completion in
/-- A set of zeros into which nothing connects from outside lies below a standard cut which
increases along the flow, the other zeros above it; near every zero and near the ends the cut is
constant, of absolute value `1 / 2`. -/
theorem IsGradient.exists_isFlowCut {L : Set M} (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hφ : IsFlowOf φ X) (hno : HasNoConnection X φ L) :
    ∃ h, IsFlowCut X h ∧ E.IsStdCut h ∧ (∀ p, X p = 0 → (h p < 0 ↔ p ∈ L)) ∧
      (∀ x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x)) ∧
      (∀ p, X p = 0 → |h p| = 1 / 2 ∧ h =ᶠ[𝓝 p] fun _ => h p) ∧
      ∀ᶠ x in cocompact M, |h x| = 1 / 2 := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have hc := hf.isMorse.1.continuous
  have := compactSpace (f := f) hc hf.isTame.tendsto_abs
  have he := isOpenEmbedding_of hc
  have hψ := hX.isLyapunovFlow hf hφ
  set ψ := extend (f := f) φ with hψdef
  set ψr : ℝ → Completion f → Completion f := fun t => ψ (-t) with hψr
  set C : Set (Completion f) := of f '' {p | X p = 0} ∪ {upper f, lower f}
  set K : Set (Completion f) := of f '' ({p | X p = 0} ∩ L) ∪ {lower f}
  set K' : Set (Completion f) := of f '' ({p | X p = 0} \ L) ∪ {upper f}
  have hK : K ∪ K' = C := by
    rw [union_union_union_comm, ← image_union, inter_union_sdiff, ← insert_eq, pair_comm]
  have hK' : K' ∪ K = C := (union_comm _ _).trans hK
  set A := basin ψ K
  set B := basin ψr K'
  -- the two added points lie in their own sets
  have hlow : ∀ {y p : Completion f}, Tendsto (fun t => ψ t y) atTop (𝓝 p) → p = lower f →
      y = lower f := fun {y p} h hp => by
    subst hp
    by_contra hne
    rcases cases y with ⟨x, rfl⟩ | rfl | rfl
    · by_cases hx : X x = 0
      · refine (of_ne x).2 (tendsto_nhds_unique ?_ h)
        simp [hψdef, hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hx]
      · have := hψ.height_lt (y := of f x) (by
          rintro (⟨b, hb, e⟩ | e | e)
          exacts [hx (of_injective e ▸ hb), (of_ne x).1 e, (of_ne x).2 e]) h
        exact (this : arctan (f x) < -(π / 2)).not_gt (neg_pi_div_two_lt_arctan _)
    · exact upper_ne_lower (tendsto_nhds_unique tendsto_const_nhds h)
    · exact hne rfl
  have hup : ∀ {y p : Completion f}, Tendsto (fun t => ψr t y) atTop (𝓝 p) → p = upper f →
      y = upper f := fun {y p} h hp => by
    subst hp
    by_contra hne
    rcases cases y with ⟨x, rfl⟩ | rfl | rfl
    · by_cases hx : X x = 0
      · refine (of_ne x).1 (tendsto_nhds_unique ?_ h)
        simp [hψr, hψdef, hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hx]
      · have := hψ.reverse.height_lt (y := of f x) (by
          rintro (⟨b, hb, e⟩ | e | e)
          exacts [hx (of_injective e ▸ hb), (of_ne x).1 e, (of_ne x).2 e]) h
        exact (neg_lt_neg_iff.1 this : π / 2 < arctan (f x)).not_gt (arctan_lt_pi_div_two _)
    · exact hne rfl
    · exact upper_ne_lower (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hd : Disjoint A B := disjoint_left.2 fun y ⟨b, hb, hbl⟩ ⟨a, ha, hal⟩ => by
    rcases cases y with ⟨x, rfl⟩ | rfl | rfl
    · rcases hb with ⟨b, ⟨hb, hbL⟩, rfl⟩ | rfl
      swap
      · exact (of_ne x).2 (hlow hbl rfl)
      rcases ha with ⟨a, ⟨ha, haL⟩, rfl⟩ | rfl
      swap
      · exact (of_ne x).1 (hup hal rfl)
      refine hno x a b ha hb haL hbL (he.isInducing.tendsto_nhds_iff.2 ?_)
        (he.isInducing.tendsto_nhds_iff.2 hbl)
      simpa [hψr, hψdef, comp_def] using hal.comp tendsto_neg_atBot_atTop
    · have hb' : b = upper f := tendsto_nhds_unique hbl tendsto_const_nhds
      rcases hb with ⟨x, -, rfl⟩ | rfl
      exacts [(of_ne x).1 hb', upper_ne_lower hb'.symm]
    · have ha' : a = lower f := tendsto_nhds_unique hal tendsto_const_nhds
      rcases ha with ⟨x, -, rfl⟩ | rfl
      exacts [(of_ne x).2 ha', upper_ne_lower ha']
  have hrr : (fun t => ψr (-t)) = ψ := by simp [hψr]
  have hd' : Disjoint B (basin (fun t => ψr (-t)) K) := hrr ▸ hd.symm
  have hAc : IsClosed A := hψ.isClosed_basin hK hd
  have hBc : IsClosed B := hψ.reverse.isClosed_basin hK' hd'
  have hlowA : lower f ∈ A := hψ.subset_basin (hK ▸ subset_union_left) (.inr rfl)
  have hupB : upper f ∈ B := hψ.reverse.subset_basin (hK' ▸ subset_union_left) (.inr rfl)
  set D : Set M := {x | of f x ∉ A ∧ of f x ∉ B}
  have hDo : IsOpen D :=
    (hAc.isOpen_compl.preimage he.continuous).inter (hBc.isOpen_compl.preimage he.continuous)
  have hDm : ∀ x ∈ D, ∀ t, φ t x ∈ D := fun x hx t =>
    ⟨fun h => hx.1 (by simpa [hψdef, hφ.neg_apply] using hψ.mem_basin_flow h (-t)),
      fun h => hx.2 (by
        have : ψr t (of f (φ t x)) ∈ B := hψ.reverse.mem_basin_flow h t
        simpa [hψr, hψdef, hφ.neg_apply] using this)⟩
  -- closed neighbourhoods of the two basins, and a step between them
  obtain ⟨U, hU, hAU, hclU⟩ := normal_exists_closure_subset hAc hBc.isOpen_compl
    (subset_compl_iff_disjoint_right.2 hd)
  obtain ⟨U₀, hU₀, hBU₀, hclU₀⟩ := normal_exists_closure_subset hBc
    (isClosed_closure (s := U)).isOpen_compl fun y hy h => hclU h hy
  obtain ⟨g₀, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n) (n := (⊤ : ℕ∞))
    ((isClosed_closure (s := U₀)).preimage he.continuous)
    ((isClosed_closure (s := U)).preimage he.continuous)
    (disjoint_left.2 fun x hx hx' => hclU₀ hx hx')
  have hfwd : ∀ C, IsCompact C → C ⊆ D → ∀ U, IsOpen U → B ⊆ U →
      ∃ R, ∀ u, R ≤ u → ∀ x ∈ C, of f (φ u x) ∈ U := fun C hC hCD U hU hBU => by
    obtain ⟨R, hR⟩ := hψ.exists_time_mapsTo hK hd (hC.image he.continuous)
      (disjoint_left.2 fun _ ⟨x, hx, e⟩ h => (hCD hx).1 (e ▸ h)) hU hBU
    exact ⟨R, fun u hu x hx => hR u hu _ (mem_image_of_mem _ hx)⟩
  have hbwd : ∀ C, IsCompact C → C ⊆ D → ∀ U, IsOpen U → A ⊆ U →
      ∃ R, ∀ u, R ≤ u → ∀ x ∈ C, of f (φ (-u) x) ∈ U := fun C hC hCD U hU hAU => by
    obtain ⟨R, hR⟩ := hψ.reverse.exists_time_mapsTo hK' hd' (hC.image he.continuous)
      (disjoint_left.2 fun _ ⟨x, hx, e⟩ h => (hCD hx).2 (e ▸ h)) hU (hrr.symm ▸ hAU)
    exact ⟨R, fun u hu x hx => hR u hu _ (mem_image_of_mem _ hx)⟩
  obtain ⟨τ, hτ, hflow⟩ := hφ.exists_time_of_step g₀.contMDiff hDo fun C hC hCD => by
    obtain ⟨R₀, hR₀⟩ := hfwd C hC hCD U₀ hU₀ hBU₀
    obtain ⟨R₁, hR₁⟩ := hbwd C hC hCD U hU hAU
    exact ⟨max R₀ R₁, fun x hx u hu =>
      ⟨hg0 (subset_closure (hR₀ u ((le_max_left _ _).trans hu) x hx) : of f (φ u x) ∈ closure U₀),
        hg1 (subset_closure (hR₁ u ((le_max_right _ _).trans hu) x hx) :
          of f (φ (-u) x) ∈ closure U)⟩⟩
  have hFsub : ∀ y ∈ frontier U, y ∉ A ∧ y ∉ B := fun y hy =>
    ⟨fun h => (hU.frontier_eq ▸ hy : y ∈ closure U \ U).2 (hAU h),
      fun h => hclU (frontier_subset_closure hy) h⟩
  set F : Set M := of f ⁻¹' frontier U
  have hFD : F ⊆ D := fun x hx => hFsub _ hx
  have hFc : IsCompact F := he.isInducing.isCompact_preimage' isClosed_frontier.isCompact
    fun y hy => by
      rcases cases y with ⟨x, rfl⟩ | rfl | rfl
      exacts [mem_range_self x, absurd hupB (hFsub _ hy).2, absurd hlowA (hFsub _ hy).1]
  have hcross : ∀ x ∈ D, ∃ t, φ t x ∈ F := by
    intro x hx
    obtain ⟨R₀, hR₀⟩ := hfwd {x} isCompact_singleton (singleton_subset_iff.2 hx) _
      isClosed_closure.isOpen_compl fun y hy h => hclU h hy
    obtain ⟨R₁, hR₁⟩ := hbwd {x} isCompact_singleton (singleton_subset_iff.2 hx) U hU hAU
    obtain ⟨t, ht⟩ := (nonempty_frontier_iff (s := (fun t => of f (φ t x)) ⁻¹' U)).2
      ⟨⟨-R₁, hR₁ R₁ le_rfl x rfl⟩, fun h =>
        hR₀ R₀ le_rfl x rfl (subset_closure (by simpa using h.ge (mem_univ R₀)))⟩
    exact ⟨t, (he.continuous.comp
      (hφ.continuous.comp (continuous_id.prodMk continuous_const))).frontier_preimage_subset U ht⟩
  obtain ⟨c, hc'⟩ := hFc.exists_bound_of_continuousOn (hτ.continuousOn.mono hFD)
  simp only [norm_eq_abs, abs_le] at hc'
  have hnearA : ∀ y₀ ∈ A, ∀ᶠ z in 𝓝 y₀, ∀ x ∈ D, of f x = z → τ x ≤ -1 := by
    intro y₀ hy₀
    have hS : Disjoint (of f '' (φ (-(c + 1)) '' F)) A :=
      disjoint_left.2 fun _ ⟨_, ⟨y, hy, e'⟩, e⟩ h =>
        (hDm y (hFD hy) (-(c + 1))).1 (e'.symm ▸ e.symm ▸ h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => disjoint_left.1
      (hψ.disjoint_closure_orbit hK hd
        ((hFc.image (hφ.continuous.comp (continuous_const.prodMk continuous_id))).image
          he.continuous) hS) h hy₀] with z hz x hx e
    subst e
    by_contra! hlt
    obtain ⟨t, ht⟩ := hcross x hx
    have hle := (hc' _ ht).2
    rw [hflow x hx] at hle
    refine hz (subset_closure ⟨c + 1 - t, by linarith, _, ⟨_, ⟨_, ht, rfl⟩, rfl⟩, ?_⟩)
    simp only [hψdef, extend_of, Function.comp_apply, id_eq, ← hφ.map_add]
    rw [show c + 1 - t + (-(c + 1) + t) = 0 by ring, hφ.map_zero]
  have hnearB : ∀ y₀ ∈ B, ∀ᶠ z in 𝓝 y₀, ∀ x ∈ D, of f x = z → 1 ≤ τ x := by
    intro y₀ hy₀
    have hS : Disjoint (of f '' (φ (c + 1) '' F)) B :=
      disjoint_left.2 fun _ ⟨_, ⟨y, hy, e'⟩, e⟩ h =>
        (hDm y (hFD hy) (c + 1)).2 (e'.symm ▸ e.symm ▸ h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => disjoint_left.1
      (hψ.reverse.disjoint_closure_orbit hK' hd'
        ((hFc.image (hφ.continuous.comp (continuous_const.prodMk continuous_id))).image
          he.continuous) hS) h hy₀] with z hz x hx e
    subst e
    by_contra! hlt
    obtain ⟨t, ht⟩ := hcross x hx
    have hle := (hc' _ ht).1
    rw [hflow x hx] at hle
    refine hz (subset_closure ⟨t + (c + 1), by linarith, _, ⟨_, ⟨_, ht, rfl⟩, rfl⟩, ?_⟩)
    simp only [hψdef, extend_of, Function.comp_apply, id_eq, ← hφ.map_add]
    rw [show -(t + (c + 1)) + (c + 1 + t) = 0 by ring, hφ.map_zero]
  let h : M → ℝ := fun x =>
    if of f x ∈ A then -(1 / 2) else if of f x ∈ B then 1 / 2 else profile (τ x)
  have hhD : ∀ x ∈ D, h x = profile (τ x) := fun x hx => by simp [h, hx.1, hx.2]
  have hhA : ∀ x, of f x ∈ A → h x = -(1 / 2) := fun x hx => by simp [h, hx]
  have hhB : ∀ x, of f x ∈ B → h x = 1 / 2 := fun x hx => by
    simp [h, hx, disjoint_right.1 hd hx]
  have hconstA : ∀ y₀ ∈ A, ∀ᶠ z in 𝓝 y₀, ∀ x, of f x = z → h x = -(1 / 2) := fun y₀ hy₀ => by
    filter_upwards [hnearA y₀ hy₀, hBc.isOpen_compl.mem_nhds (disjoint_left.1 hd hy₀)]
      with z hz hzB x e
    subst e
    by_cases hxA : of f x ∈ A
    · exact hhA x hxA
    · rw [hhD x ⟨hxA, hzB⟩, profile_of_le (hz x ⟨hxA, hzB⟩ rfl)]
  have hconstB : ∀ y₀ ∈ B, ∀ᶠ z in 𝓝 y₀, ∀ x, of f x = z → h x = 1 / 2 := fun y₀ hy₀ => by
    filter_upwards [hnearB y₀ hy₀, hAc.isOpen_compl.mem_nhds (disjoint_right.1 hd hy₀)]
      with z hz hzA x e
    subst e
    by_cases hxB : of f x ∈ B
    · exact hhB x hxB
    · rw [hhD x ⟨hzA, hxB⟩, profile_of_ge (hz x ⟨hzA, hxB⟩ rfl)]
  have hlocA : ∀ x, of f x ∈ A → h =ᶠ[𝓝 x] fun _ => h x := fun x hx =>
    ((he.continuous.tendsto x).eventually (hconstA _ hx)).mono fun y hy => by
      rw [hy y rfl, hhA x hx]
  have hlocB : ∀ x, of f x ∈ B → h =ᶠ[𝓝 x] fun _ => h x := fun x hx =>
    ((he.continuous.tendsto x).eventually (hconstB _ hx)).mono fun y hy => by
      rw [hy y rfl, hhB x hx]
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h := by
    intro x
    by_cases hxA : of f x ∈ A
    · exact contMDiffAt_const.congr_of_eventuallyEq (hlocA x hxA)
    by_cases hxB : of f x ∈ B
    · exact contMDiffAt_const.congr_of_eventuallyEq (hlocB x hxB)
    exact (contDiff_profile.contMDiff.contMDiffAt.comp x
      (hτ.contMDiffAt (hDo.mem_nhds ⟨hxA, hxB⟩))).congr_of_eventuallyEq
      (Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ D from hDo.mem_nhds ⟨hxA, hxB⟩) hhD)
  have hcut : IsFlowCut X h := by
    refine ⟨hsm, fun x hx => ?_⟩
    have hxD : x ∈ D := by
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · rw [hhA x h'] at hx; norm_num at hx
      · rw [hhB x h'] at hx; norm_num at hx
    rw [hhD x hxD] at hx
    have hd1 := hφ.hasDerivAt_comp (hsm.mdifferentiable (by simp)) x 0
    have e : (fun s => h (φ s x)) = profile := funext fun s => by
      rw [hhD _ (hDm x hxD s), hflow x hxD, eq_zero_of_profile hx, zero_add]
    rw [e, hφ.map_zero] at hd1
    rw [hd1.unique hasDerivAt_profile]
    exact one_pos
  have htop : ∀ᶠ x in E.top, h x = 1 / 2 :=
    (((tendsto_upper_iff hc (u := id)).2 hf.isTame.tendsto_top).eventually
      (hconstB _ hupB)).mono fun x hx => hx x rfl
  have hbot : ∀ᶠ x in E.bot, h x = -(1 / 2) :=
    (((tendsto_lower_iff hc (u := id)).2 hf.isTame.tendsto_bot).eventually
      (hconstA _ hlowA)).mono fun x hx => hx x rfl
  refine ⟨h, hcut, ⟨htop.mono fun x hx => hx ▸ by norm_num, hbot.mono fun x hx => hx ▸ by norm_num⟩,
    fun p hp => ?_, fun x => ?_, fun p hp => ?_,
    E.eventually_cocompact_iff.2 ⟨htop.mono fun x hx => by rw [hx]; norm_num,
      hbot.mono fun x hx => by rw [hx]; norm_num⟩⟩
  · by_cases hpL : p ∈ L
    · simp [hhA p (hψ.subset_basin (hK ▸ subset_union_left) (.inl ⟨p, ⟨hp, hpL⟩, rfl⟩)), hpL]
    · have : of f p ∈ B :=
        hψ.reverse.subset_basin (hK' ▸ subset_union_left) (.inl ⟨p, ⟨hp, hpL⟩, rfl⟩)
      simp [hhB p this, hpL]
  · by_cases hxD : x ∈ D
    · have hd1 := hφ.hasDerivAt_comp (hsm.mdifferentiable (by simp)) x 0
      have e : (fun s => h (φ s x)) = fun s => profile (τ x + s) := funext fun s => by
        rw [hhD _ (hDm x hxD s), hflow x hxD]
      rw [e, hφ.map_zero] at hd1
      rw [← hd1.deriv]
      refine Monotone.deriv_nonneg (fun s t hst => ?_)
      exact sub_le_sub_right (smoothTransition.monotone (by linarith)) _
    · have hloc : h =ᶠ[𝓝 x] fun _ => h x := by
        by_cases hxA : of f x ∈ A
        · exact hlocA x hxA
        · exact hlocB x (by_contra fun hxB => hxD ⟨hxA, hxB⟩)
      have h0 : differential (𝓡 n) 𝓘(ℝ, ℝ) h x = 0 := hloc.mfderiv_eq.trans mfderiv_const
      rw [h0]
      exact le_rfl
  · by_cases hpL : p ∈ L
    · have hA' : of f p ∈ A :=
        hψ.subset_basin (hK ▸ subset_union_left) (.inl ⟨p, ⟨hp, hpL⟩, rfl⟩)
      exact ⟨by rw [hhA p hA']; norm_num, hlocA p hA'⟩
    · have hB' : of f p ∈ B :=
        hψ.reverse.subset_basin (hK' ▸ subset_union_left) (.inl ⟨p, ⟨hp, hpL⟩, rfl⟩)
      exact ⟨by rw [hhB p hB']; norm_num, hlocB p hB'⟩

end Ends

end HandleCalculus

end
