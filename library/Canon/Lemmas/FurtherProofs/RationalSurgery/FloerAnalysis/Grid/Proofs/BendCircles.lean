/-
The two circles on the frontier of a bend.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stable.BendStabilisation

/-!
# The circles of a bend

In the chart `ψ` of a bend `V` of a flat side `U` the two ovals of the model of the birth become
two circles on the frontier of `V`, one bounding a disc in the closure of `V` and the other one
outside `V`.  The frontier of `V` without both is the frontier of `U` without the centre of the
chart, so it is connected when the latter is, and then it stays connected without either circle.

## Main results

* `FloerAnalysis.Grid.IsBendIn`: the setting;
* `FloerAnalysis.Grid.IsBendIn.isPreconnected_frontier_sdiff`: the complements are connected;
* `FloerAnalysis.Grid.IsBendIn.exists_lower_disc`, `exists_upper_disc`: the two discs.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.BirthModel Bridge.Stable
  FurtherProofs.RationalSurgery.Bridge.Stable
open Bridge.HeegaardStable (scale_pos)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open FurtherProofs.RationalSurgery
open FloerAnalysis.BendLevel

attribute [local instance] finrank_real_complex_fact'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U V : Set M} {ψ : OpenPartialHomeomorph M Space}

/-- The set `V` is a bend of the flat side `U` in the chart `ψ`, whose image is all of space. -/
structure IsBendIn (U V : Set M) (ψ : OpenPartialHomeomorph M Space) : Prop where
  /-- The bent side is flat. -/
  isFlatSide : IsFlatSide U
  /-- The chart is smooth. -/
  mem_maximalAtlas : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  /-- The chart is onto. -/
  target_eq : ψ.target = univ
  /-- The two sides in the chart. -/
  mem_iff : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
    (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)
  /-- Outside the chart they agree. -/
  mem_iff_out : ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)

/-- The ovals lie in the closure of the rest of the level of the bend. -/
theorem ovals_subset_closure : ovals ⊆ closure (bentLevel \ ovals) := by
  rintro p ⟨hp, h⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr := Real.sqrt_nonneg 3
  have hu : p 0 ^ 2 ≤ 3 := by
    rcases h with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ <;> nlinarith
  have hc : cutoff p ∈ Icc (0 : ℝ) 1 := cutoff_mem_Icc p
  have hsmall : ‖p‖ ^ 2 ≤ 512 := by
    rw [norm_sq_eq, planeSq]
    have hu2 : |p 0| ≤ 2 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
    have h8 : |p 0 ^ 3 / 3 + coeff 0 p * p 0| ≤ 8 := by
      have hk : |coeff 0 p| ≤ 1 := abs_le.2
        ⟨by simp only [coeff]; linarith [hc.2], by simp only [coeff]; linarith [hc.1]⟩
      have h1 : |coeff 0 p * p 0| ≤ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hk hu2 (abs_nonneg _) zero_le_one).trans (by norm_num)
      have h2 : |p 0 ^ 3 / 3| ≤ 3 := by
        rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
        nlinarith [pow_le_pow_left₀ (abs_nonneg (p 0)) hu2 3]
      exact (abs_add_le _ _).trans (by linarith)
    have := abs_le.1 h8
    rw [height] at hp
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hp ⊢ <;> nlinarith
  -- the height of the model on the small ball
  have hh : ∀ q : Space, ‖q‖ ^ 2 ≤ 1024 →
      height 1 (-1) 0 q = q 0 ^ 3 / 3 - q 0 + (q 1 ^ 2 - q 2 ^ 2) := fun q hq => by
    rw [height, coeff, cutoff_eq_one hq]
    ring
  rw [hh p (by linarith)] at hp
  -- the plane coordinate which vanishes is pushed off zero, the other one compensates
  obtain ⟨γ, hγc, hγ0, hγ⟩ : ∃ γ : ℝ → Space, Continuous γ ∧ γ 0 = p ∧
      ∀ t : ℝ, 0 < t → ‖γ t‖ ^ 2 = ‖p‖ ^ 2 + 2 * t ^ 2 ∧ γ t 0 = p 0 ∧
        γ t 1 ^ 2 - γ t 2 ^ 2 = p 1 ^ 2 - p 2 ^ 2 ∧ γ t 1 ≠ 0 ∧ γ t 2 ≠ 0 := by
    have hn : ∀ a b c : ℝ, ‖(!₂[a, b, c] : Space)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := fun a b c => by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hp' : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    -- the sign kept by the coordinate which compensates
    obtain ⟨σ, τ, hσ, hτ, hσp, hτp⟩ : ∃ σ τ : ℝ, σ ^ 2 = 1 ∧ τ ^ 2 = 1 ∧
        σ * |p 1| = p 1 ∧ τ * |p 2| = p 2 := by
      have : ∀ x : ℝ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |x| = x := fun x => by
        rcases abs_choice x with e | e
        · exact ⟨1, by norm_num, by rw [one_mul, e]⟩
        · exact ⟨-1, by norm_num, by rw [e]; ring⟩
      obtain ⟨σ, h1, h2⟩ := this (p 1)
      obtain ⟨τ, h3, h4⟩ := this (p 2)
      exact ⟨σ, τ, h1, h3, h2, h4⟩
    refine ⟨fun t => !₂[p 0, σ * √(p 1 ^ 2 + t ^ 2), τ * √(p 2 ^ 2 + t ^ 2)],
      by fun_prop, ?_, fun t ht => ?_⟩
    · ext i
      fin_cases i <;> simp [Real.sqrt_sq_eq_abs, hσp, hτp]
    · have e1 : √(p 1 ^ 2 + t ^ 2) ^ 2 = p 1 ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
      have e2 : √(p 2 ^ 2 + t ^ 2) ^ 2 = p 2 ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨?_, by simp, ?_, ?_, ?_⟩
      · rw [hn, mul_pow, mul_pow, hσ, hτ, e1, e2, hp']; ring
      · simp [mul_pow, hσ, hτ, e1, e2]
      · exact mul_ne_zero (fun e => by simp [e] at hσ) (Real.sqrt_pos.2 (by positivity)).ne'
      · exact mul_ne_zero (fun e => by simp [e] at hτ) (Real.sqrt_pos.2 (by positivity)).ne'
  refine mem_closure_of_tendsto (f := γ) (b := 𝓝[>] (0 : ℝ))
    ((hγc.tendsto' 0 p hγ0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t ht ht1
  obtain ⟨hn, h0, hd, h1, h2⟩ := hγ t ht
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [show (0 : ℝ) < t from ht, show t < 1 from ht1]
  refine ⟨?_, fun ho => ?_⟩
  · show height 1 (-1) 0 (γ t) = 0
    rw [hh _ (by linarith), h0, hd, hp]
  · rcases ho.2 with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h2 h, h1 h]

namespace IsBendIn

variable (h : IsBendIn U V ψ)

include h

/-- The data are a bend. -/
theorem isBend : IsBend U V :=
  ⟨ψ, h.mem_maximalAtlas, h.target_eq ▸ subset_univ _, h.mem_iff, h.mem_iff_out⟩

/-- Every point of space is in the image of the chart. -/
theorem mem_target (p : Space) : p ∈ ψ.target := h.target_eq ▸ mem_univ p

/-- The inverse chart is continuous. -/
theorem continuous_symm : Continuous ψ.symm :=
  continuousOn_univ.1 (h.target_eq ▸ ψ.continuousOn_symm)

/-- The inverse chart is injective. -/
theorem injective_symm : Injective ψ.symm := fun p q e => by
  rw [← ψ.right_inv (h.mem_target p), e, ψ.right_inv (h.mem_target q)]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- The bend is a flat side. -/
theorem isFlatSide_bend : IsFlatSide V := h.isFlatSide.of_isBend h.isBend

omit [T2Space M] in
/-- In the chart the closure of the bend is where the height is not positive. -/
theorem mem_closure_iff {x : M} (hx : x ∈ ψ.source) :
    x ∈ closure V ↔ height 1 (-1) 0 (ψ x) ≤ 0 :=
  mem_closure_iff_nonpos h.mem_maximalAtlas (contDiff_height 1 (-1) 0)
    (fun _ hp => fderiv_height_ne_zero hp) (fun y hy => (h.mem_iff y hy).2) hx

omit [IsManifold (𝓡 3) ∞ M] in
/-- The closures agree off the core of the chart. -/
theorem closure_iff_of_notMem_core {x : M} (hx : x ∉ ψ.symm '' closedBall 0 46) :
    x ∈ closure V ↔ x ∈ closure U := by
  have hKc : IsClosed (ψ.symm '' closedBall (0 : Space) 46) :=
    ((isCompact_closedBall _ _).image h.continuous_symm).isClosed
  simp only [mem_closure_iff_frequently]
  refine frequently_congr ?_
  filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy
  exact mem_iff_of_notMem_core h.mem_iff h.mem_iff_out fun hys => le_of_not_gt fun hlt =>
    hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Outside the chart the closures agree. -/
theorem closure_iff_out {x : M} (hx : x ∉ ψ.source) : x ∈ closure V ↔ x ∈ closure U :=
  h.closure_iff_of_notMem_core fun ⟨p, _, e⟩ => hx (e ▸ ψ.map_target (h.mem_target p))

/-- In the chart the frontier of the bend is the zero level of the height. -/
theorem mem_frontier_bend_iff {x : M} (hx : x ∈ ψ.source) :
    x ∈ frontier V ↔ ψ x ∈ bentLevel := by
  rw [h.isFlatSide_bend.isOpen.frontier_eq, Set.mem_sdiff, h.mem_closure_iff hx,
    (h.mem_iff x hx).2, not_lt, bentLevel, mem_ofPred_eq, le_antisymm_iff]

omit [T2Space M] in
/-- In the chart the frontier of the side is the flat level. -/
theorem mem_frontier_iff {x : M} (hx : x ∈ ψ.source) : x ∈ frontier U ↔ ψ x ∈ flatLevel :=
  mem_frontier_iff_flat h.mem_maximalAtlas (fun y hy => (h.mem_iff y hy).1) hx

/-- Outside the chart the frontiers agree. -/
theorem mem_frontier_out {x : M} (hx : x ∉ ψ.source) : x ∈ frontier V ↔ x ∈ frontier U := by
  rw [h.isFlatSide_bend.isOpen.frontier_eq, h.isFlatSide.isOpen.frontier_eq, Set.mem_sdiff,
    Set.mem_sdiff,
    h.closure_iff_out hx, h.mem_iff_out x hx]

/-- A point of the model level is one of the frontier. -/
theorem symm_mem_frontier_bend {p : Space} (hp : p ∈ bentLevel) : ψ.symm p ∈ frontier V := by
  rwa [h.mem_frontier_bend_iff (ψ.map_target (h.mem_target p)), ψ.right_inv (h.mem_target p)]

/-- The frontier of the bend without the two circles is connected if that of the side without
the centre is. -/
theorem isPreconnected_frontier_sdiff_ovals
    (hc : IsPreconnected (frontier U \ {ψ.symm 0})) :
    IsPreconnected (frontier V \ ψ.symm '' ovals) := by
  classical
  obtain ⟨f, g, hf, hg, -, hfg, hfd, -, hfar⟩ := exists_levelMaps
  set F : M → M := fun x => if x ∈ ψ.source then ψ.symm (f (ψ x)) else x with hFdef
  have hin : ∀ x ∈ frontier U \ {ψ.symm 0}, x ∈ ψ.source → ψ x ∈ flatLevel \ {0} :=
    fun x hx hxs => ⟨(h.mem_frontier_iff hxs).1 hx.1, fun h0 => hx.2 <| by
      rw [mem_singleton_iff, ← show ψ x = 0 from h0, ψ.left_inv hxs]⟩
  -- the map is continuous
  have hcont : ContinuousOn F (frontier U \ {ψ.symm 0}) := by
    intro x hx
    by_cases hxs : x ∈ ψ.source
    · obtain ⟨O, G, hO, hpO, hG, hfG⟩ := hfd (ψ x) (hin x hx hxs)
      have hca : ContinuousAt (ψ.symm ∘ G ∘ ψ) x :=
        h.continuous_symm.continuousAt.comp
          ((hG.continuousOn.continuousAt (hO.mem_nhds hpO)).comp (ψ.continuousAt hxs))
      refine hca.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (ψ.open_source.mem_nhds hxs), mem_nhdsWithin_of_mem_nhds
          ((ψ.continuousAt hxs).preimage_mem_nhds (hO.mem_nhds hpO))] with y hy hys hyO
        simp only [hFdef, if_pos hys, comp_apply, hfG ⟨hyO, (hin y hy hys).1⟩]
      · simp only [hFdef, if_pos hxs, comp_apply, hfG ⟨hpO, (hin x hx hxs).1⟩]
    · have hK : IsClosed (ψ.symm '' closedBall (0 : Space) 128) :=
        ((isCompact_closedBall _ _).image h.continuous_symm).isClosed
      have hxK : x ∉ ψ.symm '' closedBall (0 : Space) 128 := fun ⟨p, _, e⟩ =>
        hxs (e ▸ ψ.map_target (h.mem_target p))
      have hid : F =ᶠ[𝓝[frontier U \ {ψ.symm 0}] x] id := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hxK)] with y hy hyK
        by_cases hys : y ∈ ψ.source
        · have hbig : 128 < ‖ψ y‖ := not_le.1 fun hle =>
            hyK ⟨ψ y, mem_closedBall_zero_iff.2 hle, ψ.left_inv hys⟩
          simp only [hFdef, if_pos hys, id_eq,
            (hfar (ψ y) (Or.inr (hin y hy hys).1) (by nlinarith)).1, ψ.left_inv hys]
        · simp [hFdef, hys]
      exact continuousWithinAt_id.congr_of_eventuallyEq hid (by simp [hFdef, hxs])
  -- its image
  have himage : F '' (frontier U \ {ψ.symm 0}) = frontier V \ ψ.symm '' ovals := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxs : x ∈ ψ.source
      · obtain ⟨h1, h2⟩ := hf (hin x hx hxs)
        simp only [hFdef, if_pos hxs]
        exact ⟨h.symm_mem_frontier_bend h1, fun ⟨q, hq, e⟩ => h2 (h.injective_symm e ▸ hq)⟩
      · simp only [hFdef, if_neg hxs]
        exact ⟨(h.mem_frontier_out hxs).2 hx.1,
          fun ⟨q, _, e⟩ => hxs (e ▸ ψ.map_target (h.mem_target q))⟩
    · by_cases hys : y ∈ ψ.source
      · have hyB : ψ y ∈ bentLevel \ ovals :=
          ⟨(h.mem_frontier_bend_iff hys).1 hy.1, fun h' => hy.2 ⟨ψ y, h', ψ.left_inv hys⟩⟩
        have hgy := hg hyB
        refine ⟨ψ.symm (g (ψ y)), ⟨?_, fun e => hgy.2 (h.injective_symm e)⟩, ?_⟩
        · rw [h.mem_frontier_iff (ψ.map_target (h.mem_target _)), ψ.right_inv (h.mem_target _)]
          exact hgy.1
        · simp only [hFdef, if_pos (ψ.map_target (h.mem_target (g (ψ y)))),
            ψ.right_inv (h.mem_target (g (ψ y))), hfg hyB, ψ.left_inv hys]
      · exact ⟨y, ⟨(h.mem_frontier_out hys).1 hy.1, fun e =>
          hys ((mem_singleton_iff.1 e).symm ▸ ψ.map_target (h.mem_target 0))⟩,
          by simp [hFdef, hys]⟩
  exact himage ▸ hc.image _ hcont

/-- The frontier of the bend without any set of circle points is connected. -/
theorem isPreconnected_frontier_sdiff (hc : IsPreconnected (frontier U \ {ψ.symm 0}))
    {s : Set Space} (hs : s ⊆ ovals) : IsPreconnected (frontier V \ ψ.symm '' s) := by
  refine (h.isPreconnected_frontier_sdiff_ovals hc).subset_closure
    (sdiff_subset_sdiff_right (image_mono hs)) fun y hy => ?_
  by_cases hyo : y ∈ ψ.symm '' ovals
  · obtain ⟨p, hp, rfl⟩ := hyo
    refine closure_mono ?_ (image_closure_subset_closure_image h.continuous_symm
      ⟨p, ovals_subset_closure hp, rfl⟩)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨h.symm_mem_frontier_bend hq.1, fun ⟨r, hr, e⟩ => hq.2 (h.injective_symm e ▸ hr)⟩
  · exact subset_closure ⟨hy.1, hyo⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The model disc carried into the manifold is embedded. -/
theorem isEmbedding_disc {σ : ℝ} {i : Fin 3} (hσ : σ ^ 2 = 1) (hi : i ≠ 0) :
    Topology.IsEmbedding fun z : closedBall (0 : ℂ) 1 => ψ.symm (ovalDisc σ i z) :=
  ((h.continuous_symm.comp ((contDiff_ovalDisc σ i).continuous.comp
    continuous_subtype_val)).isClosedEmbedding fun z z' e =>
      Subtype.ext (injOn_ovalDisc hσ hi z.2 z'.2 (h.injective_symm e))).isEmbedding

/-- The lower circle bounds a disc in the closure of the bend. -/
theorem exists_lower_disc : ∃ F : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding F ∧
    range F ⊆ closure V ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ Vᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      F z = ψ.symm (ovalLoop 1 1 u) := by
  refine ⟨_, h.isEmbedding_disc (σ := 1) (i := 1) (by norm_num) (by decide), ?_, fun z => ?_,
    fun z u e => by rw [e]; rfl⟩
  · rintro _ ⟨z, rfl⟩
    rw [h.mem_closure_iff (ψ.map_target (h.mem_target _)), ψ.right_inv (h.mem_target _)]
    simpa using (mul_height_ovalDisc_nonpos (.inl ⟨rfl, rfl⟩)
      (mem_closedBall_zero_iff.1 z.2)).1
  · have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hW : 0 < ovalWidth (z : ℂ).re :=
      ovalWidth_pos (by have := Complex.abs_re_le_norm (z : ℂ); linarith)
    rw [mem_compl_iff, (h.mem_iff _ (ψ.map_target (h.mem_target _))).2,
      ψ.right_inv (h.mem_target _), not_lt,
      height_ovalDisc (by norm_num) (.inl ⟨rfl, rfl⟩), squash_eq_of_norm_le hz, one_mul,
      mul_nonneg_iff_of_pos_left hW, sub_nonneg, one_le_sq_iff₀ (norm_nonneg _)]
    exact ⟨fun h1 => le_antisymm hz h1, fun h1 => h1.ge⟩

/-- The upper circle bounds a disc outside the bend. -/
theorem exists_upper_disc : ∃ F : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding F ∧
    range F ⊆ Vᶜ ∧ (∀ z : closedBall (0 : ℂ) 1, F z ∈ closure V ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      F z = ψ.symm (ovalLoop (-1) 2 u) := by
  refine ⟨_, h.isEmbedding_disc (σ := -1) (i := 2) (by norm_num) (by decide), ?_, fun z => ?_,
    fun z u e => by rw [e]; rfl⟩
  · rintro _ ⟨z, rfl⟩
    rw [mem_compl_iff, (h.mem_iff _ (ψ.map_target (h.mem_target _))).2,
      ψ.right_inv (h.mem_target _), not_lt]
    simpa using (mul_height_ovalDisc_nonpos (.inr ⟨rfl, rfl⟩)
      (mem_closedBall_zero_iff.1 z.2)).1
  · have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hW : 0 < ovalWidth (z : ℂ).re :=
      ovalWidth_pos (by have := Complex.abs_re_le_norm (z : ℂ); linarith)
    rw [h.mem_closure_iff (ψ.map_target (h.mem_target _)), ψ.right_inv (h.mem_target _),
      height_ovalDisc (by norm_num) (.inr ⟨rfl, rfl⟩), squash_eq_of_norm_le hz, neg_one_mul,
      neg_mul, neg_nonpos, mul_nonneg_iff_of_pos_left hW, sub_nonneg,
      one_le_sq_iff₀ (norm_nonneg _)]
    exact ⟨fun h1 => le_antisymm hz h1, fun h1 => h1.ge⟩

end IsBendIn

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
