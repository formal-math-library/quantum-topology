/-
The orbit of a point of the level of an ordered function, between a new minimum and a new maximum.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Wells
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.Rechart.LinearIndex

/-!
# An orbit from a minimum to a maximum near a given point

Near a point of its level an ordered function is changed, by two births on a line through the point,
so that the orbit of the point leads from a minimum to a maximum in a given chart.

## Main results

* `FurtherTheory.FloerNaturality.exists_field_near`: a pseudo-gradient given near a closed set;
* `FurtherTheory.FloerNaturality.IsOrdered.exists_orbit`: the orbit.
-/

noncomputable section

open FurtherProofs.DInvariant
open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon Canon.BirthModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ}

/-- **A pseudo-gradient given near a closed set**, with linear zeros. -/
theorem exists_field_near (hf : IsMorseFunction (𝓡 3) f) {V : M → E3}
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) {L : Set M}
    (hL : IsClosed L) (hpos : ∀ x ∈ L, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (V x)) :
    ∃ X, IsPseudoGradient f X ∧ (∀ x ∈ L, X =ᶠ[𝓝 x] V) ∧ ∀ p, IsCriticalPoint (𝓡 3) f p →
      ∃ i, IsLinearZero X p i := by
  obtain ⟨X, hX⟩ := hf.exists_isPseudoGradient
  set O : Set M := {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (V x)}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_differential_apply hV hf.1)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hO.isClosed_compl hL (disjoint_left.2 fun x hx hxL => hx (hpos x hxL))
  have hout : ∀ x, χ x ≠ 0 → x ∈ O := fun x hx => by_contra fun hxO =>
    hx (eventually_nhdsSet_iff_forall.1 hχ0 x hxO).self_of_nhds
  have hcO : ∀ p, IsCriticalPoint (𝓡 3) f p → χ p = 0 := fun p hp => by_contra fun h => by
    have h1 : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f p (V p) := hout p h
    exact h1.ne' (DFunLike.congr_fun hp.2 (V p))
  set Y : M → E3 := fun x => (1 - χ x) • X x + χ x • V x
  have hY : IsPseudoGradient f Y := by
    refine ⟨((contMDiff_const.sub χ.contMDiff).smul_section hX.contMDiff_field).add_section
      (χ.contMDiff.smul_section hV), fun p hp => ?_, fun x hx => ?_⟩
    · simp [Y, hcO p hp, hX.eq_zero p hp]
    · have h1 := hX.pos x hx
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Y x) =
        (1 - χ x) * differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) +
          χ x * differential (𝓡 3) 𝓘(ℝ, ℝ) f x (V x) by
        simp only [Y, map_add, map_smul]
        rfl]
      by_cases h : χ x = 0
      · simpa [h] using h1
      · exact convex_Ioi (0 : ℝ) h1 (hout x h) (sub_nonneg.2 (hχI x).2) (hχI x).1 (by ring)
  obtain ⟨u, hu, hLu, huG⟩ := normal_exists_closure_subset hL
    (isOpen_setOfPred_eventually_nhds (p := fun x => χ x = 1))
    (eventually_nhdsSet_iff_forall.1 hχ1)
  have h1 : ∀ x ∈ closure u, χ x = 1 := fun x hx => (huG hx).self_of_nhds
  obtain ⟨i, e, he, hdis, hes⟩ := hf.exists_normalCharts isClosed_closure fun p hp hpu =>
    one_ne_zero ((h1 p hpu).symm.trans (hcO p hp))
  choose K hK hKc hKe using fun q : {p // IsCriticalPoint (𝓡 3) f p} =>
    exists_mem_nhds_isClosed_subset ((e q).open_source.mem_nhds (he q).2.1.mem_source)
  obtain ⟨Z, hZ, hZL, hZe⟩ := hY.exists_isLinearChart hf (fun q => (he q).2.1) hdis hKc hKe
    (fun q => mem_interior_iff_mem_nhds.2 (hK q)) hes
  refine ⟨Z, hZ, fun x hx => ?_, fun p hp => ?_⟩
  · filter_upwards [hu.mem_nhds (hLu hx)] with y hy
    rw [hZL (subset_closure hy)]
    simp [Y, h1 y (subset_closure hy)]
  · obtain ⟨h2, h3, h4, h5⟩ := hZe ⟨p, hp⟩
    exact ⟨i ⟨p, hp⟩, (he _).1, _, h2, h3, h4, h5⟩

omit [T2Space M] [CompactSpace M] in
/-- The new minimum in a well is a source. -/
theorem isLinearZero_well {f₀ : M → ℝ} {a c : ℝ} {ψ : OpenPartialHomeomorph M E3}
    (hb : Canon.IsBirth f₀ f 1 1 a c ψ) (hf : IsMorseFunction (𝓡 3) f) {X : M → E3}
    (hX : IsPseudoGradient f X) (hlin : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, IsLinearZero X p i) :
    IsLinearZero X (ψ.symm (axisPoint 1)) 0 := by
  have ht := hb.axisPoint_mem_target (one_pow 2)
  obtain ⟨i, hi⟩ := hlin _ ((hb.isCriticalPoint_iff hf.1 (ψ.map_target ht)).2
    (.inl (ψ.right_inv ht)))
  obtain ⟨k, A, -, rfl, hA⟩ := HandleCalculus.exists_index_eq hf hX hi
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact hi
  · have h1 := (hb.forall_pos_iff hf.1 (one_pow 2)).2 (by norm_num)
      (A.symm (EuclideanSpace.single 0 1)) (by simp)
    rw [hA, A.apply_symm_apply, morseForm, Finset.sum_eq_single 0 (fun l _ hl => by simp [hl])
      (by simp), morseSign, if_pos (show ((0 : Fin 3) : ℕ) < i from h0)] at h1
    norm_num at h1

/-- **An orbit from a minimum to a maximum** through a point of the level zero, in a chart in which
the function is the first coordinate. -/
theorem IsOrdered.exists_orbit {X : M → E3} (h : IsOrdered f X) {χ : OpenPartialHomeomorph M E3}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {w : M} (hw : w ∈ χ.source) (hw0 : χ w = 0)
    (hfχ : ∀ x ∈ χ.source, f x = χ x 0) :
    ∃ (g : M → ℝ) (Y : M → E3) (φ : ℝ → M → M) (m m' : M) (K : Set M), IsOrdered g Y ∧
      (∀ p, IsCriticalPoint (𝓡 3) g p → ∃ i, IsLinearZero Y p i) ∧ IsFlowOf φ Y ∧
      (∀ x, g x < 0 ↔ f x < 0) ∧ IsClosed K ∧ K ⊆ χ.source ∧ (∀ x ∉ K, g x = f x) ∧ g w = 0 ∧
      IsLinearZero Y m 0 ∧ IsLinearZero Y m' 3 ∧ Tendsto (fun t => φ t w) atBot (𝓝 m) ∧
      Tendsto (fun t => φ t w) atTop (𝓝 m') ∧ m ∈ χ.source ∧ m' ∈ χ.source ∧
      ∀ t, φ t w ∈ χ.source := by
  classical
  set b₀ : E3 := EuclideanSpace.single 0 1
  have hax : ∀ t, axisPoint t = t • b₀ := fun t => by
    ext l
    fin_cases l <;> simp [axisPoint, b₀]
  have hnorm : ∀ t, ‖axisPoint t‖ = |t| := fun t => by simp [hax, b₀, norm_smul]
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (χ.open_target.mem_nhds (hw0 ▸ χ.map_source hw))
  obtain ⟨δ, rfl⟩ : ∃ δ, ε = 2 * δ := ⟨ε / 2, by ring⟩
  have hδ : 0 < δ := by linarith
  have htar : ∀ t, |t| ≤ 2 * δ → axisPoint t ∈ χ.target := fun t ht =>
    hball (mem_closedBall_zero_iff.2 ((hnorm t).trans_le ht))
  have habs : ∀ {c : ℝ} {y : E3}, y ∈ ball (axisPoint c) (δ / 2) → |y 0 - c| < δ / 2 :=
    fun {c y} hy => by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hy)
      simpa [axisPoint] using PiLp.norm_apply_le (y - axisPoint c) 0
  -- the first birth
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (δ / 200) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨r₁, ⟨f₁, ψ₁, hb₁, hf₁, hψ₁, hu₁, hd₁⟩, hr₁⟩ := ((exists_isBirth_line (c := -δ) (s := 1)
    h.morse hχ (half_pos hδ) (htar _ (by rw [abs_neg, abs_of_pos hδ]; linarith))
    (fun z hz _ => hfχ z hz) (one_pow 2)).and hr).exists
  obtain ⟨Y₁, hY₁⟩ := hf₁.exists_isPseudoGradient
  have hneg : ∀ x ∈ ψ₁.source, χ x 0 < -(δ / 2) := fun x hx => by
    rw [hψ₁] at hx
    linarith [(abs_lt.1 (habs hx.2)).2]
  obtain ⟨h₁, hs₁⟩ := h.of_isBirth hb₁ hf₁ (fun x hx => by
    rw [hfχ x (hψ₁.subset hx).1, one_mul]
    linarith [hneg x hx, hr₁.2]) hY₁
  -- the second birth
  have hpos : ∀ x ∈ χ.source, χ x ∈ ball (axisPoint δ) (δ / 2) → δ / 2 < χ x 0 ∧ f₁ x = χ x 0 :=
    fun x hx hxb => by
      have h1 := (abs_lt.1 (habs hxb)).1
      refine ⟨by linarith, ?_⟩
      rw [hb₁.eq_outside x fun hx₁ => by linarith [hneg x hx₁], hfχ x hx]
  obtain ⟨r₂, ⟨g, ψ₂, hb₂, hg, hψ₂, hu₂, hd₂⟩, hr₂⟩ := ((exists_isBirth_line (c := δ) (s := -1)
    hf₁ hχ (half_pos hδ) (htar _ (by rw [abs_of_pos hδ]; linarith))
    (fun z hz hzb => (hpos z hz hzb).2) (by norm_num)).and hr).exists
  have hord : ∀ {Y : M → E3}, IsPseudoGradient g Y → IsOrdered g Y ∧ ∀ x, g x < 0 ↔ f₁ x < 0 :=
    fun hY => h₁.of_isBirth hb₂ hg (fun x hx => by
      have h1 := hpos x (hψ₂.subset hx).1 (hψ₂.subset hx).2
      rw [h1.2]
      linarith [hr₂.2]) hY
  have hout₁ : ∀ x ∉ ψ₁.source, f₁ =ᶠ[𝓝 x] f := fun x hx => hb₁.eventuallyEq fun ⟨y, hy, hyx⟩ =>
    hx (hyx ▸ ψ₁.map_target (hb₁.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
  have hout₂ : ∀ x ∉ ψ₂.source, g =ᶠ[𝓝 x] f₁ := fun x hx => hb₂.eventuallyEq fun ⟨y, hy, hyx⟩ =>
    hx (hyx ▸ ψ₂.map_target (hb₂.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
  have hdis : ∀ x ∈ ψ₁.source, x ∉ ψ₂.source := fun x hx hx' => by
    have h1 := hpos x (hψ₂.subset hx').1 (hψ₂.subset hx').2
    linarith [hneg x hx]
  -- the field along the line
  let b : ContDiffBump (0 : E3) := ⟨δ, 2 * δ, hδ, by linarith⟩
  set V : M → E3 := MorseDynamics.chartPush χ fun y => b y • b₀
  have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M) :=
    MorseDynamics.contMDiff_chartPush hχ (b.contDiff.smul contDiff_const)
      (K := closedBall 0 (2 * δ)) hball (isCompact_closedBall _ _) fun y hy => by
        rw [b.zero_of_le_dist (le_of_lt (by simpa using hy)), zero_smul]
  obtain ⟨s₁, hs₁'⟩ : ∃ s, s = -δ + r₁ * (3 / 2) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂'⟩ : ∃ s, s = δ - r₂ * (3 / 2) := ⟨_, rfl⟩
  have hs : ∀ t ∈ Icc s₁ s₂, |t| ≤ δ := fun t ht => abs_le.2
    ⟨by linarith [ht.1, hr₁.1], by linarith [ht.2, hr₂.1]⟩
  have hVl : ∀ t ∈ Icc s₁ s₂, differential (𝓡 3) (𝓡 3) χ (χ.symm (axisPoint t))
      (V (χ.symm (axisPoint t))) = b₀ := fun t ht => by
    have h1 := htar t (by linarith [hs t ht])
    rw [MorseDynamics.differential_chartPush hχ _ (χ.map_target h1), χ.right_inv h1,
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((hnorm t).trans_le (hs t ht))), one_smul]
  set L : Set M := (fun t => χ.symm (axisPoint t)) '' Icc s₁ s₂
  have haxc : Continuous axisPoint := by
    rw [show axisPoint = fun t => t • b₀ from funext hax]
    fun_prop
  have hL : IsClosed L := (isCompact_Icc.image_of_continuousOn (χ.continuousOn_symm.comp
    haxc.continuousOn fun t ht => htar t (by linarith [hs t ht]))).isClosed
  have hcubic : ∀ y : ℝ, 3 / 2 ≤ |y| → 1 < cubicRoot y ^ 2 := fun y hy => by
    by_contra! h
    have h1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h)
    have h2 := cubicRoot_spec y
    have h3 : |cubicRoot y * (cubicRoot y ^ 2 / 3 + 1)| ≤ 1 * (4 / 3) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 h1) (by rw [abs_of_nonneg (by positivity)]; linarith)
        (abs_nonneg _) zero_le_one
    rw [show cubicRoot y * (cubicRoot y ^ 2 / 3 + 1) = y by linarith] at h3
    linarith
  have hLpos : ∀ x ∈ L, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (V x) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := htar t (by linarith [hs t ht])
    have hxs := χ.map_target h1
    have hv := hVl t ht
    by_cases hx₂ : χ.symm (axisPoint t) ∈ ψ₂.source
    · refine hd₂ _ hx₂ (cubicRoot ((t - δ) / r₂)) ((hu₂ _ hx₂ _).2 ?_) (hcubic _ ?_) _ hv
      · rw [χ.right_inv h1, cubicRoot_spec, mul_div_cancel₀ _ hr₂.1.ne', add_sub_cancel]
      · rw [← abs_neg, ← neg_div]
        exact ((le_div_iff₀ hr₂.1).2 (by linarith [ht.2])).trans (le_abs_self _)
    have e₂ := hout₂ _ hx₂
    rw [differential_congr e₂]
    by_cases hx₁ : χ.symm (axisPoint t) ∈ ψ₁.source
    · refine hd₁ _ hx₁ (cubicRoot ((t + δ) / r₁)) ((hu₁ _ hx₁ _).2 ?_) (hcubic _ ?_) _ hv
      · rw [χ.right_inv h1, cubicRoot_spec, mul_div_cancel₀ _ hr₁.1.ne']
        ring_nf
      · exact ((le_div_iff₀ hr₁.1).2 (by linarith [ht.1])).trans (le_abs_self _)
    rw [differential_congr (hout₁ _ hx₁), MorseDynamics.differential_apply_of_eq_comp hχ hxs
      (g := (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) (ContinuousLinearMap.differentiableAt _) hfχ, hv,
      ContinuousLinearMap.fderiv]
    simp [b₀]
  obtain ⟨Y, hY, hYL, hlin⟩ := exists_field_near hg hV hL hLpos
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hY.contMDiff_field
  have hline : EqOn (fun t => φ t w) (fun t => χ.symm (axisPoint t)) (Ioo s₁ s₂) := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith [hr₁.2], by linarith [hr₂.2]⟩ (hY.contMDiff_field.of_le (by simp))
      ((hφ.isIntegralCurve w).isMIntegralCurveOn _)
      (MorseDynamics.isMIntegralCurveOn_symm_comp hχ (W := fun _ => b₀)
        (fun t ht => htar t (by linarith [hs t (Ioo_subset_Icc_self ht)])) (fun t ht => ?_)
        fun t _ => ?_) ?_
    · rw [(hYL _ ⟨t, Ioo_subset_Icc_self ht, rfl⟩).eq_of_nhds]
      exact hVl t (Ioo_subset_Icc_self ht)
    · rw [show axisPoint = fun t => t • b₀ from funext hax]
      simpa using ((hasDerivAt_id t).smul_const b₀).hasDerivWithinAt
    · show φ 0 w = χ.symm (axisPoint 0)
      rw [hφ.map_zero, hax, zero_smul, ← hw0, χ.left_inv hw]
  -- the wells at its ends
  have hψχ₁ : ψ₁.source ⊆ χ.source := hψ₁.subset.trans inter_subset_left
  have hψχ₂ : ψ₂.source ⊆ χ.source := hψ₂.subset.trans inter_subset_left
  have hcentre : ∀ {c t : ℝ}, |t - c| < δ / 2 → axisPoint t ∈ ball (axisPoint c) (δ / 2) :=
    fun {c t} h => by
      rw [mem_ball_iff_norm, hax, hax, ← sub_smul, ← hax, hnorm]
      exact h
  obtain ⟨t₁, ht₁⟩ : ∃ t, t = -δ + r₁ * (21 / 8) := ⟨_, rfl⟩
  have ht₁' : t₁ ∈ Ioo s₁ s₂ := ⟨by linarith [hr₁.1], by linarith [hr₁.2, hr₂.2]⟩
  have hx₁ : φ t₁ w = ψ₁.symm (axisPoint (3 / 2)) := by
    have h1 := htar t₁ (by linarith [hs t₁ (Ioo_subset_Icc_self ht₁')])
    have h2 : χ.symm (axisPoint t₁) ∈ ψ₁.source := hψ₁ ▸ ⟨χ.map_target h1, by
      rw [mem_preimage, χ.right_inv h1]
      exact hcentre (abs_lt.2 ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩)⟩
    rw [← (hu₁ _ h2 (3 / 2)).2 (by rw [χ.right_inv h1, ht₁]; norm_num), ψ₁.left_inv h2]
    exact hline ht₁'
  have hb₁' : Canon.IsBirth (ψ₁.source.piecewise f g) g 1 1 r₁ (-δ) ψ₁ :=
    ⟨hb₁.sq, hb₁.sq', hb₁.scale_pos, hb₁.mem_atlas, hb₁.closedBall_subset,
      fun x hx => by rw [piecewise_eq_of_mem _ _ _ hx, hb₁.eq_flat x hx],
      fun x hx => by rw [hb₂.eq_outside x (hdis x hx), hb₁.eq_height x hx],
      fun x hx => by rw [piecewise_eq_of_notMem _ _ _ hx]⟩
  have hw₁ := tendsto_well hb₁' hg hY hφ
  rw [← hx₁] at hw₁
  obtain ⟨t₂, ht₂⟩ : ∃ t, t = δ - r₂ * (21 / 8) := ⟨_, rfl⟩
  have ht₂' : t₂ ∈ Ioo s₁ s₂ := ⟨by linarith [hr₁.2, hr₂.2], by linarith [hr₂.1]⟩
  have hx₂ : φ t₂ w = ψ₂.symm (-axisPoint (3 / 2)) := by
    have h1 := htar t₂ (by linarith [hs t₂ (Ioo_subset_Icc_self ht₂')])
    have h2 : χ.symm (axisPoint t₂) ∈ ψ₂.source := hψ₂ ▸ ⟨χ.map_target h1, by
      rw [mem_preimage, χ.right_inv h1]
      exact hcentre (abs_lt.2 ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩)⟩
    rw [hax, ← neg_smul, ← hax, ← (hu₂ _ h2 (-(3 / 2))).2 (by
      rw [χ.right_inv h1, ht₂]; congr 1; ring),
      ψ₂.left_inv h2]
    exact hline ht₂'
  have hb₂' := isBirth_neg (s := 1) (s' := 1) hb₂
  have hw₂ := tendsto_well hb₂' hg.neg hY.opposite hφ.reverse
  have hz₂ := isLinearZero_well hb₂' hg.neg hY.opposite fun p hp =>
    (hlin p (isCriticalPoint_neg_iff.1 hp)).imp' _ fun _ h => h.neg
  rw [show (ψ₂.transHomeomorph (Homeomorph.neg E3)).symm (axisPoint (3 / 2)) = φ t₂ w from hx₂.symm]
    at hw₂
  have hlim₂ : Tendsto (fun t => φ t (φ t₂ w)) atTop
      (𝓝 ((ψ₂.transHomeomorph (Homeomorph.neg E3)).symm (axisPoint 1))) := by
    simpa [comp_def] using hw₂.1.comp tendsto_neg_atTop_atBot
  refine ⟨g, Y, φ, _, _, ψ₁.symm '' closedBall 0 46 ∪ ψ₂.symm '' closedBall 0 46, (hord hY).1, hlin,
    hφ, fun x => ((hord hY).2 x).trans (hs₁ x), hb₁.isClosed_core.union hb₂.isClosed_core, ?_,
    fun x hx => ?_, ?_, isLinearZero_well hb₁' hg hY hlin, ?_,
    (hφ.tendsto_atBot_iff_flow t₁).1 hw₁.1, (hφ.tendsto_atTop_iff_flow t₂).1 hlim₂, ?_, ?_,
    fun t => ?_⟩
  · have h46 : closedBall (0 : E3) 46 ⊆ closedBall 0 128 :=
      closedBall_subset_closedBall (by norm_num)
    refine union_subset ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hψχ₁ (ψ₁.map_target (hb₁.closedBall_subset (h46 hy)))
    · rintro _ ⟨y, hy, rfl⟩
      exact hψχ₂ (ψ₂.map_target (hb₂.closedBall_subset (h46 hy)))
  · rw [mem_union, not_or] at hx
    exact (hb₂.eventuallyEq hx.2).eq_of_nhds.trans (hb₁.eventuallyEq hx.1).eq_of_nhds
  · have h1 : w ∉ ψ₁.source := fun h => by
      have := hneg w h
      rw [hw0, PiLp.zero_apply] at this
      linarith
    have h2 : w ∉ ψ₂.source := fun h => by
      have := (hpos w hw (hψ₂.subset h).2).1
      rw [hw0, PiLp.zero_apply] at this
      linarith
    rw [hb₂.eq_outside w h2, hb₁.eq_outside w h1, hfχ w hw, hw0, PiLp.zero_apply]
  · exact (isLinearZero_opposite_iff (Nat.zero_le 3)).1 hz₂
  · exact hψχ₁ (ψ₁.map_target (hb₁.axisPoint_mem_target (one_pow 2)))
  · exact hψχ₂ ((ψ₂.transHomeomorph (Homeomorph.neg E3)).map_target
      (hb₂'.axisPoint_mem_target (one_pow 2)))
  · rcases le_or_gt t t₁ with h1 | h1
    · have := hψχ₁ (hw₁.2 (t - t₁) (by linarith))
      rwa [← hφ.map_add, sub_add_cancel] at this
    rcases le_or_gt t₂ t with h2 | h2
    · have := hψχ₂ (hw₂.2 (-(t - t₂)) (by linarith))
      rwa [neg_neg, ← hφ.map_add, sub_add_cancel] at this
    · have h3 : t ∈ Ioo s₁ s₂ := ⟨ht₁'.1.trans h1, h2.trans ht₂'.2⟩
      rw [show φ t w = _ from hline h3]
      exact χ.map_target (htar t (by linarith [hs t (Ioo_subset_Icc_self h3)]))

end FurtherTheory.FloerNaturality

end
