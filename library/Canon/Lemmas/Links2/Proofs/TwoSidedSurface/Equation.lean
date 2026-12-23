/-
A regular equation of a surface that is flat in charts and has a bicollar.
-/
import Canon.Lemmas.Port.Manifold.ThreeSurface.Retraction
import Canon.Manifold.PointsInward
import Canon.Manifold3.TwoSided
import Canon.Published2.TwoSidedSurface

/-!
# Equations of bicollared surfaces

A closed subset of a smooth 3-manifold which charts carry to the plane of vanishing third coordinate
has, near each point, the third coordinate as an equation.  A bicollar tells the two sides of the
subset apart, so the signs of these equations can be chosen to agree, and a partition of unity
combines them to one equation.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.TwoSidedSurface

open Published2.TwoSidedSurface

section Sides

variable {M : Type*} [TopologicalSpace M]

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem pos_or_neg {A : Set M} (hA : IsPreconnected A) {τ : M → ℝ} (hτ : ContinuousOn τ A)
    (h0 : ∀ y ∈ A, τ y ≠ 0) : (∀ y ∈ A, 0 < τ y) ∨ ∀ y ∈ A, τ y < 0 := by
  by_contra! h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
  obtain ⟨y, hy, hy0⟩ := hA.intermediate_value ha hb hτ ⟨ha', hb'⟩
  exact h0 y hy hy0

/-- A function whose zeros cut a set into two connected halves has, up to a global sign, the sign of
every continuous function with the same zeros that takes both signs. -/
theorem exists_sign {O : Set M} {f τ : M → ℝ} (hτ : ContinuousOn τ O)
    (hz : ∀ y ∈ O, f y = 0 ↔ τ y = 0) (hp : IsPreconnected {y ∈ O | 0 < f y})
    (hn : IsPreconnected {y ∈ O | f y < 0}) (h₁ : ∃ y ∈ O, 0 < τ y) (h₂ : ∃ y ∈ O, τ y < 0) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ y ∈ O, 0 < ε * f y ↔ 0 < τ y := by
  obtain ⟨a, ha, ha'⟩ := h₁
  obtain ⟨b, hb, hb'⟩ := h₂
  have hne : ∀ y ∈ O, f y ≠ 0 → τ y ≠ 0 := fun y hy h => fun h' => h ((hz y hy).2 h')
  rcases pos_or_neg hp (hτ.mono fun y hy => hy.1) fun y hy => hne y hy.1 hy.2.ne' with h | h <;>
    rcases pos_or_neg hn (hτ.mono fun y hy => hy.1) fun y hy => hne y hy.1 hy.2.ne with h' | h'
  · rcases lt_trichotomy (f b) 0 with hf | hf | hf
    · exact absurd (h' b ⟨hb, hf⟩) hb'.not_gt
    · exact absurd ((hz b hb).1 hf) hb'.ne
    · exact absurd (h b ⟨hb, hf⟩) hb'.not_gt
  · refine ⟨1, by norm_num, fun y hy => ?_⟩
    rw [one_mul]
    refine ⟨fun hf => h y ⟨hy, hf⟩, fun ht => ?_⟩
    by_contra! hf
    rcases hf.lt_or_eq with hf | hf
    · exact (h' y ⟨hy, hf⟩).not_gt ht
    · exact ht.ne' ((hz y hy).1 hf)
  · refine ⟨-1, by norm_num, fun y hy => ?_⟩
    rw [neg_one_mul, neg_pos]
    refine ⟨fun hf => h' y ⟨hy, hf⟩, fun ht => ?_⟩
    by_contra! hf
    rcases hf.lt_or_eq with hf | hf
    · exact (h y ⟨hy, hf⟩).not_gt ht
    · exact ht.ne' ((hz y hy).1 hf.symm)
  · rcases lt_trichotomy (f a) 0 with hf | hf | hf
    · exact absurd (h' a ⟨ha, hf⟩) ha'.not_gt
    · exact absurd ((hz a ha).1 hf) ha'.ne'
    · exact absurd (h a ⟨ha, hf⟩) ha'.not_gt

/-- The level of a point in a bicollar is a continuous function on a neighbourhood of the set, with
the set as its zeros, and takes both signs near each point of the set. -/
theorem exists_level {B S : Set M} (h : Manifold3.IsTwoSidedRel B S) :
    ∃ (N : Set M) (τ : M → ℝ), IsOpen N ∧ S ⊆ N ∧ ContinuousOn τ N ∧ (∀ y ∈ N, y ∈ S ↔ τ y = 0) ∧
      ∀ x ∈ S, ∀ O ∈ 𝓝 x, (∃ y ∈ O, 0 < τ y) ∧ ∃ y ∈ O, τ y < 0 := by
  obtain ⟨c, hc, hc0, hcS, -⟩ := h
  set τ : M → ℝ := Function.extend c (fun p => (p.2 : ℝ)) 0
  have hτ : ∀ p, τ (c p) = p.2 := fun p => hc.injective.extend_apply _ _ p
  have hcont : ContinuousOn τ (range c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (continuous_snd.comp hc.toHomeomorph.symm.continuous)).congr
      fun y => ?_
    obtain ⟨p, rfl⟩ := hc.toHomeomorph.surjective y
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, domRestrict_apply]
    exact (hτ p).symm
  have hS0 : ∀ (x : S) (p), c p = x → (p.2 : ℝ) = 0 := fun x p hp => by
    have := hc.injective (hp.trans (hc0 x ⟨0, by simp⟩ rfl).symm)
    rw [this]
  refine ⟨interior (range c), τ, isOpen_interior, subset_interior_iff_mem_nhdsSet.2 hcS,
    hcont.mono interior_subset, fun y hy => ?_, fun x hx O hO => ?_⟩
  · obtain ⟨p, rfl⟩ := interior_subset hy
    rw [hτ]
    exact ⟨fun hp => hS0 ⟨_, hp⟩ p rfl, fun hp => hc0 p.1 p.2 hp ▸ p.1.2⟩
  · have hx0 : c (⟨x, hx⟩, ⟨0, by simp⟩) = x := hc0 _ _ rfl
    have hO' : ∀ᶠ t : Icc (-1 : ℝ) 1 in 𝓝 ⟨0, by simp⟩, c (⟨x, hx⟩, t) ∈ O := by
      have : Continuous fun t : Icc (-1 : ℝ) 1 => c (⟨x, hx⟩, t) :=
        hc.continuous.comp (by fun_prop)
      exact this.continuousAt.preimage_mem_nhds (by rwa [hx0])
    rw [nhds_subtype_eq_comap, eventually_comap, Metric.eventually_nhds_iff] at hO'
    obtain ⟨δ, hδ, h⟩ := hO'
    set t := min (δ / 2) 1
    have ht : 0 < t := lt_min (half_pos hδ) one_pos
    have ht' : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht1 : t ≤ 1 := min_le_right _ _
    refine ⟨⟨_, h (y := t) (by simpa [abs_of_pos ht] using ht') ⟨t, by linarith, ht1⟩ rfl, ?_⟩,
      _, h (y := -t) (by simpa [abs_of_pos ht] using ht') ⟨-t, by linarith, by linarith⟩ rfl, ?_⟩
    · rw [hτ]
      exact ht
    · rw [hτ]
      exact neg_neg_of_pos ht

end Sides

variable {M : Type*} [TopologicalSpace M]

/-- Inside an open set, around a point of the domain of a chart, there is an open part of the domain
in which every convex condition on the coordinates gives a preconnected set. -/
theorem exists_convex_box (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) {x : M}
    (hx : x ∈ e.source) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ e.source ∩ U ∧ ∀ C : Set (EuclideanSpace ℝ (Fin 3)),
      Convex ℝ C → IsPreconnected {y ∈ O | (e y).val ∈ C} := by
  set d := e.restrOpen U hU
  have hxd : x ∈ d.source := ⟨hx, hxU⟩
  obtain ⟨W, hW, hWt⟩ := isOpen_induced_iff.1 d.open_target
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hW.mem_nhds ((Set.ext_iff.1 hWt (d x)).2 (d.map_source hxd)))
  have ht : Subtype.val ⁻¹' Metric.ball (d x).val r ⊆ d.target := fun q hq =>
    (Set.ext_iff.1 hWt q).1 (hball hq)
  refine ⟨d.source ∩ d ⁻¹' (Subtype.val ⁻¹' Metric.ball (d x).val r),
    d.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨hxd, Metric.mem_ball_self hr⟩, fun y hy => hy.1, fun C hC => ?_⟩
  have hpre : IsPreconnected (Subtype.val ⁻¹' (Metric.ball (d x).val r ∩ C) :
      Set (EuclideanHalfSpace 3)) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert ((convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).isLinear 0).inter
      ((convex_ball (d x).val r).inter hC)).isPreconnected using 1
    exact Set.ext fun q => ⟨fun ⟨a, ha, haq⟩ => haq ▸ ⟨a.2, ha⟩, fun hq => ⟨⟨q, hq.1⟩, hq.2, rfl⟩⟩
  convert hpre.image d.symm (d.continuousOn_symm.mono fun q hq => ht hq.1) using 1
  ext y
  constructor
  · rintro ⟨hy, hyC⟩
    exact ⟨d y, ⟨hy.2, hyC⟩, d.left_inv hy.1⟩
  · rintro ⟨q, hq, rfl⟩
    have h := d.right_inv (ht hq.1)
    exact ⟨⟨d.map_target (ht hq.1), by rw [mem_preimage, h]; exact hq.1⟩,
      show (d (d.symm q)).val ∈ C by rw [h]; exact hq.2⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M]

/-- In a chart of a smooth 3-manifold the lines in the third direction are smooth paths, which stay
in the boundary if they meet it. -/
theorem exists_chartLine {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : M} (hx : x ∈ e.source) (ε : ℝ) :
    ∃ δ > (0 : ℝ), ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡∂ 3) ∞ p (Ioo (-δ) δ) ∧ p 0 = x ∧
      (x ∈ (𝓡∂ 3).boundary M → ∀ t ∈ Ioo (-δ) δ, p t ∈ (𝓡∂ 3).boundary M) ∧
      ∀ t ∈ Ioo (-δ) δ, (e (p t)).val 2 = (e x).val 2 + t * ε := by
  set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    (e x).val + (t * ε) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hq : ContDiff ℝ ∞ q := by fun_prop
  have hq0 : ∀ t, q t 0 = (e x).val 0 := fun t => by simp [q]
  have hqH : ∀ t, q t ∈ Port.upperHalf := fun t => (e x).2.trans_eq (hq0 t).symm
  have hx0 : (𝓡∂ 3).symm (q 0) = e x := by
    rw [show q 0 = (e x).val by simp [q]]
    exact (𝓡∂ 3).left_inv _
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 ((e.open_target.preimage
    (𝓡∂ 3).continuous_symm).preimage hq.continuous) 0 (by
      rw [mem_preimage, mem_preimage, hx0]
      exact e.map_source hx)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδt
  have hval : ∀ t ∈ Ioo (-δ) δ, (e (e.symm ((𝓡∂ 3).symm (q t)))).val = q t := fun t ht =>
    Port.chart_symm_model_symm (hqH t) (hδt ht)
  have hsrc : ∀ t ∈ Ioo (-δ) δ, e.symm ((𝓡∂ 3).symm (q t)) ∈ e.source := fun t ht =>
    e.map_target (hδt ht)
  refine ⟨δ, hδ, fun t => e.symm ((𝓡∂ 3).symm (q t)),
    (Port.contMDiffOn_chart_symm_model he).comp hq.contMDiff.contMDiffOn fun t ht =>
      ⟨hδt ht, hqH t⟩, ?_, fun hb t ht => ?_, fun t ht => ?_⟩
  · show e.symm ((𝓡∂ 3).symm (q 0)) = x
    rw [hx0, e.left_inv hx]
  · rw [Port.mem_boundary_iff_chart_zero e (hsrc t ht), hval t ht, hq0]
    exact (Port.mem_boundary_iff_chart_zero e hx).1 hb
  · rw [hval t ht]
    simp [q]

/-- Near a point at which a chart flattens the zero set of a function that takes both signs, the
third coordinate or its opposite has the sign of the function, and there is a smooth path along
which it grows with speed one. -/
theorem exists_localEquation {N : Set M} {τ : M → ℝ} (hN : IsOpen N) (hτ : ContinuousOn τ N) {x : M}
    (hx : x ∈ N) (hs : ∀ O ∈ 𝓝 x, (∃ y ∈ O, 0 < τ y) ∧ ∃ y ∈ O, τ y < 0)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) (hxe : x ∈ e.source)
    (hez : ∀ y ∈ e.source ∩ N, (e y).val 2 = 0 ↔ τ y = 0) :
    ∃ (O : Set M) (g : M → ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ N ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g O ∧
      (∀ y ∈ O, (g y = 0 ↔ τ y = 0) ∧ (0 < g y ↔ 0 < τ y)) ∧
      ∀ y ∈ O, τ y = 0 → ∃ δ > (0 : ℝ), ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡∂ 3) ∞ p (Ioo (-δ) δ) ∧
        p 0 = y ∧ (y ∈ (𝓡∂ 3).boundary M → ∀ t ∈ Ioo (-δ) δ, p t ∈ (𝓡∂ 3).boundary M) ∧
        ∀ t ∈ Ioo (-δ) δ, g (p t) = t := by
  obtain ⟨O, hO, hxO, hOs, hpre⟩ := exists_convex_box e hxe hN hx
  have hlin : IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isLinear
  obtain ⟨ε, hε, hsign⟩ := exists_sign (f := fun y => (e y).val 2)
    (hτ.mono fun y hy => (hOs hy).2) (fun y hy => hez y (hOs hy))
    (hpre _ (convex_halfSpace_gt hlin 0)) (hpre _ (convex_halfSpace_lt hlin 0))
    (hs O (hO.mem_nhds hxO)).1 (hs O (hO.mem_nhds hxO)).2
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
  refine ⟨O, fun y => ε * (e y).val 2, hO, hxO, fun y hy => (hOs hy).2, ?_, fun y hy =>
    ⟨by rw [mul_eq_zero, or_iff_right hε0, hez y (hOs hy)], hsign y hy⟩, fun y hy hy0 => ?_⟩
  · have hc := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.const_smul (n := ∞) ε
    exact hc.contMDiff.comp_contMDiffOn ((𝓡∂ 3).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun y hy => (hOs hy).1))
  · obtain ⟨δ, hδ, p, hp, hp0, hpb, hpe⟩ := exists_chartLine he (hOs hy).1 ε
    refine ⟨δ, hδ, p, hp, hp0, hpb, fun t ht => ?_⟩
    show ε * (e (p t)).val 2 = t
    rw [hpe t ht, (hez y (hOs hy)).2 hy0, zero_add, mul_left_comm, hε, mul_one]

/-- A function that vanishes at the start of a smooth path, and grows along it at least as fast as a
positive multiple of the time, has a nonzero differential on the velocity of the path. -/
theorem mfderiv_velocity_ne_zero {F : M → ℝ} {p : ℝ → M}
    (hp : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) p 0) (hF : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (p 0))
    (hF0 : F (p 0) = 0) {c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ F (p t)) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (p 0) (mfderiv 𝓘(ℝ) (𝓡∂ 3) p 0 (1 : ℝ)) ≠ 0 := by
  have hd : HasDerivAt (F ∘ p) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) (F ∘ p) 0 (1 : ℝ)) 0 := by
    rw [mfderiv_eq_fderiv]
    exact (hF.comp 0 hp).differentiableAt.hasDerivAt
  have hle := ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0)
    (lt_irrefl (0 : ℝ))).1 hd.hasDerivWithinAt) (b := c) (by
      filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hF0, sub_zero, sub_zero]
      exact (le_div_iff₀ ht0).2 ht)
  exact fun h0 => (hc.trans_le hle).ne' ((mfderiv_comp_apply 0 hF hp (1 : ℝ)).trans h0)

/-- **Bicollared surfaces have an equation.**  A closed subset of a smooth 3-manifold which charts
carry to the plane of vanishing third coordinate, and which has a bicollar, is a two-sided smooth
surface. -/
theorem isTwoSidedSurface_of_isTwoSidedRel [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {B S : Set M} (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ S ↔ (e y).val 2 = 0) (h : Manifold3.IsTwoSidedRel B S) :
    IsTwoSidedSurface S := by
  obtain ⟨N, τ, hN, hSN, hτ, hz, hs⟩ := exists_level h
  choose e he hxe heS using fun x : S => hflat x x.2
  choose O g hO hxO hON hg hsign hpath using fun x : S =>
    exists_localEquation hN hτ (hSN x.2) (hs x x.2) (he x) (hxe x) fun y hy => by
      rw [← heS x y hy.1, hz y hy.2]
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) hS O hO
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
  have hmem : ∀ i y, ρ i y ≠ 0 → y ∈ O i := fun i y h => hρ i (subset_tsupport _ h)
  set F : M → ℝ := fun y => ∑ᶠ i, ρ i y • g i y
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F := ρ.contMDiff_finsum_smul fun i y hy =>
    (hg i).contMDiffAt ((hO i).mem_nhds (hρ i hy))
  have hfin : ∀ (y : M) (σ : ℝ), Function.HasFiniteSupport fun i => ρ i y • (σ * g i y) :=
    fun y σ => (ρ.locallyFinite.point_finite y).subset fun i hi h => hi (by simp [h])
  have hF0 : ∀ y ∈ N, τ y = 0 → F y = 0 := fun y _ hy =>
    finsum_eq_zero_of_forall_eq_zero fun i => by
      by_cases h0 : ρ i y = 0
      · simp [h0]
      · rw [(hsign i y (hmem i y h0)).1.2 hy, smul_zero]
  have hFσ : ∀ (σ : ℝ) (y : M), (∀ i, ρ i y ≠ 0 → 0 < σ * g i y) →
      ∀ i, ρ i y * (σ * g i y) ≤ σ * F y := fun σ y h i => by
    refine (single_le_finsum i (hfin y σ) fun j => ?_).trans_eq
      ((finsum_congr fun j => ?_).trans (smul_finsum σ fun j => ρ j y • g j y).symm)
    · by_cases h0 : ρ j y = 0
      · simp [h0]
      · exact smul_nonneg (ρ.nonneg j y) (h j h0).le
    · simp only [smul_eq_mul]
      ring
  have hpos : ∀ y, 0 < τ y → ∀ i, ρ i y ≠ 0 → 0 < 1 * g i y := fun y hy i h0 => by
    rw [one_mul]
    exact (hsign i y (hmem i y h0)).2.2 hy
  have hneg : ∀ y, τ y < 0 → ∀ i, ρ i y ≠ 0 → 0 < -1 * g i y := fun y hy i h0 => by
    have h := hsign i y (hmem i y h0)
    rw [neg_one_mul, neg_pos]
    exact lt_of_le_of_ne (not_lt.1 fun h' => hy.not_gt (h.2.1 h')) fun h' => hy.ne (h.1.1 h')
  have hstrict : ∀ (σ : ℝ) (y : M), (∀ i, ρ i y ≠ 0 → 0 < σ * g i y) → (∃ i, ρ i y ≠ 0) →
      F y ≠ 0 := fun σ y h ⟨i, hi⟩ h0 => by
    have := hFσ σ y h i
    rw [h0, mul_zero] at this
    exact this.not_gt (mul_pos ((ρ.nonneg i y).lt_of_ne' hi) (h i hi))
  have hreg : ∀ x ∈ S, ∃ δ > (0 : ℝ), ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡∂ 3) ∞ p (Ioo (-δ) δ) ∧
      p 0 = x ∧ (x ∈ (𝓡∂ 3).boundary M → ∀ t ∈ Ioo (-δ) δ, p t ∈ (𝓡∂ 3).boundary M) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (p 0) (mfderiv 𝓘(ℝ) (𝓡∂ 3) p 0 (1 : ℝ)) ≠ 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem hx
    obtain ⟨δ, hδ, p, hp, hp0, hpb, hgp⟩ := hpath i x (hmem i x hi.ne') ((hz x (hSN hx)).1 hx)
    have hp' : ContMDiffAt 𝓘(ℝ) (𝓡∂ 3) ∞ p 0 :=
      (hp 0 ⟨by linarith, hδ⟩).contMDiffAt (Ioo_mem_nhds (by linarith) hδ)
    refine ⟨δ, hδ, p, hp, hp0, hpb, mfderiv_velocity_ne_zero (hp'.mdifferentiableAt (by simp))
      (hF.contMDiffAt.mdifferentiableAt (by simp)) ?_ (half_pos hi) ?_⟩
    · rw [hp0]
      exact hF0 x (hSN hx) ((hz x (hSN hx)).1 hx)
    · have hρp : ∀ᶠ t in 𝓝 (0 : ℝ), ρ i x / 2 < ρ i (p t) :=
        ((ρ i).contMDiff.continuous.continuousAt.comp hp'.continuousAt).eventually_const_lt
          (by simpa [hp0] using hi)
      filter_upwards [hρp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ)) |> mem_nhdsWithin_of_mem_nhds]
        with t ht ht0 htδ
      have ht0' : (0 : ℝ) < t := ht0
      have hτt : 0 < τ (p t) := (hsign i (p t) (hmem i (p t) ((half_pos hi).trans ht).ne')).2.1
        (by rwa [hgp t htδ])
      have h1 := hFσ 1 (p t) (hpos _ hτt) i
      rw [one_mul, one_mul, hgp t htδ] at h1
      exact (mul_le_mul_of_nonneg_right ht.le ht0'.le).trans h1
  refine ⟨hS, {y | ∃ i, ρ i y ≠ 0}, F, ?_, ?_, hF.contMDiffOn, fun x hx h0 => ?_, fun x hx hb => ?_⟩
  · rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_ne.preimage (ρ i).contMDiff.continuous
  · ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem hy
      exact ⟨⟨i, hi.ne'⟩, hF0 y (hSN hy) ((hz y (hSN hy)).1 hy)⟩
    · rintro ⟨⟨i, hi⟩, hy⟩
      have hyN := hON i (hmem i y hi)
      rw [hz y hyN]
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h | h
      · exact hstrict (-1) y (hneg y h) ⟨i, hi⟩ hy
      · exact hstrict 1 y (hpos y h) ⟨i, hi⟩ hy
  · obtain ⟨δ, hδ, p, hp, rfl, hpb, hpF⟩ := hreg x hx
    exact hpF (DFunLike.congr_fun h0 _)
  · obtain ⟨δ, hδ, p, hp, rfl, hpb, hpF⟩ := hreg x hx
    exact ⟨_, Submodule.subset_span ⟨δ, hδ, p, hp, hpb hb, rfl, rfl⟩, hpF⟩

end Published2.Links.TwoSidedSurface
