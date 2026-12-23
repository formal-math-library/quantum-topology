/-
Frames along the common curves of two crossed surfaces.
-/
import Canon.Lemmas.GordonLitherland.ComplementSide
import Canon.Lemmas.GordonLitherland.ColouringForms
import Canon.Lemmas.GordonLitherland.CrossingSign
import Canon.Lemmas.GordonLitherland.Loops.Position

/-!
# Frames along crossing circles and along the edge

Along a crossing circle or a component of the edge the cross products of the two unit normals with
the velocity are tangent each to one surface and transverse to the other.  With suitable signs,
`cos θ u + sin θ v` then points at `θ = π / 4` and `5π / 4` into `C` and at the other two odd
multiples of `π / 4` into `B` along a circle; along the edge, into the quadrant between the
surfaces at `π / 4` and out of both at `5π / 4`.

## Main results

* `Knot.GordonLitherland.exists_normalPair`.
* `Knot.GordonLitherland.IsCrossedPair.exists_crossing_frame`,
  `Knot.GordonLitherland.IsCrossedPair.exists_edge_frame`.
-/

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Knot.GordonLitherland

variable {d u v : ℝ → E3}

/-- Exchanging the two fields turns the angle over. -/
theorem ringPush_swap (d u v : ℝ → E3) (ε θ : ℝ) :
    ringPush d v u ε (Real.pi / 2 - θ) = ringPush d u v ε θ := funext fun t => by
  simp only [ringPush, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm (Real.sin θ • _)]

/-- A whole turn gives the same push-off. -/
theorem ringPush_add_two_pi (d u v : ℝ → E3) (ε θ : ℝ) :
    ringPush d u v ε (θ + 2 * Real.pi) = ringPush d u v ε θ := funext fun t => by
  simp [ringPush]

/-- A frame read in the other order is a frame. -/
theorem IsRingFrame.swap (h : IsRingFrame d u v) : IsRingFrame d v u := by
  refine ⟨h.contDiff_curve, h.contDiff_snd, h.contDiff_fst, h.periodic, h.injective,
    fun t a b c he => ?_, ?_⟩
  · obtain ⟨ha, hb, hc⟩ := h.indep t a c b (by rw [← he]; abel)
    exact ⟨ha, hc, hb⟩
  · obtain ⟨σ, hσ, hs⟩ := h.exists_sign
    exact ⟨σ, hσ, fun t => ⟨(hs t).2, (hs t).1⟩⟩

variable {F S B C : Set E3}

/-- The push-offs read from the other surface. -/
theorem IsSideFrame.eventually_ringPush_notMem_swap {E : Set E3} {ν : ℝ → E3}
    (h : IsSideFrame S E d v u ν) {K : Set ℝ} (hK : IsCompact K)
    (hK' : ∀ θ ∈ K, Real.cos θ ≠ 0 ∨ (Real.sin θ < 0 ∧
      ∀ t, ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 (d t) ∧
        HasStrictFDerivAt f D (d t) ∧ (∀ q ∈ U ∩ S, 0 ≤ f q) ∧
        (∀ q ∈ U ∩ range d, f q = 0) ∧ 0 < D (v t))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ ∈ K, ∀ t, ringPush d u v ε θ t ∉ S := by
  refine (h.eventually_ringPush_notMem
    (hK.image (f := fun θ : ℝ => Real.pi / 2 - θ) (by fun_prop))
    ?_).mono fun ε hε θ hθ t => ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    exact hK' θ hθ
  · rw [← ringPush_swap]
    exact hε _ (mem_image_of_mem _ hθ) t

variable {φ : OpenPartialHomeomorph E3 E3} {p N : E3}

/-- A short step has, in a chart, a coordinate of the sign of its derivative. -/
theorem eventually_chart_coord_pos (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) (hp : p ∈ φ.source)
    {i : Fin 3} (h0 : φ p i = 0) :
    (0 < fderiv ℝ φ p N i →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • N ∈ φ.source ∧ 0 < φ (p + ε • N) i) ∧
      (fderiv ℝ φ p N i < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • N ∈ φ.source ∧ φ (p + ε • N) i < 0) := by
  have hline : HasDerivAt (fun ε : ℝ => p + ε • N) N 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add p
  have hd : HasDerivAt (fun ε : ℝ => φ (p + ε • N) i) (fderiv ℝ φ p N i) 0 := by
    have h1 := (differentiableAt_chart hφ hp).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (by simp)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h1
  have hsrc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • N ∈ φ.source :=
    nhdsWithin_le_nhds (hline.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (by simpa using hp)))
  have hslope : Tendsto (fun ε : ℝ => ε⁻¹ * φ (p + ε • N) i) (𝓝[>] 0)
      (𝓝 (fderiv ℝ φ p N i)) := by
    have := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    simpa [h0, smul_eq_mul] using this
  constructor <;> intro hpos
  · filter_upwards [hsrc, hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin]
      with ε hs hε hε0
    exact ⟨hs, (mul_pos_iff_of_pos_left (inv_pos.2 hε0)).1 hε⟩
  · filter_upwards [hsrc, hslope.eventually (gt_mem_nhds hpos), self_mem_nhdsWithin]
      with ε hs hε hε0
    exact ⟨hs, neg_of_mul_neg_right hε (inv_pos.2 hε0).le⟩

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}

/-- The two unit normals along a common curve at whose points a chart makes the surfaces lie in
two coordinate planes. -/
theorem exists_normalPair (h : IsCrossedPair L c F S) (hd : ContDiff ℝ ∞ d)
    (hdp : Function.Periodic d (2 * Real.pi)) (hd0 : ∀ t, deriv d t ≠ 0)
    (hmem : ∀ t, d t ∈ F ∩ S)
    (hch : ∀ t, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, d t ∈ φ.source ∧
      (∀ q ∈ φ.source ∩ F, φ q 0 = 0) ∧ ∀ q ∈ φ.source ∩ S, φ q 1 = 0) :
    ∃ ν ν' u₀ v₀ : ℝ → E3, IsTransferLinkingNumber.IsNormalAlong F d ν ∧
      IsTransferLinkingNumber.IsNormalAlong S d ν' ∧ ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ v₀ ∧
      (∀ t, ⟪ν t, u₀ t⟫ = 0 ∧ ⟪ν t, v₀ t⟫ ≠ 0 ∧ ⟪ν' t, v₀ t⟫ = 0 ∧ ⟪ν' t, u₀ t⟫ ≠ 0) ∧
      (∀ t (a b e : ℝ), a • deriv d t + b • u₀ t + e • v₀ t = 0 → a = 0 ∧ b = 0 ∧ e = 0) ∧
      ∃ σ σ' : ℝ, (σ = 1 ∨ σ = -1) ∧ (σ' = 1 ∨ σ' = -1) ∧
        ∀ t, u₀ (t + 2 * Real.pi) = σ • u₀ t ∧ v₀ (t + 2 * Real.pi) = σ' • v₀ t := by
  obtain ⟨ν, hν⟩ := exists_isNormalAlong h.isSurfaceAt_left h.isSurfaceWithEdgeAt_left hd
    fun t => (hmem t).1
  obtain ⟨ν', hν'⟩ := exists_isNormalAlong h.isSurfaceAt_right h.swap.isSurfaceWithEdgeAt_left hd
    fun t => (hmem t).2
  have hTF : ∀ t, deriv d t ∈ tangentConeAt ℝ F (d t) := fun t =>
    BallCurve.hasDerivAt_mem_tangentConeAt ((hd.differentiable (by simp) t).hasDerivAt)
      fun s => (hmem s).1
  have hTS : ∀ t, deriv d t ∈ tangentConeAt ℝ S (d t) := fun t =>
    BallCurve.hasDerivAt_mem_tangentConeAt ((hd.differentiable (by simp) t).hasDerivAt)
      fun s => (hmem s).2
  have hd' : ContDiff ℝ ∞ (deriv d) := (contDiff_infty_iff_deriv.1 hd).2
  set u₀ := fun t => cross (ν t) (deriv d t) with hu₀
  set v₀ := fun t => cross (ν' t) (deriv d t) with hv₀
  have hanti : ∀ t, ⟪ν' t, u₀ t⟫ = -⟪ν t, v₀ t⟫ := fun t => by
    simp only [hu₀, hv₀, inner_eq_three]
    simp [cross]
    ring
  have hτ : ∀ t, ⟪ν t, v₀ t⟫ ≠ 0 := by
    intro t hz
    obtain ⟨φ, hφ, hps, hφF, hφS⟩ := hch t
    obtain ⟨k, -, hkD⟩ := exists_coord_eq_inner_of_surface h.isSurfaceAt_left
      h.isSurfaceWithEdgeAt_left hφ hps hφF (hmem t).1 (hν.2 t).1 (hν.2 t).2
    obtain ⟨k', -, hkD'⟩ := exists_coord_eq_inner_of_surface h.isSurfaceAt_right
      h.swap.isSurfaceWithEdgeAt_left hφ hps hφS (hmem t).2 (hν'.2 t).1 (hν'.2 t).2
    set A := fderiv ℝ φ (d t)
    have hT0 : A (deriv d t) 0 = 0 ∧ A (deriv d t) 1 = 0 := by
      rw [hkD, hkD', (hν.2 t).2 (deriv d t) (hTF t), (hν'.2 t).2 (deriv d t) (hTS t),
        mul_zero, mul_zero]
      exact ⟨rfl, rfl⟩
    have hv0 : A (v₀ t) 0 = 0 ∧ A (v₀ t) 1 = 0 := by
      rw [hkD, hkD', hz, real_inner_comm (v₀ t) (ν' t)]
      simp only [hv₀, inner_cross_left, mul_zero, and_self]
    have hinj : Function.Injective A := fun x y e => by
      rw [← fderiv_chart_symm_comp hφ hps x, ← fderiv_chart_symm_comp hφ hps y]
      exact congrArg _ e
    have hT2 : A (deriv d t) 2 ≠ 0 := fun h2 => hd0 t (hinj (by
      ext i; fin_cases i <;> simp [hT0.1, hT0.2, h2]))
    have hpar : v₀ t = (A (v₀ t) 2 / A (deriv d t) 2) • (deriv d t) := hinj (by
      ext i; fin_cases i <;> simp [hT0.1, hT0.2, hv0.1, hv0.2, hT2])
    have hself : ⟪v₀ t, v₀ t⟫ = 0 := by
      conv_lhs => arg 3; rw [hpar]
      rw [real_inner_smul_right, hv₀]
      simp only [inner_cross_right, mul_zero]
    rw [hv₀, inner_cross_cross, (hν'.2 t).2 _ (hTS t), real_inner_self_eq_norm_sq,
      (hν'.2 t).1, one_pow, one_mul, zero_pow two_ne_zero, sub_zero] at hself
    exact hd0 t (inner_self_eq_zero.1 hself)
  have hshift : ∀ {G : Set E3} {μ : ℝ → E3}, (∀ q ∈ G \ L.carrier, IsSurfaceAt G q) →
      (∀ q ∈ L.carrier, IsSurfaceWithEdgeAt G L.carrier q) → (∀ t, d t ∈ G) →
      IsTransferLinkingNumber.IsNormalAlong G d μ →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, cross (μ (t + 2 * Real.pi)) (deriv d (t + 2 * Real.pi)) =
        σ • cross (μ t) (deriv d t) := by
    intro G μ hint hedge hG hμ
    have hper : ∀ t, deriv d (t + 2 * Real.pi) = deriv d t := fun t => by
      rw [← deriv_comp_add_const d (2 * Real.pi) t]
      exact congrArg (fun g => deriv g t) (funext hdp)
    have hμ' : IsTransferLinkingNumber.IsNormalAlong G d fun t => μ (t + 2 * Real.pi) :=
      ⟨hμ.1.comp (contDiff_id.add contDiff_const), fun t => by
        simpa [hdp t] using hμ.2 (t + 2 * Real.pi)⟩
    rcases hμ.eq_or_eq_neg hint hedge hG hμ' with he | he
    · exact ⟨1, .inl rfl, fun t => by rw [one_smul, hper, congrFun he t]⟩
    · refine ⟨-1, .inr rfl, fun t => ?_⟩
      rw [hper, congrFun he t, Pi.neg_apply]
      ext i
      fin_cases i <;> simp [cross] <;> ring
  obtain ⟨σ, hσ, hs⟩ := hshift h.isSurfaceAt_left h.isSurfaceWithEdgeAt_left
    (fun t => (hmem t).1) hν
  obtain ⟨σ', hσ', hs'⟩ := hshift h.isSurfaceAt_right h.swap.isSurfaceWithEdgeAt_left
    (fun t => (hmem t).2) hν'
  have hiu : ∀ t, ⟪ν t, u₀ t⟫ = 0 := fun t => by rw [real_inner_comm]; exact inner_cross_left _ _
  have hiv : ∀ t, ⟪ν' t, v₀ t⟫ = 0 := fun t => by rw [real_inner_comm]; exact inner_cross_left _ _
  refine ⟨ν, ν', u₀, v₀, hν, hν', contDiff_cross hν.1 hd', contDiff_cross hν'.1 hd',
    fun t => ⟨hiu t, hτ t, hiv t, by rw [hanti, neg_ne_zero]; exact hτ t⟩,
    fun t a b e he => ?_, σ, σ', hσ, hσ', fun t => ⟨hs t, hs' t⟩⟩
  have h1 := congrArg (fun x => ⟪ν t, x⟫) he
  have h2 := congrArg (fun x => ⟪ν' t, x⟫) he
  simp only [inner_add_right, real_inner_smul_right, (hν.2 t).2 _ (hTF t), hiu, inner_zero_right,
    mul_zero, zero_add] at h1
  simp only [inner_add_right, real_inner_smul_right, (hν'.2 t).2 _ (hTS t), hiv, inner_zero_right,
    mul_zero, zero_add, add_zero, hanti, mul_neg, neg_eq_zero] at h2
  obtain rfl : e = 0 := (mul_eq_zero.1 h1).resolve_right (hτ t)
  obtain rfl : b = 0 := (mul_eq_zero.1 h2).resolve_right (hτ t)
  rw [zero_smul, zero_smul, add_zero, add_zero] at he
  exact ⟨(smul_eq_zero.1 he).resolve_right (hd0 t), rfl, rfl⟩

/-- The frame made of the pair with signs. -/
theorem isSideFrame_pair (h : IsCrossedPair L c F S) {ν ν' u₀ v₀ : ℝ → E3}
    (hd : ContDiff ℝ ∞ d) (hdp : Function.Periodic d (2 * Real.pi))
    (hinj : ∀ s t, d s = d t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hmem : ∀ t, d t ∈ F ∩ S)
    (hν : IsTransferLinkingNumber.IsNormalAlong F d ν)
    (hν' : IsTransferLinkingNumber.IsNormalAlong S d ν') (hu : ContDiff ℝ ∞ u₀)
    (hv : ContDiff ℝ ∞ v₀)
    (hi : ∀ t, ⟪ν t, u₀ t⟫ = 0 ∧ ⟪ν t, v₀ t⟫ ≠ 0 ∧ ⟪ν' t, v₀ t⟫ = 0 ∧ ⟪ν' t, u₀ t⟫ ≠ 0)
    (hind : ∀ t (a b e : ℝ), a • deriv d t + b • u₀ t + e • v₀ t = 0 → a = 0 ∧ b = 0 ∧ e = 0)
    {a b σ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ t, u₀ (t + 2 * Real.pi) = σ • u₀ t ∧ v₀ (t + 2 * Real.pi) = σ • v₀ t) :
    IsSideFrame F L.carrier d (a • u₀) (b • v₀) ν ∧
      IsSideFrame S L.carrier d (b • v₀) (a • u₀) ν' := by
  have hr : IsRingFrame d (a • u₀) (b • v₀) := by
    refine ⟨hd, hu.const_smul a, hv.const_smul b, hdp, hinj, fun t x y z he => ?_,
      σ, hσ, fun t => ⟨?_, ?_⟩⟩
    · simp only [Pi.smul_apply, smul_smul] at he
      obtain ⟨h1, h2, h3⟩ := hind t x (y * a) (z * b) he
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_right ha, (mul_eq_zero.1 h3).resolve_right hb⟩
    · simp only [Pi.smul_apply, (hs t).1, smul_comm a σ]
    · simp only [Pi.smul_apply, (hs t).2, smul_comm b σ]
  exact ⟨⟨hr, h.isSurfaceAt_left, h.isSurfaceWithEdgeAt_left, fun t => (hmem t).1, hν,
    fun t => by rw [Pi.smul_apply, real_inner_smul_right, (hi t).1, mul_zero],
    fun t => by rw [Pi.smul_apply, real_inner_smul_right]; exact mul_ne_zero hb (hi t).2.1⟩,
    ⟨hr.swap, h.isSurfaceAt_right, h.swap.isSurfaceWithEdgeAt_left, fun t => (hmem t).2, hν',
    fun t => by rw [Pi.smul_apply, real_inner_smul_right, (hi t).2.2.1, mul_zero],
    fun t => by rw [Pi.smul_apply, real_inner_smul_right]; exact mul_ne_zero ha (hi t).2.2.2⟩⟩

/-- A connected set off both surfaces has one colour. -/
theorem IsColouring.subset_or_subset (hc : IsColouring F S B C) {A : Set E3}
    (hA : IsPreconnected A) (hF : Disjoint A F) (hS : Disjoint A S) : A ⊆ B ∨ A ⊆ C :=
  isPreconnected_iff_subset_of_disjoint.1 hA B C hc.isOpen_left hc.isOpen_right
    (by
      rw [hc.union_eq]
      exact fun y hy hyX => hyX.elim (disjoint_left.1 hF hy) (disjoint_left.1 hS hy))
    (by rw [hc.disjoint.inter_eq, inter_empty])

/-- **The frame along a crossing circle.**  The push-offs at `π / 4` and `5π / 4` are short ones
into `C`, those at `3π / 4` and `7π / 4` into `B`. -/
theorem IsCrossedPair.exists_crossing_frame (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) (j : Fin m) :
    ∃ u v ν ν', IsSideFrame F L.carrier (c j) u v ν ∧ IsSideFrame S L.carrier (c j) v u ν' ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ringPush (c j) u v ε (Real.pi / 4) 0 ∈ C ∧ ringPush (c j) u v ε (5 * Real.pi / 4) 0 ∈ C ∧
        ringPush (c j) u v ε (3 * Real.pi / 4) 0 ∈ B ∧
        ringPush (c j) u v ε (7 * Real.pi / 4) 0 ∈ B := by
  have hd := link_contDiff c j
  have hc' : ∀ t, c j t ∈ c.carrier := fun t => mem_iUnion.2 ⟨j, mem_range_self t⟩
  have hmem : ∀ t, c j t ∈ F ∩ S := fun t => h.inter_eq.symm.subset (.inr (hc' t))
  obtain ⟨ν, ν', u₀, v₀, hν, hν', hu, hv, hi, hind, σ, σ', hσ, hσ', hs⟩ :=
    exists_normalPair h hd (c.periodic j) (link_deriv_ne_zero c j) hmem fun t => by
      obtain ⟨φ, hφ, hps, hF, hS⟩ := h.exists_chart_crossing _ (hc' t)
      exact ⟨φ, hφ, hps, fun q hq => (hF.subset (mem_image_of_mem φ hq)).2,
        fun q hq => (hS.subset (mem_image_of_mem φ hq)).2⟩
  set p := c j 0 with hp
  obtain ⟨φ, hφc, hps, -⟩ := h.exists_isCrossingChart hcol (hc' 0) univ_mem
  have hφ := hφc.mem_maximalAtlas
  obtain ⟨hp0, hp1⟩ := (hφc.mem_circles_iff p hps).1 (hc' 0)
  obtain ⟨k, hk, hkD⟩ := exists_coord_eq_inner_of_surface h.isSurfaceAt_left
    h.isSurfaceWithEdgeAt_left hφ hps (fun q hq => (hφc.mem_left_iff q hq.1).1 hq.2) (hmem 0).1
    (hν.2 0).1 (hν.2 0).2
  obtain ⟨k', hk', hkD'⟩ := exists_coord_eq_inner_of_surface h.isSurfaceAt_right
    h.swap.isSurfaceWithEdgeAt_left hφ hps (fun q hq => (hφc.mem_right_iff q hq.1).1 hq.2)
    (hmem 0).2 (hν'.2 0).1 (hν'.2 0).2
  -- the signs
  set x := k' * ⟪ν' 0, u₀ 0⟫ with hx
  set y := k * ⟪ν 0, v₀ 0⟫ with hy
  have hx0 : x ≠ 0 := mul_ne_zero hk' (hi 0).2.2.2
  have hy0 : y ≠ 0 := mul_ne_zero hk (hi 0).2.1
  have hD : ∀ α β : ℝ, fderiv ℝ φ p (α • x • u₀ 0 + β • y • v₀ 0) 0 = β * y ^ 2 ∧
      fderiv ℝ φ p (α • x • u₀ 0 + β • y • v₀ 0) 1 = α * x ^ 2 := fun α β => by
    rw [hkD, hkD']
    simp only [inner_add_right, real_inner_smul_right, (hi 0).1, (hi 0).2.2.1, hx, hy]
    constructor <;> ring
  have hsq : 0 < x ^ 2 ∧ 0 < y ^ 2 := ⟨by positivity, by positivity⟩
  have hcol' : ∀ α β : ℝ, α ≠ 0 → β ≠ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (0 < α * β → p + ε • (α • x • u₀ 0 + β • y • v₀ 0) ∈ C) ∧
        (α * β < 0 → p + ε • (α • x • u₀ 0 + β • y • v₀ 0) ∈ B) := by
    intro α β hα hβ
    set N := α • x • u₀ 0 + β • y • v₀ 0 with hN
    have h0 := eventually_chart_coord_pos (N := N) hφ hps hp0
    have h1 := eventually_chart_coord_pos (N := N) hφ hps hp1
    rw [(hD α β).1] at h0
    rw [(hD α β).2] at h1
    rcases lt_or_gt_of_ne hα with ha | ha <;> rcases lt_or_gt_of_ne hβ with hb | hb
    · filter_upwards [h0.2 (mul_neg_of_neg_of_pos hb hsq.2),
        h1.2 (mul_neg_of_neg_of_pos ha hsq.1)] with ε e0 e1
      exact ⟨fun _ => (hφc.mem_colour_iff _ e0.1).2 (mul_pos_of_neg_of_neg e0.2 e1.2),
        fun hn => absurd hn (not_lt.2 (mul_pos_of_neg_of_neg ha hb).le)⟩
    · filter_upwards [h0.1 (mul_pos hb hsq.2),
        h1.2 (mul_neg_of_neg_of_pos ha hsq.1)] with ε e0 e1
      exact ⟨fun hn => absurd hn (not_lt.2 (mul_neg_of_neg_of_pos ha hb).le),
        fun _ => (hφc.mem_other_colour_iff _ e0.1).2 (mul_neg_of_pos_of_neg e0.2 e1.2)⟩
    · filter_upwards [h0.2 (mul_neg_of_neg_of_pos hb hsq.2),
        h1.1 (mul_pos ha hsq.1)] with ε e0 e1
      exact ⟨fun hn => absurd hn (not_lt.2 (mul_neg_of_pos_of_neg ha hb).le),
        fun _ => (hφc.mem_other_colour_iff _ e0.1).2 (mul_neg_of_neg_of_pos e0.2 e1.2)⟩
    · filter_upwards [h0.1 (mul_pos hb hsq.2), h1.1 (mul_pos ha hsq.1)] with ε e0 e1
      exact ⟨fun _ => (hφc.mem_colour_iff _ e0.1).2 (mul_pos e0.2 e1.2),
        fun hn => absurd hn (not_lt.2 (mul_pos ha hb).le)⟩
  -- the two signs of the return agree, as the push into `C` returns into `C`
  have hσσ : σ = σ' := by
    by_contra hne
    have hm : σ * σ' < 0 := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    have hdc := hd.continuous
    have huc := hu.continuous
    have hvc := hv.continuous
    have hoffF := eventually_forall_add_smul_notMem_of_inner_ne_zero
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) h.isSurfaceAt_left
      h.isSurfaceWithEdgeAt_left (p := c j) (N := fun t => x • u₀ t + y • v₀ t) (ν := ν) hdc
      (fun t => (hmem t).1) (by fun_prop) (fun t _ => hν.2 t) fun t _ => by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (hi t).1, mul_zero,
          zero_add]
        exact mul_ne_zero hy0 (hi t).2.1
    have hoffS := eventually_forall_add_smul_notMem_of_inner_ne_zero
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) h.isSurfaceAt_right
      h.swap.isSurfaceWithEdgeAt_left (p := c j) (N := fun t => x • u₀ t + y • v₀ t) (ν := ν')
      hdc (fun t => (hmem t).2) (by fun_prop) (fun t _ => hν'.2 t) fun t _ => by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (hi t).2.2.1, mul_zero,
          add_zero]
        exact mul_ne_zero hx0 (hi t).2.2.2
    obtain ⟨ε, ⟨hF, hS⟩, hC, hB⟩ := ((hoffF.and hoffS).and
      ((hcol' 1 1 one_ne_zero one_ne_zero).and (hcol' σ σ'
        (by rintro rfl; simp at hm) (by rintro rfl; simp at hm)))).exists
    set γ := fun t => c j t + ε • (x • u₀ t + y • v₀ t) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγ0 : γ 0 ∈ C := by simpa [hγ] using hC.1 (by norm_num)
    have hγ1 : γ (2 * Real.pi) ∈ B := by
      have e : c j (2 * Real.pi) = p := (c.periodic j).eq
      have e' := hs 0
      rw [zero_add] at e'
      simp only [hγ, e, e'.1, e'.2, smul_comm x σ, smul_comm y σ']
      exact hB.2 hm
    rcases hcol.subset_or_subset (A := γ '' Icc 0 (2 * Real.pi))
      (isPreconnected_Icc.image _ hγc.continuousOn)
      (disjoint_left.2 fun z hz => by obtain ⟨t, ht, rfl⟩ := hz; exact hF t ht)
      (disjoint_left.2 fun z hz => by obtain ⟨t, ht, rfl⟩ := hz; exact hS t ht) with hh | hh
    · exact disjoint_left.1 hcol.disjoint
        (hh (mem_image_of_mem γ (left_mem_Icc.2 Real.two_pi_pos.le))) hγ0
    · exact disjoint_left.1 hcol.disjoint hγ1
        (hh (mem_image_of_mem γ (right_mem_Icc.2 Real.two_pi_pos.le)))
  subst hσσ
  obtain ⟨hsF, hsS⟩ := isSideFrame_pair h hd (c.periodic j)
    (fun s t he => (c.injective he).2) hmem hν hν' hu hv hi hind hx0 hy0 hσ hs
  refine ⟨_, _, _, _, hsF, hsS, ?_⟩
  have hring : ∀ θ ε : ℝ, ringPush (c j) (x • u₀) (y • v₀) ε θ 0 =
      p + ε • (Real.cos θ • x • u₀ 0 + Real.sin θ • y • v₀ 0) := fun θ ε => by
    simp [ringPush, hp]
  set r := Real.sqrt 2 / 2 with hr
  have hr0 : 0 < r := by positivity
  have e1 : Real.cos (Real.pi / 4) = r ∧ Real.sin (Real.pi / 4) = r :=
    ⟨Real.cos_pi_div_four, Real.sin_pi_div_four⟩
  have e5 : Real.cos (5 * Real.pi / 4) = -r ∧ Real.sin (5 * Real.pi / 4) = -r := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
      e1.1, e1.2]
    exact ⟨rfl, rfl⟩
  have e3 : Real.cos (3 * Real.pi / 4) = -r ∧ Real.sin (3 * Real.pi / 4) = r := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      e1.1, e1.2]
    exact ⟨rfl, rfl⟩
  have e7 : Real.cos (7 * Real.pi / 4) = r ∧ Real.sin (7 * Real.pi / 4) = -r := by
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, e1.1, e1.2]
    exact ⟨rfl, rfl⟩
  filter_upwards [hcol' r r hr0.ne' hr0.ne', hcol' (-r) (-r) (neg_ne_zero.2 hr0.ne')
    (neg_ne_zero.2 hr0.ne'), hcol' (-r) r (neg_ne_zero.2 hr0.ne') hr0.ne',
    hcol' r (-r) hr0.ne' (neg_ne_zero.2 hr0.ne')] with ε a1 a5 a3 a7
  simp only [hring, e1.1, e1.2, e5.1, e5.2, e3.1, e3.2, e7.1, e7.2]
  exact ⟨a1.1 (mul_pos hr0 hr0), a5.1 (by nlinarith), a3.2 (by nlinarith), a7.2 (by nlinarith)⟩

/-- **The frame along a component of the edge.**  The fields point into the two surfaces; the
short push-off at `π / 4` goes into one colour and the one at `5π / 4` into the other. -/
theorem IsCrossedPair.exists_edge_frame (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) (i : Fin n) :
    ∃ u v ν ν', IsSideFrame F L.carrier (L i) u v ν ∧ IsSideFrame S L.carrier (L i) v u ν' ∧
      (∀ t, (∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 (L i t) ∧
          HasStrictFDerivAt f D (L i t) ∧ (∀ q ∈ U ∩ F, 0 ≤ f q) ∧
          (∀ q ∈ U ∩ range (L i), f q = 0) ∧ 0 < D (u t)) ∧
        ∃ (f : E3 → ℝ) (D : E3 →L[ℝ] ℝ) (U : Set E3), U ∈ 𝓝 (L i t) ∧
          HasStrictFDerivAt f D (L i t) ∧ (∀ q ∈ U ∩ S, 0 ≤ f q) ∧
          (∀ q ∈ U ∩ range (L i), f q = 0) ∧ 0 < D (v t)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (ringPush (L i) u v ε (Real.pi / 4) 0 ∈ C ∧
          ringPush (L i) u v ε (5 * Real.pi / 4) 0 ∈ B) ∨
        (ringPush (L i) u v ε (Real.pi / 4) 0 ∈ B ∧
          ringPush (L i) u v ε (5 * Real.pi / 4) 0 ∈ C) := by
  have hd := link_contDiff L i
  have hL' : ∀ t, L i t ∈ L.carrier := fun t => mem_iUnion.2 ⟨i, mem_range_self t⟩
  have hmem : ∀ t, L i t ∈ F ∩ S := fun t => h.inter_eq.symm.subset (.inl (hL' t))
  have hchart : ∀ t, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, L i t ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} ∧
      φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} := fun t =>
    h.exists_chart_edge _ (hL' t)
  obtain ⟨ν, ν', u₀, v₀, hν, hν', hu, hv, hi, hind, σ, σ', hσ, hσ', hs⟩ :=
    exists_normalPair h hd (L.periodic i) (link_deriv_ne_zero L i) hmem fun t => by
      obtain ⟨φ, hφ, hps, hF, hS, -⟩ := hchart t
      exact ⟨φ, hφ, hps, fun q hq => (hF.subset (mem_image_of_mem φ hq)).2.1,
        fun q hq => (hS.subset (mem_image_of_mem φ hq)).2.1⟩
  -- pointing inwards does not change along the component
  have inward : ∀ {G H : Set E3} (hGH : IsCrossedPair L c G H) {μ μ' w : ℝ → E3},
      (∀ t, L i t ∈ G ∩ H) → IsTransferLinkingNumber.IsNormalAlong G (L i) μ →
      IsTransferLinkingNumber.IsNormalAlong H (L i) μ' → Continuous w →
      (∀ t, ⟪μ t, w t⟫ = 0 ∧ ⟪μ' t, w t⟫ ≠ 0) →
      ∃ a : ℝ, a ≠ 0 ∧ ∀ t, ∀ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, L i t ∈ φ.source →
        φ '' (φ.source ∩ G) = φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} →
        φ '' (φ.source ∩ H) = φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} →
        φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} →
          0 < fderiv ℝ φ (L i t) (a • w t) 1 := by
    intro G H hGH μ μ' w hGmem hμ hμ' hw hiw
    set P : Set ℝ := {t | w t ∈ posTangentConeAt G (L i t)} with hP
    have hiff : ∀ t, ∀ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, L i t ∈ φ.source →
        φ '' (φ.source ∩ G) = φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} →
        φ '' (φ.source ∩ H) = φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} →
        φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} →
        (t ∈ P ↔ 0 < fderiv ℝ φ (L i t) (w t) 1) ∧ fderiv ℝ φ (L i t) (w t) 1 ≠ 0 := by
      intro t φ hφ hps hG hH hLφ
      obtain ⟨k, -, hkD⟩ := exists_coord_eq_inner_of_surface hGH.isSurfaceAt_left
        hGH.isSurfaceWithEdgeAt_left hφ hps (fun q hq => (hG.subset (mem_image_of_mem φ hq)).2.1)
        (hGmem t).1 (hμ.2 t).1 (hμ.2 t).2
      obtain ⟨k', hk', hkD'⟩ := exists_coord_eq_inner_of_surface hGH.isSurfaceAt_right
        hGH.swap.isSurfaceWithEdgeAt_left hφ hps
        (fun q hq => (hH.subset (mem_image_of_mem φ hq)).2.1)
        (hGmem t).2 (hμ'.2 t).1 (hμ'.2 t).2
      have hne : fderiv ℝ φ (L i t) (w t) 1 ≠ 0 := by
        rw [hkD']; exact mul_ne_zero hk' (hiw t).2
      refine ⟨?_, hne⟩
      rw [hP, mem_ofPred_eq, mem_posTangentConeAt_iff_of_edgeChart hφ hG hps (hGmem t).1
        (hLφ.subset (mem_image_of_mem φ ⟨hps, hL' t⟩)).2.2, hkD, (hiw t).1, mul_zero]
      exact ⟨fun hh => hh.2.lt_of_ne hne.symm, fun hh => ⟨rfl, hh.le⟩⟩
    have hloc : IsLocallyConstant fun t => t ∈ P := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
      obtain ⟨φ, hφ, hps, hG, hH, hLφ⟩ := hGH.exists_chart_edge _ (hL' t₀)
      have hsrc : ∀ᶠ t in 𝓝 t₀, L i t ∈ φ.source :=
        hd.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hps)
      have hcont : ContinuousAt (fun t => fderiv ℝ φ (L i t) (w t) 1) t₀ := by
        have h1 : ContinuousAt (fun t => fderiv ℝ φ (L i t)) t₀ :=
          ((continuousOn_fderiv_chart hφ).continuousAt (φ.open_source.mem_nhds hps)).comp
            hd.continuous.continuousAt
        exact (PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp
          (h1.clm_apply hw.continuousAt)
      obtain ⟨h0, hne⟩ := hiff t₀ φ hφ hps hG hH hLφ
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · filter_upwards [hsrc, hcont.eventually (gt_mem_nhds hlt)] with t ht hlt'
        rw [(hiff t φ hφ ht hG hH hLφ).1, h0]
        exact propext ⟨fun hh => absurd hh hlt'.le.not_gt, fun hh => absurd hh hlt.le.not_gt⟩
      · filter_upwards [hsrc, hcont.eventually (lt_mem_nhds hgt)] with t ht hgt'
        rw [(hiff t φ hφ ht hG hH hLφ).1, h0]
        exact propext ⟨fun _ => hgt, fun _ => hgt'⟩
    by_cases hP0 : (0 : ℝ) ∈ P
    · refine ⟨1, one_ne_zero, fun t φ hφ hps hG hH hLφ => ?_⟩
      rw [one_smul]
      refine (hiff t φ hφ hps hG hH hLφ).1.1 ?_
      exact (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ t)) ▸ hP0
    · refine ⟨-1, by norm_num, fun t φ hφ hps hG hH hLφ => ?_⟩
      obtain ⟨h1, h2⟩ := hiff t φ hφ hps hG hH hLφ
      rw [neg_one_smul, map_neg, PiLp.neg_apply, neg_pos]
      refine (lt_or_gt_of_ne h2).resolve_right fun hpos => hP0 ?_
      exact (hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)) ▸
        h1.2 hpos
  obtain ⟨a, ha, hain⟩ := inward h hmem hν hν' hu.continuous fun t => ⟨(hi t).1, (hi t).2.2.2⟩
  obtain ⟨b, hb, hbin⟩ := inward h.swap (fun t => ⟨(hmem t).2, (hmem t).1⟩) hν' hν hv.continuous
    fun t => ⟨(hi t).2.2.1, (hi t).2.1⟩
  -- the coordinates of the fields in a chart
  have hab : ∀ t φ, φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3 → L i t ∈ φ.source →
      φ '' (φ.source ∩ F) = φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} →
      φ '' (φ.source ∩ S) = φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} →
      φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0} →
      fderiv ℝ φ (L i t) (a • u₀ t) 0 = 0 ∧ 0 < fderiv ℝ φ (L i t) (a • u₀ t) 1 ∧
        fderiv ℝ φ (L i t) (b • v₀ t) 1 = 0 ∧ 0 < fderiv ℝ φ (L i t) (b • v₀ t) 0 := by
    intro t φ hφ hps hF hS hLφ
    obtain ⟨k, -, hkD⟩ := exists_coord_eq_inner_of_surface h.isSurfaceAt_left
      h.isSurfaceWithEdgeAt_left hφ hps (fun q hq => (hF.subset (mem_image_of_mem φ hq)).2.1)
      (hmem t).1 (hν.2 t).1 (hν.2 t).2
    obtain ⟨k', -, hkD'⟩ := exists_coord_eq_inner_of_surface h.isSurfaceAt_right
      h.swap.isSurfaceWithEdgeAt_left hφ hps
      (fun q hq => (hS.subset (mem_image_of_mem φ hq)).2.1)
      (hmem t).2 (hν'.2 t).1 (hν'.2 t).2
    refine ⟨by rw [hkD, real_inner_smul_right, (hi t).1, mul_zero, mul_zero],
      hain t φ hφ hps hF hS hLφ,
      by rw [hkD', real_inner_smul_right, (hi t).2.2.1, mul_zero, mul_zero], ?_⟩
    let R : E3 ≃L[ℝ] E3 :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv
    have hR : ∀ (y : E3) (k : Fin 3), R y k = y (Equiv.swap (0 : Fin 3) 1 k) := fun y k => by
      simp [R, Equiv.symm_swap]
    have himg : ∀ q : E3 → Prop, R '' {y | q y} = {y | q (R y)} := fun q => by
      have hRR : ∀ y, R (R y) = y := fun y => by ext k; rw [hR, hR, Equiv.swap_apply_self]
      ext y
      exact ⟨fun ⟨z, hz, e⟩ => e ▸ (by rwa [mem_ofPred_eq, hRR]), fun hy => ⟨R y, hy, hRR y⟩⟩
    have hψ := Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ R
    have key := hbin t _ hψ (by simpa using hps)
      (by rw [Manifold.trans_continuousLinearEquiv_image φ R S hS,
          himg fun y => y 1 = 0 ∧ 0 ≤ y 0]; simp [hR])
      (by rw [Manifold.trans_continuousLinearEquiv_image φ R F hF,
          himg fun y => y 0 = 0 ∧ 0 ≤ y 1]; simp [hR])
      (by rw [Manifold.trans_continuousLinearEquiv_image φ R L.carrier hLφ,
          himg fun y => y 0 = 0 ∧ y 1 = 0]; simp [hR, and_comm])
    have hdR : fderiv ℝ (φ.trans R.toHomeomorph.toOpenPartialHomeomorph) (L i t) =
        (R : E3 →L[ℝ] E3).comp (fderiv ℝ φ (L i t)) :=
      (R.hasFDerivAt.comp (L i t) (differentiableAt_chart hφ hps).hasFDerivAt).fderiv
    rw [hdR, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hR] at key
    simpa using key
  obtain ⟨φ, hφ, r, -, hps, -, hp0, -, hF, hS, hLφ, hcolour⟩ :=
    h.exists_edge_form hcol (hL' 0) univ_mem
  have hab0 := hab 0 φ hφ hps hF hS hLφ
  have hσ1 : ∀ {w : ℝ → E3} {τ e : ℝ} {G : Fin 3}, (τ = 1 ∨ τ = -1) →
      w (0 + 2 * Real.pi) = τ • w 0 → 0 < fderiv ℝ φ (L i 0) (e • w 0) G →
      0 < fderiv ℝ φ (L i (0 + 2 * Real.pi)) (e • w (0 + 2 * Real.pi)) G → τ = 1 := by
    intro w τ e G hτ hw h0 h1
    rcases hτ with rfl | rfl
    · rfl
    · rw [L.periodic i 0, hw, neg_one_smul, smul_neg, map_neg, PiLp.neg_apply] at h1
      linarith
  have hab1 := hab (0 + 2 * Real.pi) φ hφ (by rwa [L.periodic i 0]) hF hS hLφ
  obtain rfl := hσ1 hσ (hs 0).1 hab0.2.1 hab1.2.1
  obtain rfl := hσ1 hσ' (hs 0).2 hab0.2.2.2 hab1.2.2.2
  obtain ⟨hsF, hsS⟩ := isSideFrame_pair h hd (L.periodic i)
    (fun s t he => (L.injective he).2) hmem hν hν' hu hv hi hind ha hb (.inl rfl) hs
  refine ⟨_, _, _, _, hsF, hsS, fun t => ?_, ?_⟩
  · obtain ⟨ψ, hψ, hpt, hψF, hψS, hψL⟩ := hchart t
    have hz : ∀ q ∈ ψ.source ∩ range (L i), ψ q 0 = 0 ∧ ψ q 1 = 0 := by
      rintro q ⟨hq, s, rfl⟩
      exact (hψL.subset (mem_image_of_mem ψ ⟨hq, hL' s⟩)).2
    obtain ⟨-, h2, -, h4⟩ := hab t ψ hψ hpt hψF hψS hψL
    have hder : ∀ k : Fin 3, HasStrictFDerivAt (fun q => ψ q k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ ψ (L i t))) (L i t) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasStrictFDerivAt.comp (L i t)
        ((contMDiffAt_iff_contDiffAt.1
          (contMDiffAt_of_mem_maximalAtlas hψ hpt)).hasStrictFDerivAt (by simp))
    exact ⟨⟨fun q => ψ q 1, _, ψ.source, ψ.open_source.mem_nhds hpt, hder 1,
        fun q hq => (hψF.subset (mem_image_of_mem ψ hq)).2.2, fun q hq => (hz q hq).2, h2⟩,
      fun q => ψ q 0, _, ψ.source, ψ.open_source.mem_nhds hpt, hder 0,
        fun q hq => (hψS.subset (mem_image_of_mem ψ hq)).2.2, fun q hq => (hz q hq).1, h4⟩
  obtain ⟨g1, g2, g3, g4⟩ := hab0
  set p := L i 0
  have hD : ∀ θ, fderiv ℝ φ p (Real.cos θ • (a • u₀) 0 + Real.sin θ • (b • v₀) 0) 0 =
      Real.sin θ * fderiv ℝ φ p (b • v₀ 0) 0 ∧
      fderiv ℝ φ p (Real.cos θ • (a • u₀) 0 + Real.sin θ • (b • v₀) 0) 1 =
        Real.cos θ * fderiv ℝ φ p (a • u₀ 0) 1 := fun θ => by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul] at g1 g3
    simp only [Pi.smul_apply, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      g1, g3, mul_zero, add_zero, zero_add, and_self]
  have hsqrt : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hq0 : φ p 0 = 0 := by rw [hp0]; rfl
  have hq1 : φ p 1 = 0 := by rw [hp0]; rfl
  have f1 := (eventually_chart_coord_pos (N := Real.cos (Real.pi / 4) • (a • u₀) 0 +
    Real.sin (Real.pi / 4) • (b • v₀) 0) hφ hps hq0).1
  have f2 := (eventually_chart_coord_pos (N := Real.cos (Real.pi / 4) • (a • u₀) 0 +
    Real.sin (Real.pi / 4) • (b • v₀) 0) hφ hps hq1).1
  have f3 := (eventually_chart_coord_pos (N := Real.cos (5 * Real.pi / 4) • (a • u₀) 0 +
    Real.sin (5 * Real.pi / 4) • (b • v₀) 0) hφ hps hq0).2
  rw [(hD _).1, Real.sin_pi_div_four] at f1
  rw [(hD _).2, Real.cos_pi_div_four] at f2
  rw [(hD _).1, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_four] at f3
  filter_upwards [f1 (mul_pos hsqrt g4), f2 (mul_pos hsqrt g2),
    f3 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hsqrt) g4)] with ε e1 e2 e3
  have er : ∀ θ, ringPush (L i) (a • u₀) (b • v₀) ε θ 0 =
      p + ε • (Real.cos θ • (a • u₀) 0 + Real.sin θ • (b • v₀) 0) := fun θ => by
    simp [ringPush, p]
  simp only [er, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four] at e1 e2 e3 ⊢
  rcases hcolour with ⟨hC, hB⟩ | ⟨hB, hC⟩
  · exact .inl ⟨(mem_iff_of_image_eq hC e1.1).2 ⟨e1.2, e2.2⟩,
      (mem_iff_of_image_eq hB e3.1).2 (.inl e3.2)⟩
  · exact .inr ⟨(mem_iff_of_image_eq hB e1.1).2 ⟨e1.2, e2.2⟩,
      (mem_iff_of_image_eq hC e3.1).2 (.inl e3.2)⟩

end Knot.GordonLitherland
