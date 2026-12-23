/-
The arcs of a band sum of two closed curves.
-/
import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The arcs of a band sum

Let `K₁` and `K₂` be disjoint simple closed curves in a Hausdorff space, let `b` embed the unit
square with the edge `{0} × [0, 1]` on `K₁` and the edge `{1} × [0, 1]` on `K₂`, and let `K` be a
simple closed curve in the union of `K₁`, `K₂` and the square that contains `K₁` and `K₂` except
for these two edges without their end points.  If `K` runs along `K₁` and along `K₂` in their
directions, then `K` is composed cyclically of four arcs: the arc of `K₁` outside the edge, an arc
in the square, the arc of `K₂` outside the edge, and an arc in the square
(`Kirby.exists_arcs_of_bandSum`).

The direction of a curve along another one is expressed without derivatives: whenever `K ∘ μ` is
`K₁ ∘ ν` on `[0, 1]` with `ν` strictly increasing, `μ 0 ≤ μ 1`.  For differentiable curves with
`K₁' ≠ 0` this follows from the condition that at common points the velocity of `K` is a positive
multiple of that of `K₁` (`Kirby.le_of_comp_eq_of_deriv_eq_smul`).

Nothing here depends on the definitions of bands and band sums, so that the results can be used
to test them.
-/

open scoped Manifold
open Set

namespace Kirby

/-- A real number strictly between `0` and `2π` is not an integer multiple of `2π`. -/
theorem ne_int_mul_two_pi_of_pos {x : ℝ} (h1 : 0 < x) (h2 : x < 2 * Real.pi) (k : ℤ) :
    x ≠ k * (2 * Real.pi) := by
  intro h
  have hπ := Real.two_pi_pos
  have h3 : (0 : ℝ) < k := by
    by_contra hk
    push Not at hk
    nlinarith
  have h4 : (k : ℝ) < 1 := by
    by_contra hk
    push Not at hk
    nlinarith
  have h5 : (0 : ℤ) < k := by exact_mod_cast h3
  have h6 : k < 1 := by exact_mod_cast h4
  omega

/-- A real number strictly between `-2π` and `0` is not an integer multiple of `2π`. -/
theorem ne_int_mul_two_pi_of_neg {x : ℝ} (h1 : -(2 * Real.pi) < x) (h2 : x < 0) (k : ℤ) :
    x ≠ k * (2 * Real.pi) := by
  intro h
  refine ne_int_mul_two_pi_of_pos (x := -x) (by linarith) (by linarith) (-k) ?_
  rw [h]
  push_cast
  ring

/-- **Direction from velocities.** Let `K` and `K₁` be differentiable curves in a normed space,
the velocity of `K₁` vanishing nowhere, such that at every common point `K s = K₁ t` the velocity
of `K` is a positive multiple of the velocity of `K₁`.  If `K ∘ μ = K₁ ∘ ν` on `[0, 1]` for
continuous functions `μ`, `ν` with `ν` strictly increasing, then `μ 0 ≤ μ 1`. -/
theorem le_of_comp_eq_of_deriv_eq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K K₁ : ℝ → F} (hK : Differentiable ℝ K) (hK₁ : Differentiable ℝ K₁)
    (hK₁' : ∀ t, deriv K₁ t ≠ 0)
    (hco : ∀ s t, K s = K₁ t → ∃ c : ℝ, 0 < c ∧ deriv K s = c • deriv K₁ t) {μ ν : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) (hν : ContinuousOn ν (Icc 0 1))
    (hνm : StrictMonoOn ν (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν t)) :
    μ 0 ≤ μ 1 := by
  by_contra hlt
  push Not at hlt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a point where `μ` is largest; it is not the end point `1`
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hμ
  have ht₀1 : t₀ < 1 := by
    rcases eq_or_lt_of_le ht₀.2 with rfl | hlt'
    · exact absurd (hmax h0) (not_le.2 hlt)
    · exact hlt'
  -- a functional that is positive on the common direction
  obtain ⟨c, hc, hcd⟩ := hco _ _ (h t₀ ht₀)
  have hv : ‖deriv K₁ (ν t₀)‖ ≠ 0 := norm_ne_zero_iff.2 (hK₁' _)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv K₁ (ν t₀)) hv
  have hℓpos : 0 < ℓ (deriv K₁ (ν t₀)) := by
    rw [hℓ]
    exact_mod_cast lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  have hd₁ : HasDerivAt (fun s => ℓ (K₁ s)) (ℓ (deriv K₁ (ν t₀))) (ν t₀) :=
    ℓ.hasFDerivAt.comp_hasDerivAt _ (hK₁ _).hasDerivAt
  have hd : HasDerivAt (fun s => ℓ (K s)) (c * ℓ (deriv K₁ (ν t₀))) (μ t₀) := by
    have := ℓ.hasFDerivAt.comp_hasDerivAt _ (hK (μ t₀)).hasDerivAt
    rw [hcd, map_smul, smul_eq_mul] at this
    exact this
  have e₁ : ∀ᶠ s in nhds (ν t₀), s ≠ ν t₀ → 0 < slope (fun s => ℓ (K₁ s)) (ν t₀) s :=
    eventually_nhdsWithin_iff.1 ((hasDerivAt_iff_tendsto_slope.1 hd₁).eventually
      (lt_mem_nhds hℓpos))
  have e₂ : ∀ᶠ s in nhds (μ t₀), s ≠ μ t₀ → 0 < slope (fun s => ℓ (K s)) (μ t₀) s :=
    eventually_nhdsWithin_iff.1 ((hasDerivAt_iff_tendsto_slope.1 hd).eventually
      (lt_mem_nhds (mul_pos hc hℓpos)))
  have e₃ := ((hν t₀ ht₀).eventually e₁).and ((hμ t₀ ht₀).eventually e₂)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 e₃
  -- a parameter slightly to the right of `t₀`
  set t := min (t₀ + ε / 2) 1 with ht
  have htt₀ : t₀ < t := lt_min (by linarith) ht₀1
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans htt₀.le, min_le_right _ _⟩
  have htb : t ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    have := min_le_left (t₀ + ε / 2) 1
    linarith
  obtain ⟨p₁, p₂⟩ := hball ⟨htb, htI⟩
  have hνt : ν t₀ < ν t := hνm ht₀ htI htt₀
  have q₁ := p₁ hνt.ne'
  rw [slope_def_field] at q₁
  have q₁' : 0 < ℓ (K₁ (ν t)) - ℓ (K₁ (ν t₀)) := by
    by_contra hle
    push Not at hle
    exact absurd q₁ (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hle (by linarith)))
  rw [← h t htI, ← h t₀ ht₀] at q₁'
  have hne : μ t ≠ μ t₀ := fun heq => by
    rw [heq] at q₁'
    linarith
  have q₂ := p₂ hne
  rw [slope_def_field] at q₂
  have hgt : μ t₀ < μ t := by
    by_contra hle
    push Not at hle
    exact absurd q₂ (not_lt.2 (div_nonpos_of_nonneg_of_nonpos q₁'.le (by linarith)))
  exact absurd (hmax htI) (not_le.2 hgt)

/-- The velocity of the image of a curve in a manifold under a map to a normed space is the
differential of the map applied to the velocity of the curve. -/
theorem deriv_comp_eq_mfderiv_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M' → V} {γ : ℝ → M'} {t : ℝ}
    (hf : MDifferentiableAt I' 𝓘(ℝ, V) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ t) :
    deriv (fun t => f (γ t)) t =
      mfderiv I' 𝓘(ℝ, V) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I' γ t (1 : ℝ)) := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (f ∘ γ) t =
      (mfderiv I' 𝓘(ℝ, V) f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I' γ t) := mfderiv_comp t hf hγ
  rw [mfderiv_eq_fderiv] at h1
  exact congrArg (fun φ => φ (1 : ℝ)) h1

/-- **Direction from velocities, in a manifold.** Let `f` be a differentiable injective map from
a manifold to a normed space with injective differential, and let `K` and `K₁` be differentiable
curves in the manifold, the velocity of `K₁` vanishing nowhere, such that at every common point
`K s = K₁ t` the velocity of `K` is a positive multiple of the velocity of `K₁`.  If
`K ∘ μ = K₁ ∘ ν` on `[0, 1]` for continuous functions `μ`, `ν` with `ν` strictly increasing, then
`μ 0 ≤ μ 1`. -/
theorem le_of_comp_eq_of_mfderiv_eq_smul {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M' → V} (hf : ∀ x, MDifferentiableAt I' 𝓘(ℝ, V) f x)
    (hfi : Function.Injective f) (hfd : ∀ x, Function.Injective (mfderiv I' 𝓘(ℝ, V) f x))
    {K K₁ : ℝ → M'}
    (hK : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I' K t) (hK₁ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I' K₁ t)
    (hK₁' : ∀ t, mfderiv 𝓘(ℝ, ℝ) I' K₁ t (1 : ℝ) ≠ 0)
    (hco : ∀ s t, K s = K₁ t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) I' K s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) I' K₁ t (1 : ℝ))
    {μ ν : ℝ → ℝ} (hμ : ContinuousOn μ (Icc 0 1)) (hν : ContinuousOn ν (Icc 0 1))
    (hνm : StrictMonoOn ν (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν t)) :
    μ 0 ≤ μ 1 := by
  have hd : ∀ (γ : ℝ → M'), (∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I' γ t) →
      ∀ t, HasDerivAt (fun t => f (γ t))
        (mfderiv I' 𝓘(ℝ, V) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I' γ t (1 : ℝ))) t := by
    intro γ hγ t
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (f ∘ γ) t := (hf (γ t)).comp t (hγ t)
    have h2 : DifferentiableAt ℝ (fun t => f (γ t)) t := mdifferentiableAt_iff_differentiableAt.1 h1
    rw [← deriv_comp_eq_mfderiv_apply (hf (γ t)) (hγ t)]
    exact h2.hasDerivAt
  refine le_of_comp_eq_of_deriv_eq_smul (K := fun t => f (K t)) (K₁ := fun t => f (K₁ t))
    (fun t => (hd K hK t).differentiableAt) (fun t => (hd K₁ hK₁ t).differentiableAt)
    (fun t => ?_) (fun s t hst => ?_) hμ hν hνm fun t ht => congrArg f (h t ht)
  · rw [(hd K₁ hK₁ t).deriv]
    exact fun h0 => hK₁' t (hfd _ (h0.trans (map_zero _).symm))
  · have hst' : K s = K₁ t := hfi hst
    obtain ⟨c, hc, hcd⟩ := hco s t hst'
    have key : ∀ x y : M', x = y → ∀ w : E',
        mfderiv I' 𝓘(ℝ, V) f x w = mfderiv I' 𝓘(ℝ, V) f y w := by
      rintro x y rfl w
      rfl
    refine ⟨c, hc, ?_⟩
    rw [(hd K hK s).deriv, (hd K₁ hK₁ t).deriv, hcd]
    exact ((mfderiv I' 𝓘(ℝ, V) f (K s)).map_smul c _).trans
      (congrArg (c • ·) (key _ _ hst' _))

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- **The two arcs cut out by an embedded arc of a simple closed curve.** Let `K` be a closed
curve of period `2π` that is injective modulo `2π`, and let `e` be continuous and injective on
`[0, 1]` with values on `K`.  Then there are parameters `s₁ < s₂ < s₁ + 2π` such that `K` runs
inside the arc `e [0, 1]` from `s₂` to `s₁ + 2π` and misses the open arc `e (0, 1)` from `s₁` to
`s₂`. -/
theorem exists_arc_of_injOn {K e : ℝ → E} (hK : Continuous K)
    (hKp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (he : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ range K) :
    ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ s₂ < s₁ + 2 * Real.pi ∧
      (∀ s ∈ Icc s₂ (s₁ + 2 * Real.pi), K s ∈ e '' Icc 0 1) ∧
      ∀ s ∈ Icc s₁ s₂, K s ∉ e '' Ioo 0 1 := by
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have hc : Continuous fun t : ℝ => e (projIcc 0 1 zero_le_one t) :=
    he.comp_continuous continuous_projIcc.subtype_val fun t => (projIcc 0 1 zero_le_one t).2
  obtain ⟨ν, hν, hνe⟩ := Knot.Link.exists_continuous_lift_of_range_subset hK hKp hKi hc (by
    rintro _ ⟨t, rfl⟩
    exact hmem _ (projIcc 0 1 zero_le_one t).2)
  have hνe' : ∀ t ∈ Icc (0 : ℝ) 1, e t = K (ν t) := fun t ht => by
    have := hνe t
    rwa [projIcc_of_mem zero_le_one ht] at this
  have hνi : InjOn ν (Icc 0 1) := fun t ht t' ht' h =>
    hei ht ht' (by rw [hνe' t ht, hνe' t' ht', h])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hne : ν 0 ≠ ν 1 := fun h => zero_ne_one (hνi h0 h1 h)
  have hivt : ∀ s ∈ Icc (min (ν 0) (ν 1)) (max (ν 0) (ν 1)), ∃ t ∈ Icc (0 : ℝ) 1, ν t = s := by
    intro s hs
    have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := ν) hν.continuousOn
    rw [uIcc_of_le zero_le_one] at this
    exact this hs
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, ν t ∈ Ioo (min (ν 0) (ν 1)) (max (ν 0) (ν 1)) := by
    intro t ht
    rcases hν.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hνi with hm | ha
    · have a1 := hm h0 (Ioo_subset_Icc_self ht) ht.1
      have a2 := hm (Ioo_subset_Icc_self ht) h1 ht.2
      rw [min_eq_left (a1.trans a2).le, max_eq_right (a1.trans a2).le]
      exact ⟨a1, a2⟩
    · have a1 := ha h0 (Ioo_subset_Icc_self ht) ht.1
      have a2 := ha (Ioo_subset_Icc_self ht) h1 ht.2
      rw [min_eq_right (a2.trans a1).le, max_eq_left (a2.trans a1).le]
      exact ⟨a2, a1⟩
  set a := min (ν 0) (ν 1) with ha
  set a' := max (ν 0) (ν 1) with ha'
  have haa' : a < a' := min_lt_max.2 hne
  have hlt : a' < a + 2 * Real.pi := by
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, hνt⟩ := hivt (a + 2 * Real.pi) ⟨by linarith, hge⟩
    obtain ⟨t₀, ht₀, hνt₀⟩ : ∃ t₀ ∈ Icc (0 : ℝ) 1, ν t₀ = a := by
      rcases min_choice (ν 0) (ν 1) with h | h
      · exact ⟨0, h0, h.symm⟩
      · exact ⟨1, h1, h.symm⟩
    have h2 : e t = e t₀ := by rw [hνe' t ht, hνe' t₀ ht₀, hνt, hνt₀, hKp a]
    have h3 := hei ht ht₀ h2
    rw [h3, hνt₀] at hνt
    linarith
  refine ⟨a', a + 2 * Real.pi, hlt, by linarith, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, hνt⟩ := hivt (s - 2 * Real.pi) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨t, ht, ?_⟩
    rw [hνe' t ht, hνt, hKp.sub_eq]
  · rintro ⟨t, ht, hts⟩
    rw [hνe' t (Ioo_subset_Icc_self ht)] at hts
    obtain ⟨k, hk⟩ := hKi _ _ hts
    have hνt := hint t ht
    exact ne_int_mul_two_pi_of_neg (by linarith [hνt.1, hs.2]) (by linarith [hνt.2, hs.1]) k hk

/-- **A curve that contains an arc of another curve runs along it.** Let `K` and `K₁` be closed
curves of period `2π` that are injective modulo `2π`, and suppose that `K` contains the arc of
`K₁` from `s₁` to `s₂`, where `s₁ < s₂ < s₁ + 2π`, and runs along `K₁` in its direction: whenever
`K ∘ μ = K₁ ∘ ν` on `[0, 1]` with `ν` strictly increasing, `μ 0 ≤ μ 1`.  Then there is a continuous
function `μ`, strictly increasing on `[0, 1]` with `μ 1 < μ 0 + 2π`, such that `K (μ t)` is the
point of `K₁` at `s₁ + t (s₂ - s₁)` for `t` in `[0, 1]`. -/
theorem exists_strictMonoOn_lift_arc {K K₁ : ℝ → E} (hK : Continuous K)
    (hKp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hK₁ : Continuous K₁)
    (hK₁i : ∀ s t, K₁ s = K₁ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) {s₁ s₂ : ℝ}
    (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 2 * Real.pi) (hsub : ∀ s ∈ Icc s₁ s₂, K₁ s ∈ range K)
    (hdir : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν t)) → μ 0 ≤ μ 1) :
    ∃ μ : ℝ → ℝ, Continuous μ ∧ StrictMonoOn μ (Icc 0 1) ∧ μ 1 < μ 0 + 2 * Real.pi ∧
      ∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (s₁ + t * (s₂ - s₁)) := by
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hνmem : ∀ t ∈ Icc (0 : ℝ) 1, s₁ + t * (s₂ - s₁) ∈ Icc s₁ s₂ := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hc : Continuous fun t : ℝ => K₁ (s₁ + (projIcc 0 1 zero_le_one t : ℝ) * (s₂ - s₁)) :=
    hK₁.comp (continuous_const.add (continuous_projIcc.subtype_val.mul continuous_const))
  obtain ⟨μ, hμ, hμe⟩ := Knot.Link.exists_continuous_lift_of_range_subset hK hKp hKi hc (by
    rintro _ ⟨t, rfl⟩
    exact hsub _ (hνmem _ (projIcc 0 1 zero_le_one t).2))
  have hμe' : ∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (s₁ + t * (s₂ - s₁)) := fun t ht => by
    have := hμe t
    rw [projIcc_of_mem zero_le_one ht] at this
    exact this.symm
  have hei : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      K₁ (s₁ + t * (s₂ - s₁)) = K₁ (s₁ + t' * (s₂ - s₁)) → t = t' := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := hK₁i _ _ h
    have hd : s₁ + t * (s₂ - s₁) - (s₁ + t' * (s₂ - s₁)) = (t - t') * (s₂ - s₁) := by ring
    rw [hd] at hk
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [ht.1, ht.2, ht'.1, ht'.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
        nlinarith [ht.1, ht.2, ht'.1, ht'.2]
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hk
    rcases hk with hk | hk
    · linarith
    · linarith
  have hμi : InjOn μ (Icc 0 1) := fun t ht t' ht' h =>
    hei t ht t' ht' (by rw [← hμe' t ht, ← hμe' t' ht', h])
  have hle : μ 0 ≤ μ 1 := hdir μ (fun t => s₁ + t * (s₂ - s₁)) hμ.continuousOn
    (by fun_prop) (fun t _ t' _ htt' => by nlinarith) hμe'
  have hmono : StrictMonoOn μ (Icc 0 1) := by
    rcases hμ.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hμi with hm | ha
    · exact hm
    · exact absurd (ha h0 h1 zero_lt_one) (not_lt.2 hle)
  refine ⟨μ, hμ, hmono, ?_, hμe'⟩
  by_contra hge
  push Not at hge
  obtain ⟨t, ht, hμt⟩ := intermediate_value_Icc zero_le_one hμ.continuousOn
    (show μ 0 + 2 * Real.pi ∈ Icc (μ 0) (μ 1) from ⟨by linarith, hge⟩)
  have h2 : K₁ (s₁ + t * (s₂ - s₁)) = K₁ (s₁ + 0 * (s₂ - s₁)) := by
    rw [← hμe' t ht, ← hμe' 0 h0, hμt, hKp]
  have h3 := hei t ht 0 h0 h2
  rw [h3] at hμt
  linarith

/-- **The four arcs of a band sum.** Let `K`, `K₁`, `K₂` be closed curves of period `2π` in a
Hausdorff space that are injective modulo `2π`, with `K₁` and `K₂` disjoint, and let `b` be
continuous and injective on the unit square `Q`, with the edge `{0} × [0, 1]` on `K₁` and the edge
`{1} × [0, 1]` on `K₂`.  Suppose that `K` lies in the union of `K₁`, `K₂` and `b Q`, that it
contains `K₁` and `K₂` except for the images of `{0} × (0, 1)` and `{1} × (0, 1)`, and that it
runs along `K₁` and `K₂` in their directions.  Then there are parameters
`θ₁ < θ₂ < θ₃ < θ₄ < θ₁ + 2π`, `s₁ < s₂ < s₁ + 2π` and `r₁ < r₂ < r₁ + 2π` such that

* `K` runs from `θ₁` to `θ₂` along `K₁` from `s₁` to `s₂` (that is, `K ∘ μ₁ = K₁ ∘ ν₁` on `[0, 1]`
  for continuous functions `μ₁` from `θ₁` to `θ₂` and `ν₁` from `s₁` to `s₂`),
* `K` runs in `b Q` from `θ₂` to `θ₃`,
* `K` runs from `θ₃` to `θ₄` along `K₂` from `r₁` to `r₂`,
* `K` runs in `b Q` from `θ₄` to `θ₁ + 2π`,

while `K₁` runs in `b Q` from `s₂` to `s₁ + 2π`, and `K₂` from `r₂` to `r₁ + 2π`. -/
theorem exists_arcs_of_bandSum {K K₁ K₂ : ℝ → E} {b : ℝ × ℝ → E} (hK : Continuous K)
    (hKp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hK₁ : Continuous K₁)
    (hK₁p : Function.Periodic K₁ (2 * Real.pi))
    (hK₁i : ∀ s t, K₁ s = K₁ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hK₂ : Continuous K₂)
    (hK₂p : Function.Periodic K₂ (2 * Real.pi))
    (hK₂i : ∀ s t, K₂ s = K₂ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hb : ContinuousOn b (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range K₁)
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range K₂) (hdisj : Disjoint (range K₁) (range K₂))
    (hsub : range K ⊆ range K₁ ∪ b '' Icc 0 1 ∪ range K₂)
    (h₁ : range K₁ \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range K)
    (h₂ : range K₂ \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range K)
    (hd₁ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν t)) → μ 0 ≤ μ 1)
    (hd₂ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₂ (ν t)) → μ 0 ≤ μ 1) :
    ∃ (θ₁ θ₂ θ₃ θ₄ s₁ s₂ r₁ r₂ : ℝ) (μ₁ ν₁ μ₂ ν₂ : ℝ → ℝ),
      (θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi) ∧
      (s₁ < s₂ ∧ s₂ < s₁ + 2 * Real.pi) ∧ (r₁ < r₂ ∧ r₂ < r₁ + 2 * Real.pi) ∧
      (ContinuousOn μ₁ (Icc 0 1) ∧ ContinuousOn ν₁ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, K (μ₁ t) = K₁ (ν₁ t)) ∧
        μ₁ 0 = θ₁ ∧ μ₁ 1 = θ₂ ∧ ν₁ 0 = s₁ ∧ ν₁ 1 = s₂) ∧
      (ContinuousOn μ₂ (Icc 0 1) ∧ ContinuousOn ν₂ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, K (μ₂ t) = K₂ (ν₂ t)) ∧
        μ₂ 0 = θ₃ ∧ μ₂ 1 = θ₄ ∧ ν₂ 0 = r₁ ∧ ν₂ 1 = r₂) ∧
      (∀ θ ∈ Icc θ₂ θ₃, K θ ∈ b '' Icc 0 1) ∧
      (∀ θ ∈ Icc θ₄ (θ₁ + 2 * Real.pi), K θ ∈ b '' Icc 0 1) ∧
      (∀ s ∈ Icc s₂ (s₁ + 2 * Real.pi), K₁ s ∈ b '' Icc 0 1) ∧
      ∀ r ∈ Icc r₂ (r₁ + 2 * Real.pi), K₂ r ∈ b '' Icc 0 1 := by
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two edges of the square
  have hQ : ∀ (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      ((x, t) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun x hx t ht =>
    ⟨Prod.mk_le_mk.2 ⟨hx.1, ht.1⟩, Prod.mk_le_mk.2 ⟨hx.2, ht.2⟩⟩
  have hedge : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t : ℝ => b (x, t)) (Icc 0 1) ∧
      InjOn (fun t : ℝ => b (x, t)) (Icc 0 1) ∧
      (fun t : ℝ => b (x, t)) '' Icc 0 1 ⊆ b '' Icc 0 1 ∧
      b '' {q | q.1 = x ∧ q.2 ∈ Ioo 0 1} = (fun t : ℝ => b (x, t)) '' Ioo 0 1 := by
    intro x hx
    refine ⟨hb.comp (by fun_prop) fun t ht => hQ x hx t ht, fun t ht t' ht' h => ?_, ?_, ?_⟩
    · exact (Prod.mk.inj (hbi (hQ x hx t ht) (hQ x hx t' ht') h)).2
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(x, t), hQ x hx t ht, rfl⟩
    · ext y
      constructor
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        exact ⟨q.2, hq2, by rw [← hq1]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(x, t), ⟨rfl, ht⟩, rfl⟩
  obtain ⟨he₁c, he₁i, he₁Q, he₁o⟩ := hedge 0 h0
  obtain ⟨he₂c, he₂i, he₂Q, he₂o⟩ := hedge 1 h1
  -- the arcs of `K₁` and `K₂` cut out by the edges
  obtain ⟨s₁, s₂, hs12, hs21, hsB, hsA⟩ := exists_arc_of_injOn hK₁ hK₁p hK₁i he₁c he₁i hb₁
  obtain ⟨r₁, r₂, hr12, hr21, hrB, hrA⟩ := exists_arc_of_injOn hK₂ hK₂p hK₂i he₂c he₂i hb₂
  -- the curve `K` along these arcs
  obtain ⟨μ₁, hμ₁, hμ₁m, hμ₁lt, hμ₁K⟩ := exists_strictMonoOn_lift_arc hK hKp hKi hK₁ hK₁i hs12
    hs21 (fun s hs => h₁ ⟨mem_range_self s, by rw [he₁o]; exact hsA s hs⟩) hd₁
  obtain ⟨μ₂', hμ₂', hμ₂'m, hμ₂'lt, hμ₂'K⟩ := exists_strictMonoOn_lift_arc hK hKp hKi hK₂ hK₂i
    hr12 hr21 (fun r hr => h₂ ⟨mem_range_self r, by rw [he₂o]; exact hrA r hr⟩) hd₂
  -- shift the second arc into the period that starts at `μ₁ 0`
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ (μ₂' 0) (μ₁ 0)
  rw [zsmul_eq_mul] at hk
  set μ₂ : ℝ → ℝ := fun t => μ₂' t - k * (2 * Real.pi) with hμ₂def
  have hμ₂ : Continuous μ₂ := hμ₂'.sub continuous_const
  have hμ₂m : StrictMonoOn μ₂ (Icc 0 1) := fun t ht t' ht' h => by
    have := hμ₂'m ht ht' h
    simp only [hμ₂def]
    linarith
  have hμ₂lt : μ₂ 1 < μ₂ 0 + 2 * Real.pi := by
    simp only [hμ₂def]
    linarith
  have hμ₂K : ∀ t ∈ Icc (0 : ℝ) 1, K (μ₂ t) = K₂ (r₁ + t * (r₂ - r₁)) := fun t ht => by
    rw [← hμ₂'K t ht]
    exact (hKp.int_mul k).sub_eq _
  set ν₁ : ℝ → ℝ := fun t => s₁ + t * (s₂ - s₁) with hν₁def
  set ν₂ : ℝ → ℝ := fun t => r₁ + t * (r₂ - r₁) with hν₂def
  have hν₁0 : ν₁ 0 = s₁ := by simp [hν₁def]
  have hν₁1 : ν₁ 1 = s₂ := by simp [hν₁def]
  have hν₂0 : ν₂ 0 = r₁ := by simp [hν₂def]
  have hν₂1 : ν₂ 1 = r₂ := by simp [hν₂def]
  have hμ₁01 : μ₁ 0 < μ₁ 1 := hμ₁m h0 h1 zero_lt_one
  have hμ₂01 : μ₂ 0 < μ₂ 1 := hμ₂m h0 h1 zero_lt_one
  have hμ₁mem : ∀ t ∈ Icc (0 : ℝ) 1, μ₁ t ∈ Icc (μ₁ 0) (μ₁ 1) := fun t ht =>
    ⟨hμ₁m.monotoneOn h0 ht ht.1, hμ₁m.monotoneOn ht h1 ht.2⟩
  have hμ₂mem : ∀ t ∈ Icc (0 : ℝ) 1, μ₂ t ∈ Icc (μ₂ 0) (μ₂ 1) := fun t ht =>
    ⟨hμ₂m.monotoneOn h0 ht ht.1, hμ₂m.monotoneOn ht h1 ht.2⟩
  have hK₁K₂ : ∀ s r, K₁ s ≠ K₂ r := fun s r h =>
    Set.disjoint_left.1 hdisj (mem_range_self s) (h ▸ mem_range_self r)
  -- the order of the four parameters
  have h23 : μ₁ 1 < μ₂ 0 := by
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, hμt⟩ := intermediate_value_Icc zero_le_one hμ₁.continuousOn
      (show μ₂ 0 ∈ Icc (μ₁ 0) (μ₁ 1) from ⟨hk.1, hge⟩)
    refine hK₁K₂ (ν₁ t) (ν₂ 0) ?_
    rw [← hμ₁K t ht, ← hμ₂K 0 h0, hμt]
  have h41 : μ₂ 1 < μ₁ 0 + 2 * Real.pi := by
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, hμt⟩ := intermediate_value_Icc zero_le_one hμ₂.continuousOn
      (show μ₁ 0 + 2 * Real.pi ∈ Icc (μ₂ 0) (μ₂ 1) from ⟨hk.2.le, hge⟩)
    refine hK₁K₂ (ν₁ 0) (ν₂ t) ?_
    rw [← hμ₁K 0 h0, ← hμ₂K t ht, hμt, hKp]
  -- a point of `K` away from the two arcs lies in the square
  have hgap : ∀ θ, (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, θ - μ₁ t ≠ j * (2 * Real.pi)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, θ - μ₂ t ≠ j * (2 * Real.pi)) → K θ ∈ b '' Icc 0 1 := by
    intro θ hθ₁ hθ₂
    have key : ∀ (K' : ℝ → E) (μ : ℝ → ℝ) (c d : ℝ) (e : ℝ → E), Function.Periodic K' (2 * Real.pi) →
        c < d → d < c + 2 * Real.pi → (∀ s ∈ Icc d (c + 2 * Real.pi), K' s ∈ e '' Icc 0 1) →
        e '' Icc 0 1 ⊆ b '' Icc 0 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K' (c + t * (d - c))) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, θ - μ t ≠ j * (2 * Real.pi)) →
        K θ ∈ range K' → K θ ∈ b '' Icc 0 1 := by
      rintro K' μ c d e hK'p hcd hdc hB heQ hμK hθ ⟨s, hs⟩
      obtain ⟨j, hj, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ s c
      rw [zsmul_eq_mul] at hj
      have hs' : K' (s - j * (2 * Real.pi)) = K θ := by
        rw [← hs]
        exact (hK'p.int_mul j).sub_eq _
      rcases le_or_gt (s - j * (2 * Real.pi)) d with hle | hgt
      · exfalso
        have hdc' : 0 < d - c := by linarith
        have ht : (s - j * (2 * Real.pi) - c) / (d - c) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hj.1]) hdc'.le, (div_le_one hdc').2 (by linarith)⟩
        have h2 := hμK _ ht
        have h3 : c + (s - j * (2 * Real.pi) - c) / (d - c) * (d - c) = s - j * (2 * Real.pi) := by
          field_simp
          ring
        rw [h3, hs'] at h2
        obtain ⟨i, hi⟩ := hKi _ _ h2
        refine hθ _ ht (-i) ?_
        push_cast
        linarith
      · rw [← hs']
        exact heQ (hB _ ⟨hgt.le, hj.2.le⟩)
    rcases hsub (mem_range_self θ) with (h | h) | h
    · exact key K₁ μ₁ s₁ s₂ _ hK₁p hs12 hs21 hsB he₁Q hμ₁K hθ₁ h
    · exact h
    · exact key K₂ μ₂ r₁ r₂ _ hK₂p hr12 hr21 hrB he₂Q hμ₂K hθ₂ h
  have hend₁ : K₁ s₂ ∈ b '' Icc 0 1 := he₁Q (hsB s₂ ⟨le_rfl, hs21.le⟩)
  have hend₁' : K₁ s₁ ∈ b '' Icc 0 1 := by
    rw [← hK₁p s₁]
    exact he₁Q (hsB _ ⟨hs21.le, le_rfl⟩)
  have hend₂ : K₂ r₂ ∈ b '' Icc 0 1 := he₂Q (hrB r₂ ⟨le_rfl, hr21.le⟩)
  have hend₂' : K₂ r₁ ∈ b '' Icc 0 1 := by
    rw [← hK₂p r₁]
    exact he₂Q (hrB _ ⟨hr21.le, le_rfl⟩)
  refine ⟨μ₁ 0, μ₁ 1, μ₂ 0, μ₂ 1, s₁, s₂, r₁, r₂, μ₁, ν₁, μ₂, ν₂, ⟨hμ₁01, h23, hμ₂01, h41⟩,
    ⟨hs12, hs21⟩, ⟨hr12, hr21⟩,
    ⟨hμ₁.continuousOn, by fun_prop, hμ₁K, rfl, rfl, hν₁0, hν₁1⟩,
    ⟨hμ₂.continuousOn, by fun_prop, hμ₂K, rfl, rfl, hν₂0, hν₂1⟩, fun θ hθ => ?_, fun θ hθ => ?_,
    fun s hs => he₁Q (hsB s hs), fun r hr => he₂Q (hrB r hr)⟩
  · rcases eq_or_lt_of_le hθ.1 with rfl | hlt
    · rw [hμ₁K 1 h1, show s₁ + 1 * (s₂ - s₁) = s₂ by ring]
      exact hend₁
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt'
    · rw [hμ₂K 0 h0, show r₁ + 0 * (r₂ - r₁) = r₁ by ring]
      exact hend₂'
    refine hgap θ (fun t ht j => ?_) (fun t ht j => ?_)
    · have := hμ₁mem t ht
      exact ne_int_mul_two_pi_of_pos (by linarith [this.2]) (by linarith [this.1, hk.2]) j
    · have := hμ₂mem t ht
      exact ne_int_mul_two_pi_of_neg (by linarith [this.2]) (by linarith [this.1]) j
  · rcases eq_or_lt_of_le hθ.1 with rfl | hlt
    · rw [hμ₂K 1 h1, show r₁ + 1 * (r₂ - r₁) = r₂ by ring]
      exact hend₂
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt'
    · rw [hKp, hμ₁K 0 h0, show s₁ + 0 * (s₂ - s₁) = s₁ by ring]
      exact hend₁'
    refine hgap θ (fun t ht j => ?_) (fun t ht j => ?_)
    · have := hμ₁mem t ht
      exact ne_int_mul_two_pi_of_pos (by linarith [this.2]) (by linarith [this.1]) j
    · have := hμ₂mem t ht
      exact ne_int_mul_two_pi_of_pos (by linarith [this.2]) (by linarith [this.1, hk.1]) j

end Kirby
