/-
The bands of the oriented smoothing of a crossing, with their local form.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.Fibred.SkeinPosition

/-!
# The bands of the oriented smoothing of a crossing

The bands of the smoothing are those of `Skein.exists_bands_of_smoothing`; each of them is run in
the direction of the old bands outside the ball, which is the direction of increasing `x + y` on
the two arcs of the smoothing, so one direction serves along a whole component.

## Main results

* `Skein.IsBandFamily.reparamSign`: components of a band family run backwards.
* `Skein.exists_bands_of_oriented_smoothing`: the bands of the oriented smoothing, and
  `Skein.exists_bands_of_oriented_smoothing_strips`,
  `Skein.exists_bands_of_oriented_smoothing_local`: the same with the local form of the bands, or
  of their cores.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere (zeroArcs crossBox)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The components of a band family may be run backwards. -/
theorem IsBandFamily.reparamSign {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    IsBandFamily I fun i p => b i (σ i * p.1, p.2) := by
  have hsq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have hper : ∀ i (k : ℤ) s t, b i (s + k, t) = b i (s, t) := fun i k s t =>
    apply_add_int_of_periodic (hb.2.1 i) k s t
  refine ⟨fun i => (hb.1 i).comp (contDiff_const.mul contDiff_fst |>.prodMk contDiff_snd).contMDiff,
    fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t ht => hb.2.2.2.2 i _ t ht⟩
  · rcases hσ i with h | h <;> simp only [h]
    · rw [one_mul, one_mul]
      exact hb.2.1 i s t
    · rw [show -1 * (s + 1) = -1 * s + ((-1 : ℤ) : ℝ) by push_cast; ring, hper]
  · set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (σ i • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ) with hA
    have hAeq : (fun p : ℝ × ℝ => (σ i * p.1, p.2)) = A := by
      funext p
      simp [hA, Prod.map]
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (σ i * p.1, p.2)) (s, t) A := by
      rw [hAeq]
      exact A.hasFDerivAt.hasMFDerivAt
    have h := ((hb.1 i).mdifferentiable (by simp) (σ i * s, t)).hasMFDerivAt.comp (s, t) hd
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ fun p : ℝ × ℝ => (σ i * p.1, p.2)) (s, t))
    rw [h.mfderiv]
    refine (hb.2.2.1 i (σ i * s) t ht).comp fun v w hvw => ?_
    have hvw' : ((σ i * v.1, v.2) : ℝ × ℝ) = (σ i * w.1, w.2) := hvw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hvw'
    exact Prod.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hsq i)) h1) h2
  · obtain ⟨hij, htt, k, hk⟩ := hb.2.2.2.1 i j _ t _ t' ht ht' h
    subst hij
    refine ⟨rfl, htt, ?_⟩
    rcases hσ i with h1 | h1 <;> simp only [h1] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩

omit [TopologicalSpace M] in
/-- A family with components run backwards sweeps out the same set. -/
theorem bandSet_reparamSign {n : ℕ} (b : Fin n → ℝ × ℝ → M) {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) : bandSet (fun i p => b i (σ i * p.1, p.2)) = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, σ i * s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, σ i * s, t, ht, ?_⟩
    show b i (σ i * (σ i * s), t) = b i (s, t)
    rcases hσ i with h | h <;> simp [h]

/-- The function `smoothAbs` is positive. -/
theorem smoothAbs_pos' (u : ℝ) : 0 < smoothAbs u := by
  refine Real.sqrt_pos.2 ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 hu) (Real.smoothTransition.nonneg _)

variable [IsManifold I ∞ M]

/-- **The bands of the oriented smoothing, with their local form.**  As
`Skein.exists_bands_of_oriented_smoothing`; moreover near each parameter a new band either is an
old band run forwards, up to an affine change of parameter and an exchange of edges, or passes
through the inner box of the ball and lies there in the middle plane. -/
theorem exists_bands_of_oriented_smoothing_strips [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hball : IsOrientedBall o φ) {i₁ i₂ : Fin n}
    {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → M), IsBandFamily I bz ∧
      bandSet bz = (bandSet b \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall) ∧
      (∀ x, (∃ i s, bz i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) ∧
      Homfly.RunsAlong (φ '' standardBall) b bz ∧ Homfly.RunsAlong (φ '' standardBall) bz b ∧
      ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), 0 < w ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz i q = b i₀ (a + w * q.1, e * q.2)) ∨
        (bz i (s, 0) ∈ φ '' KauffmanSphere.crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz i q ∈ φ '' {p | p 2 = 0}) := by
  have hinj : InjOn φ standardBall := hball.2.2
  have he₂ : |(-1 : ℝ)| = 1 := by simp
  obtain ⟨m, b', hb', hset, hcore, hlocal⟩ := exists_bands_of_smoothing hb hball.1 hinj
    (fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hball p).1)
    (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball p) hc₁.ne' hc₂.ne' abs_one
    he₂ hover hunder hinter (fun _ => by nlinarith [mul_pos hc₁ hc₂])
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hper : ∀ i (k : ℤ) s t, b' i (s + k, t) = b' i (s, t) := fun i k s t =>
    apply_add_int_of_periodic (hb'.2.1 i) k s t
  -- the two kinds of pieces of the new centre lines
  let Old : ℝ → Fin m → ℝ → Prop := fun σ i s => ∃ (i₀ : Fin n) (a w : ℝ),
    0 < σ * w ∧ ∀ᶠ u in 𝓝 s, b' i (u, 0) = b i₀ (a + w * u, 0)
  let Arc : ℝ → Fin m → ℝ → Prop := fun σ i s => ∃ (p : ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ),
    0 < ε ∧ (∀ u ∈ Ioo (s - ε) (s + ε), p u ∈ zeroArcs ∧ p u ∈ standardBall ∧
      b' i (u, 0) = φ (p u)) ∧
    StrictMonoOn (fun u => σ * (p u 0 + p u 1)) (Ioo (s - ε) (s + ε))
  -- the parameters of a strand are determined by the points
  have hsmall : ∀ (j : Fin n) (t₀ c : ℝ) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)), 0 < c →
      (∀ x ∈ Icc (-3 : ℝ) 3, S (x, 0) ∈ standardBall) → InjOn (fun x => S (x, 0)) (Icc (-3) 3) →
      (∀ x ∈ Icc (-3 : ℝ) 3, b j (t₀ + c * x, 0) = φ (S (x, 0))) → 6 * c < 1 := by
    intro j t₀ c S hc hS hSi hj
    by_contra hle
    push Not at hle
    have hx : -3 + 1 / c ∈ Icc (-3 : ℝ) 3 := by
      have : 1 / c ≤ 6 := by rw [div_le_iff₀ hc]; linarith
      exact ⟨by linarith [one_div_pos.2 hc], by linarith⟩
    have h3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have h1 := hj _ hx
    rw [show t₀ + c * (-3 + 1 / c) = t₀ + c * -3 + ((1 : ℤ) : ℝ) by
      push_cast
      rw [mul_add, mul_one_div_cancel hc.ne']
      ring, apply_add_int_of_periodic (hb.2.1 j), hj _ h3] at h1
    have h2 := hSi h3 hx (hinj (hS _ h3) (hS _ hx) h1)
    linarith [one_div_pos.2 hc]
  have hc₁6 : 6 * c₁ < 1 := hsmall i₁ t₁ c₁ overStrip hc₁
    (fun x hx => overStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩)
    (fun x _ y _ h => by simpa [overStrip] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h)
    (fun x hx => by simpa using hover x hx 0 ⟨by norm_num, zero_le_one⟩)
  have hc₂6 : 6 * c₂ < 1 := hsmall i₂ t₂ c₂ underStrip hc₂
    (fun x hx => underStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩)
    (fun x _ y _ h => by simpa [underStrip] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h)
    (fun x hx => by simpa using hunder x hx 0 ⟨by norm_num, zero_le_one⟩)
  -- the two directions exclude each other
  have hOO : ∀ σ τ i s, Old σ i s → Old τ i s → 0 < σ * τ := by
    rintro σ τ i s ⟨i₀, a, w, hw, h⟩ ⟨i₀', a', w', hw', h'⟩
    have hii : ∀ᶠ u in 𝓝 s, ∃ k : ℤ, a' + w' * u = a + w * u + k :=
      (h.and h').mono fun u hu => (hb.2.2.2.1 i₀ i₀' _ 0 _ 0 h0 h0 (hu.1.symm.trans hu.2)).2.2
    obtain ⟨k₀, hk₀⟩ := hii.self_of_nhds
    have hclose : ∀ᶠ u in 𝓝 s, |(w' - w) * (u - s)| < 1 := by
      refine ((continuous_const.mul (continuous_id.sub continuous_const)).abs.tendsto' s 0
        (by simp)).eventually (gt_mem_nhds one_pos)
    obtain ⟨ε, hε, hball'⟩ := Metric.eventually_nhds_iff.1 (hii.and hclose)
    obtain ⟨⟨k, hk⟩, hlt⟩ := hball' (y := s + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    have hkk : (w' - w) * (s + ε / 2 - s) = ((k - k₀ : ℤ) : ℝ) := by push_cast; linarith
    rw [hkk, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
    rw [hlt, Int.cast_zero, add_sub_cancel_left] at hkk
    have hww : w' = w := by
      rcases mul_eq_zero.1 hkk with h1 | h1
      · linarith
      · linarith [half_pos hε]
    rw [hww] at hw'
    nlinarith [mul_pos hw hw', mul_self_nonneg w]
  have hOA : ∀ σ τ i s, Old σ i s → Arc τ i s → 0 < σ * τ := by
    rintro σ τ i s ⟨i₀, a, w, hw, h⟩ ⟨p, ε, hε, hp, hmono⟩
    -- every nearby point lies on one of the two strands
    have hstr : ∀ᶠ u in 𝓝 s, u ∈ Ioo (s - ε) (s + ε) ∧
        ((∃ k : ℤ, |p u 0 + p u 1| ≤ 3 ∧ t₁ + c₁ * (p u 0 + p u 1) = a + w * u + k) ∨
          ∃ k : ℤ, |p u 0 + p u 1| ≤ 3 ∧ t₂ + c₂ * (p u 0 + p u 1) = a + w * u + k) := by
      filter_upwards [h, Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)]
        with u hu hui
      obtain ⟨-, hball', he⟩ := hp u hui
      refine ⟨hui, ?_⟩
      rcases Fibred.exists_strand_of_core_eq hb hinj abs_one he₂ hover hunder hinter hball'
        (hu.symm.trans he) with ⟨x, hx, hpx, -, k, hk⟩ | ⟨x, hx, hpx, -, k, hk⟩
      · exact Or.inl ⟨k, by simpa [hpx, overStrip] using abs_le.2 hx,
          by simpa [hpx, overStrip] using hk⟩
      · exact Or.inr ⟨k, by simpa [hpx, underStrip] using abs_le.2 hx,
          by simpa [hpx, underStrip] using hk⟩
    have hclose : ∀ᶠ u in 𝓝 s,
        |w * (u - s)| < (1 - 6 * c₁) / 2 ∧ |w * (u - s)| < (1 - 6 * c₂) / 2 := by
      have ht := (continuous_const.mul (continuous_id.sub continuous_const) :
        Continuous fun u : ℝ => w * (u - s)).abs.tendsto' s 0 (by simp)
      exact (ht.eventually (gt_mem_nhds (by linarith))).and
        (ht.eventually (gt_mem_nhds (by linarith)))
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 (hstr.and hclose)
    have hmem : ∀ r, |r| ≤ 1 → dist (s + δ / 2 * r) s < δ := fun r hr => by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
      nlinarith [abs_nonneg r]
    -- two of three points lie on one strand
    have hpair : ∀ (t₀ c : ℝ), 0 < c → ∀ u v, u < v → u ∈ Ioo (s - ε) (s + ε) →
        v ∈ Ioo (s - ε) (s + ε) → |w * (u - s)| < (1 - 6 * c) / 2 →
        |w * (v - s)| < (1 - 6 * c) / 2 →
        (∃ k : ℤ, |p u 0 + p u 1| ≤ 3 ∧ t₀ + c * (p u 0 + p u 1) = a + w * u + k) →
        (∃ k : ℤ, |p v 0 + p v 1| ≤ 3 ∧ t₀ + c * (p v 0 + p v 1) = a + w * v + k) →
        0 < σ * τ := by
      intro t₀ c hc u v huv hu hv hu' hv' ⟨k, hk3, hk⟩ ⟨l, hl3, hl⟩
      have hkl : k = l := by
        have h1 : |((l - k : ℤ) : ℝ)| < 1 := by
          push_cast
          rw [abs_lt] at hu' hv'
          rw [abs_le] at hk3 hl3
          rw [abs_lt]
          constructor <;> nlinarith
        rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
        omega
      subst hkl
      have h2 : c * ((p v 0 + p v 1) - (p u 0 + p u 1)) = w * (v - u) := by linarith
      have h3 : 0 < τ * ((p v 0 + p v 1) - (p u 0 + p u 1)) := by
        have : τ * (p u 0 + p u 1) < τ * (p v 0 + p v 1) := hmono hu hv huv
        linarith
      have h4 : 0 < τ * w := by
        have h5 : 0 < τ * w * (v - u) := by
          rw [mul_assoc, ← h2]
          nlinarith
        exact pos_of_mul_pos_left h5 (by linarith)
      nlinarith [mul_pos hw h4, mul_self_nonneg w]
    obtain ⟨⟨hu, hu'⟩, hu₁, hu₂⟩ := hδball (hmem (-1) (by simp))
    obtain ⟨⟨hv, hv'⟩, hv₁, hv₂⟩ := hδball (hmem 0 (by simp))
    obtain ⟨⟨hz, hz'⟩, hz₁, hz₂⟩ := hδball (hmem 1 (by simp))
    have huv : s + δ / 2 * -1 < s + δ / 2 * 0 := by linarith
    have hvz : s + δ / 2 * 0 < s + δ / 2 * 1 := by linarith
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact hpair t₁ c₁ hc₁ _ _ huv hu hv hu₁ hv₁ hu' hv'
    · rcases hz' with hz' | hz'
      · exact hpair t₁ c₁ hc₁ _ _ (huv.trans hvz) hu hz hu₁ hz₁ hu' hz'
      · exact hpair t₂ c₂ hc₂ _ _ hvz hv hz hv₂ hz₂ hv' hz'
    · rcases hz' with hz' | hz'
      · exact hpair t₁ c₁ hc₁ _ _ hvz hv hz hv₁ hz₁ hv' hz'
      · exact hpair t₂ c₂ hc₂ _ _ (huv.trans hvz) hu hz hu₂ hz₂ hu' hz'
    · exact hpair t₂ c₂ hc₂ _ _ huv hu hv hu₂ hv₂ hu' hv'
  have hAA : ∀ σ τ i s, Arc σ i s → Arc τ i s → 0 < σ * τ := by
    rintro σ τ i s ⟨p, ε, hε, hp, hmono⟩ ⟨p', ε', hε', hp', hmono'⟩
    set d := min ε ε' / 2 with hd
    have hd0 : 0 < d := half_pos (lt_min hε hε')
    have h1 : d < ε := by linarith [min_le_left ε ε']
    have h2 : d < ε' := by linarith [min_le_right ε ε']
    have hs : s ∈ Ioo (s - ε) (s + ε) ∧ s ∈ Ioo (s - ε') (s + ε') :=
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hv : s + d ∈ Ioo (s - ε) (s + ε) ∧ s + d ∈ Ioo (s - ε') (s + ε') :=
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have heq : ∀ u ∈ Ioo (s - ε) (s + ε), u ∈ Ioo (s - ε') (s + ε') → p u = p' u := fun u hu hu' =>
      hinj (hp u hu).2.1 (hp' u hu').2.1 ((hp u hu).2.2.symm.trans (hp' u hu').2.2)
    have h3 : σ * (p s 0 + p s 1) < σ * (p (s + d) 0 + p (s + d) 1) :=
      hmono hs.1 hv.1 (by linarith)
    have h4 : τ * (p' s 0 + p' s 1) < τ * (p' (s + d) 0 + p' (s + d) 1) :=
      hmono' hs.2 hv.2 (by linarith)
    rw [← heq s hs.1 hs.2, ← heq _ hv.1 hv.2] at h4
    nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4),
      mul_self_nonneg (p (s + d) 0 + p (s + d) 1 - (p s 0 + p s 1))]
  let Dir : ℝ → Fin m → ℝ → Prop := fun σ i s => Old σ i s ∨ Arc σ i s
  have hexcl : ∀ σ τ i s, Dir σ i s → Dir τ i s → 0 < σ * τ := by
    rintro σ τ i s (h | h) (h' | h')
    · exact hOO σ τ i s h h'
    · exact hOA σ τ i s h h'
    · exact mul_comm τ σ ▸ hOA τ σ i s h' h
    · exact hAA σ τ i s h h'
  have hopen : ∀ σ i, IsOpen {s | Dir σ i s} := by
    refine fun σ i => isOpen_iff_eventually.2 ?_
    rintro s (⟨i₀, a, w, hw, h⟩ | ⟨p, ε, hε, hp, hmono⟩)
    · exact (eventually_eventually_nhds.2 h).mono fun u hu => Or.inl ⟨i₀, a, w, hw, hu⟩
    · filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)]
        with u hu
      have hsub : Ioo (u - (ε - |u - s|)) (u + (ε - |u - s|)) ⊆ Ioo (s - ε) (s + ε) :=
        Ioo_subset_Ioo (by linarith [le_abs_self (u - s), neg_abs_le (u - s)])
          (by linarith [le_abs_self (u - s), neg_abs_le (u - s)])
      exact Or.inr ⟨p, _, sub_pos.2 (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        fun v hv => hp v (hsub hv), hmono.mono hsub⟩
  have hcover : ∀ i s, Dir 1 i s ∨ Dir (-1) i s := by
    intro i s
    rcases hlocal i s with ⟨i₀, a, w, e, hw, -, hev⟩ | ⟨d, d', θ, e, -, -, hθ, -, hbox, hev⟩
    · have h : ∀ᶠ u in 𝓝 s, b' i (u, 0) = b i₀ (a + w * u, 0) := by
        have ht : Tendsto (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
          (Continuous.prodMk_left 0).tendsto s
        filter_upwards [ht.eventually hev] with u hu
        simpa using hu
      rcases hw.lt_or_gt with hneg | hpos
      · exact Or.inr (Or.inl ⟨i₀, a, w, by linarith, h⟩)
      · exact Or.inl (Or.inl ⟨i₀, a, w, by linarith, h⟩)
    · set S := KauffmanSphere.smoothingStrip (KauffmanSphere.axis d) (KauffmanSphere.axis d')
      set p : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => S (θ u, 0) with hp
      have hpc : ContinuousAt p s :=
        (KauffmanSphere.contDiff_smoothingStrip _ _).continuous.continuousAt.comp
          (hθ.continuousAt.prodMk continuousAt_const)
      have hev₀ : ∀ᶠ u in 𝓝 s, b' i (u, 0) = φ (p u) := by
        have ht : Tendsto (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
          (Continuous.prodMk_left 0).tendsto s
        filter_upwards [ht.eventually hev] with u hu
        simpa [hp] using hu
      have hmemball : ∀ᶠ u in 𝓝 s, p u ∈ standardBall := by
        have : ∀ᶠ u in 𝓝 s, ∀ k, |p u k| < 3 := by
          refine eventually_all.2 fun k => ?_
          have hk : ContinuousAt (fun u => |p u k|) s :=
            ((PiLp.continuous_apply 2 _ k).continuousAt.comp hpc).abs
          exact hk.eventually_lt continuousAt_const (lt_of_le_of_lt (hbox k) (by norm_num))
        filter_upwards [this] with u hu k using (hu k).le
      have harc : ∀ᶠ u in 𝓝 s, p u ∈ zeroArcs ∧ p u ∈ standardBall ∧ b' i (u, 0) = φ (p u) := by
        filter_upwards [hev₀, hmemball] with u hu hub
        refine ⟨?_, hub, hu⟩
        rcases (hcore _).1 ⟨i, u, hu⟩ with ⟨-, h⟩ | ⟨q, hq, hqe⟩
        · exact absurd (mem_image_of_mem φ hub) h
        · exact hinj hq.2 hub hqe ▸ hq.1
      have hside : ∀ᶠ u in 𝓝 s, 0 < (p u 1 - p u 0) * (p s 1 - p s 0) := by
        have hc : ContinuousAt (fun u => (p u 1 - p u 0) * (p s 1 - p s 0)) s :=
          (((PiLp.continuous_apply 2 _ 1).continuousAt.comp hpc).sub
            ((PiLp.continuous_apply 2 _ 0).continuousAt.comp hpc)).mul continuousAt_const
        refine continuousAt_const.eventually_lt hc (mul_self_pos.2 fun h => ?_)
        have h1 := harc.self_of_nhds.1.2
        rw [h, abs_zero] at h1
        linarith [smoothAbs_pos' (p s 0 + p s 1)]
      have hθc : ∀ᶠ u in 𝓝 s, ContinuousAt θ u :=
        ((hθ.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono
          fun u hu => hu.continuousAt
      obtain ⟨ε, hε, hεθ⟩ := Metric.eventually_nhds_iff.1 ((harc.and hside).and hθc)
      have hεball : ∀ {u}, dist u s < ε → _ := fun hu => (hεθ hu).1
      have hδθ : ∀ {u}, dist u s < ε → ContinuousAt θ u := fun hu => (hεθ hu).2
      set δ := min ε (1 / 2) with hδ
      have hδ0 : 0 < δ := lt_min hε (by norm_num)
      have hall : ∀ u ∈ Ioo (s - δ) (s + δ), (p u ∈ zeroArcs ∧ p u ∈ standardBall ∧
          b' i (u, 0) = φ (p u)) ∧ 0 < (p u 1 - p u 0) * (p s 1 - p s 0) := fun u hu =>
        hεball (lt_of_lt_of_le (show dist u s < δ by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩) (min_le_left _ _))
      have hcont : ContinuousOn (fun u => p u 0 + p u 1) (Ioo (s - δ) (s + δ)) := by
        have hpon : ContinuousOn p (Ioo (s - δ) (s + δ)) := fun u hu =>
          ((KauffmanSphere.contDiff_smoothingStrip _ _).continuous.continuousAt.comp
            ((hδθ (lt_of_lt_of_le (show dist u s < δ by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hu.1], by linarith [hu.2]⟩) (min_le_left _ _))).prodMk
              continuousAt_const)).continuousWithinAt
        exact ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hpon).add
          ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hpon)
      have hinjp : InjOn (fun u => p u 0 + p u 1) (Ioo (s - δ) (s + δ)) := by
        intro u hu v hv huv
        obtain ⟨⟨hau, -, heu⟩, hsu⟩ := hall u hu
        obtain ⟨⟨hav, -, hev'⟩, hsv⟩ := hall v hv
        simp only at huv
        have habs : |p u 1 - p u 0| = |p v 1 - p v 0| := by rw [hau.2, hav.2, huv]
        have hdiff : p u 1 - p u 0 = p v 1 - p v 0 := by
          rcases abs_eq_abs.1 habs with h | h
          · exact h
          · exfalso
            rw [h] at hsu
            linarith
        have hpe : p u = p v := by
          ext k
          fin_cases k
          · show p u 0 = p v 0
            linarith
          · show p u 1 = p v 1
            linarith
          · show p u 2 = p v 2
            rw [hau.1, hav.1]
        obtain ⟨-, -, k, hk⟩ := hb'.2.2.2.1 i i u 0 v 0 h0 h0 (by rw [heu, hev', hpe])
        have hlt : |(k : ℝ)| < 1 := by
          have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
          rw [abs_lt]
          constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
        rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
        rw [hlt, Int.cast_zero, add_zero] at hk
        exact hk.symm
      rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinjp with h | h
      · exact Or.inl (Or.inr ⟨p, δ, hδ0, fun u hu => (hall u hu).1,
          fun u hu v hv huv => by simpa using h hu hv huv⟩)
      · exact Or.inr (Or.inr ⟨p, δ, hδ0, fun u hu => (hall u hu).1,
          fun u hu v hv huv => by simpa using neg_lt_neg (h hu hv huv)⟩)
  -- one direction serves along a whole component
  have hdir : ∀ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, Dir σ i s := by
    intro i
    have hcompl : {s | Dir 1 i s}ᶜ = {s | Dir (-1) i s} := by
      ext s
      refine ⟨fun h => (hcover i s).resolve_left h, fun h h' => ?_⟩
      have h1 := hexcl _ _ i s h' h
      norm_num at h1
    have hclopen : IsClopen {s | Dir 1 i s} :=
      ⟨⟨hcompl ▸ hopen (-1) i⟩, hopen 1 i⟩
    rcases isClopen_iff.1 hclopen with h | h
    · refine ⟨-1, Or.inr rfl, fun s => (hcover i s).resolve_left fun h' => ?_⟩
      exact (h ▸ h' : s ∈ (∅ : Set ℝ))
    · exact ⟨1, Or.inl rfl, fun s => show s ∈ {s | Dir 1 i s} by rw [h]; exact mem_univ s⟩
  choose σ hσ hdirσ using hdir
  have hsq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  -- a piece of an old centre line has the chosen direction
  have hpiece : ∀ i s, b' i (s, 0) ∉ φ '' standardBall → ∃ (i₀ : Fin n) (a w : ℝ),
      0 < σ i * w ∧ ∀ᶠ u in 𝓝 s, b' i (u, 0) = b i₀ (a + w * u, 0) := by
    intro i s hout
    rcases hdirσ i s with h | ⟨p, ε, hε, hp, -⟩
    · exact h
    · obtain ⟨-, h1, h2⟩ := hp s ⟨by linarith, by linarith⟩
      exact absurd ⟨p s, h1, h2.symm⟩ hout
  refine ⟨m, fun i q => b' i (σ i * q.1, q.2), hb'.reparamSign hσ,
    (bandSet_reparamSign b' hσ).trans hset, fun x => Iff.trans ⟨fun ⟨i, s, h⟩ => ⟨i, σ i * s, h⟩,
      fun ⟨i, s, h⟩ => ⟨i, σ i * s, by
        show b' i (σ i * (σ i * s), 0) = x
        rw [← mul_assoc, hsq, one_mul, h]⟩⟩ (hcore x), ?_, ?_, fun i s => ?_⟩
  · intro i s hout
    obtain ⟨i', s', hs'⟩ := (hcore (b i (s, 0))).2 (Or.inl ⟨⟨i, s, rfl⟩, hout⟩)
    obtain ⟨i₀, a, w, hw, hev⟩ := hpiece i' s' (hs' ▸ hout)
    obtain ⟨hii, -, k, hk⟩ := hb.2.2.2.1 i₀ i (a + w * s') 0 s 0 h0 h0
      (hev.self_of_nhds.symm.trans hs')
    subst hii
    have hw0 : w ≠ 0 := fun h => by rw [h, mul_zero] at hw; exact lt_irrefl _ hw
    have ht : Tendsto (fun u => (u - k - a) / w) (𝓝 s) (𝓝 s') := by
      refine Continuous.tendsto' (by fun_prop) _ _ ?_
      rw [hk]
      field_simp
      ring
    obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually hev)
    refine ⟨i', ε, fun u => σ i' * ((u - k - a) / w), hε, fun u _ v _ huv => ?_, fun u hu => ?_⟩
    · have h1 : σ i' * ((v - k - a) / w) - σ i' * ((u - k - a) / w) =
          σ i' * w * ((v - u) / (w * w)) := by field_simp; ring
      have h2 : 0 < (v - u) / (w * w) := div_pos (sub_pos.2 huv) (mul_self_pos.2 hw0)
      nlinarith [mul_pos hw h2]
    · have h1 := hεball (show dist u s < ε by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      show b' i' (σ i' * (σ i' * ((u - k - a) / w)), 0) = b i₀ (u, 0)
      rw [← mul_assoc, hsq, one_mul, h1, mul_div_cancel₀ _ hw0,
        ← apply_add_int_of_periodic (hb.2.1 i₀) k]
      congr 2
      ring
  · intro i s hout
    obtain ⟨i₀, a, w, hw, hev⟩ := hpiece i (σ i * s) hout
    have ht : Tendsto (fun u => σ i * u) (𝓝 s) (𝓝 (σ i * s)) :=
      (continuous_const.mul continuous_id).tendsto s
    obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually hev)
    refine ⟨i₀, ε, fun u => a + w * (σ i * u), hε, fun u _ v _ huv => ?_, fun u hu => ?_⟩
    · show a + w * (σ i * u) < a + w * (σ i * v)
      nlinarith [mul_pos hw (sub_pos.2 huv)]
    · exact (hεball (show dist u s < ε by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).symm
  · have hσ0 : σ i ≠ 0 := left_ne_zero_of_mul_eq_one (hsq i)
    have ht : Tendsto (fun q : ℝ × ℝ => ((σ i * q.1, q.2) : ℝ × ℝ)) (𝓝 (s, 0))
        (𝓝 (σ i * s, 0)) :=
      ((continuous_const.mul continuous_fst).prodMk continuous_snd).tendsto _
    rcases hlocal i (σ i * s) with ⟨i₀, a, w, e, hw, he, hev⟩ |
      ⟨d, d', θ, e, -, -, -, -, hbox, hev⟩
    · refine Or.inl ⟨i₀, a, w * σ i, e, ?_, he, ?_⟩
      · by_contra hle
        have hlt : 0 < -σ i * w := by
          rcases (not_lt.1 hle).lt_or_eq with h | h
          · linarith
          · exact absurd h (mul_ne_zero hw hσ0)
        have h := hexcl _ _ i _ (hdirσ i (σ i * s)) (Or.inl ⟨i₀, a, w, hlt, by
          filter_upwards [((Continuous.prodMk_left (0 : ℝ)).tendsto (σ i * s)).eventually hev]
            with u hu
          simpa using hu⟩)
        nlinarith [mul_self_nonneg (σ i)]
      · filter_upwards [ht.eventually hev] with q hq
        simpa [mul_assoc] using hq
    · refine Or.inr ⟨⟨_, hbox, by simpa using hev.self_of_nhds.symm⟩, ?_⟩
      filter_upwards [ht.eventually hev] with q hq
      exact ⟨_, by simp [KauffmanSphere.smoothingStrip], hq.symm⟩

/-- The local form of the centre lines of the oriented smoothing. -/
theorem exists_bands_of_oriented_smoothing_local [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hball : IsOrientedBall o φ) {i₁ i₂ : Fin n}
    {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → M), IsBandFamily I bz ∧
      bandSet bz = (bandSet b \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall) ∧
      (∀ x, (∃ i s, bz i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) ∧
      Homfly.RunsAlong (φ '' standardBall) b bz ∧ Homfly.RunsAlong (φ '' standardBall) bz b ∧
      ∀ i s, (∃ (i₀ : Fin n) (a w : ℝ), w ≠ 0 ∧
          ∀ᶠ u in 𝓝 s, bz i (u, 0) = b i₀ (a + w * u, 0)) ∨
        bz i (s, 0) ∈ φ '' KauffmanSphere.crossBox := by
  obtain ⟨m, bz, hz, h₁, h₂, h₃, h₄, h⟩ :=
    exists_bands_of_oriented_smoothing_strips hb hball hc₁ hc₂ hover hunder hinter
  refine ⟨m, bz, hz, h₁, h₂, h₃, h₄, fun i s => (h i s).imp ?_ And.left⟩
  rintro ⟨i₀, a, w, e, hw, -, hev⟩
  refine ⟨i₀, a, w, hw.ne', ?_⟩
  filter_upwards [((Continuous.prodMk_left (0 : ℝ)).tendsto s).eventually hev] with u hu
  simpa using hu

/-- **The bands of the oriented smoothing.**  Let the family of bands `b` meet the oriented ball
`φ` in the standard crossing, both strands running in the directions of the axes with the same
side up.  Then the smoothing which joins each incoming end to the outgoing end of the other strand
is swept out by a family of bands whose centre lines outside the ball are those of `b`, run in the
same directions. -/
theorem exists_bands_of_oriented_smoothing [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hball : IsOrientedBall o φ) {i₁ i₂ : Fin n}
    {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → M), IsBandFamily I bz ∧
      bandSet bz = (bandSet b \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall) ∧
      (∀ x, (∃ i s, bz i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) ∧
      Homfly.RunsAlong (φ '' standardBall) b bz ∧ Homfly.RunsAlong (φ '' standardBall) bz b := by
  obtain ⟨m, bz, hz, h₁, h₂, h₃, h₄, -⟩ :=
    exists_bands_of_oriented_smoothing_local hb hball hc₁ hc₂ hover hunder hinter
  exact ⟨m, bz, hz, h₁, h₂, h₃, h₄⟩

end Skein
