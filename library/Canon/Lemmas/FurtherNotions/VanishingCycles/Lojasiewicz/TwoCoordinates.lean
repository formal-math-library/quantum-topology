/-
Two coordinates on the common zeros of holomorphic functions.
-/
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.Elimination

/-!
# Two coordinates on an analytic set

Let `u` and `t` be two coordinates on the common zeros of some holomorphic functions near the
origin.  If there are common zeros near the origin at which `t` is smaller than every power of `u`,
then for some `m` all pairs `(u, u ^ m t')` with small `u` and `t'` are coordinates of common zeros.
As for one coordinate, the other ones are eliminated one after the other.  Before each step powers
of `t` and of `u` are split off, and `t` is replaced by a quotient of `t` by a power of `u`.

## Main results

* `FurtherNotions.VanishingCycles.exists_eventually_exists_common_zero`
-/

open Set Filter Topology Metric FurtherTheory

noncomputable section

namespace FurtherNotions.VanishingCycles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A nonzero holomorphic function of several variables, of a variable `u` and of a variable `t` is,
after the substitution `t = u ^ m t'`, a product of powers of `u` and `t'` and of a function which
does not vanish identically where `u` and `t'` are zero. -/
theorem exists_pow_mul_pow_mul {ρ : ℝ} (hρ1 : ρ ≤ 1) {F : (E × ℂ) × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 ρ)) {p₁ : (E × ℂ) × ℂ} (hp₁ : p₁ ∈ ball 0 ρ)
    (h0 : F p₁ ≠ 0) :
    ∃ (m a b : ℕ) (q : (E × ℂ) × ℂ → ℂ), DifferentiableOn ℂ q (ball 0 ρ) ∧
      (∃ x, ((x, 0), 0) ∈ ball (0 : (E × ℂ) × ℂ) ρ ∧ q ((x, 0), 0) ≠ 0) ∧
      ∀ p ∈ ball (0 : (E × ℂ) × ℂ) ρ, F (p.1, p.1.2 ^ m * p.2) = p.1.2 ^ a * p.2 ^ b * q p := by
  have hmem : ∀ {G : Type} [NormedAddCommGroup G] {p : G × ℂ},
      p ∈ ball 0 ρ ↔ p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun {G} _ {p} => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  have hρ : 0 < ρ := pos_of_mem_ball hp₁
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  -- a power of the last coordinate
  obtain ⟨k, q₁, hq₁, ⟨z, hz, hqz⟩, hk⟩ : ∃ (k : ℕ) (q₁ : (E × ℂ) × ℂ → ℂ),
      DifferentiableOn ℂ q₁ (ball 0 ρ) ∧ (∃ z, (z, (0 : ℂ)) ∈ ball (0 : (E × ℂ) × ℂ) ρ ∧
        q₁ (z, 0) ≠ 0) ∧ ∀ p ∈ ball (0 : (E × ℂ) × ℂ) ρ, F p = p.2 ^ k * q₁ p := by
    have hord : analyticOrderAt (fun s => F (p₁.1, s)) 0 ≠ ⊤ := fun htop => by
      have ha : AnalyticOnNhd ℂ (fun s => F (p₁.1, s)) (ball 0 ρ) :=
        (hF.comp (f := fun s : ℂ => (p₁.1, s)) (by fun_prop)
          fun s hs => hmem.2 ⟨(hmem.1 hp₁).1, hs⟩).analyticOnNhd isOpen_ball
      exact h0 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
        (mem_ball_self hρ) (analyticOrderAt_eq_top.1 htop) (hmem.1 hp₁).2)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hord
    exact exists_eq_pow_snd_mul isOpen_ball (fun p hp => hmem.2 ⟨(hmem.1 hp).1, h0ρ⟩)
      (hmem.2 ⟨(hmem.1 hp₁).1, h0ρ⟩) m hF hm.symm
  -- a power of `u` in the restriction
  obtain ⟨l, q₂, hq₂, ⟨x, hx, hqx⟩, hl⟩ : ∃ (l : ℕ) (q₂ : E × ℂ → ℂ),
      DifferentiableOn ℂ q₂ (ball 0 ρ) ∧ (∃ x, (x, (0 : ℂ)) ∈ ball (0 : E × ℂ) ρ ∧
        q₂ (x, 0) ≠ 0) ∧ ∀ y ∈ ball (0 : E × ℂ) ρ, q₁ (y, 0) = y.2 ^ l * q₂ y := by
    have hg : DifferentiableOn ℂ (fun y : E × ℂ => q₁ (y, 0)) (ball 0 ρ) :=
      hq₁.comp (by fun_prop) fun y hy => hmem.2 ⟨hy, h0ρ⟩
    have hz' := (hmem.1 hz).1
    have hord : analyticOrderAt (fun s => q₁ ((z.1, s), 0)) 0 ≠ ⊤ := fun htop => by
      have ha : AnalyticOnNhd ℂ (fun s => q₁ ((z.1, s), 0)) (ball 0 ρ) :=
        (hg.comp (f := fun s : ℂ => (z.1, s)) (by fun_prop)
          fun s hs => hmem.2 ⟨(hmem.1 hz').1, hs⟩).analyticOnNhd isOpen_ball
      exact hqz (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
        (mem_ball_self hρ) (analyticOrderAt_eq_top.1 htop) (hmem.1 hz').2)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hord
    exact exists_eq_pow_snd_mul isOpen_ball (fun p hp => hmem.2 ⟨(hmem.1 hp).1, h0ρ⟩)
      (hmem.2 ⟨(hmem.1 hz').1, h0ρ⟩) m hg hm.symm
  have hR := differentiableOn_dslope_snd isOpen_ball
    (fun p hp => hmem.2 ⟨(hmem.1 hp).1, h0ρ⟩) hq₁
  have hmaps : ∀ p ∈ ball (0 : (E × ℂ) × ℂ) ρ,
      (p.1, p.1.2 ^ (l + 1) * p.2) ∈ ball (0 : (E × ℂ) × ℂ) ρ := fun p hp => by
    refine hmem.2 ⟨(hmem.1 hp).1, ?_⟩
    have h1 := mem_ball_zero_iff.1 (hmem.1 (hmem.1 hp).1).2
    have h2 := mem_ball_zero_iff.1 (hmem.1 hp).2
    rw [mem_ball_zero_iff, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (h1.le.trans hρ1))).trans_lt h2
  refine ⟨l + 1, (l + 1) * k + l, k, fun p => q₂ p.1 + p.1.2 * p.2 *
    dslope (fun t => q₁ (p.1, t)) 0 (p.1.2 ^ (l + 1) * p.2), ?_, ⟨x, ?_, ?_⟩, fun p hp => ?_⟩
  · have h1 : DifferentiableOn ℂ (fun p : (E × ℂ) × ℂ => q₂ p.1) (ball 0 ρ) :=
      hq₂.comp (by fun_prop) fun p hp => (hmem.1 hp).1
    have h2 := hR.comp (f := fun p : (E × ℂ) × ℂ => (p.1, p.1.2 ^ (l + 1) * p.2)) (by fun_prop)
      hmaps
    exact h1.add (DifferentiableOn.mul (by fun_prop) h2)
  · exact hmem.2 ⟨hx, h0ρ⟩
  · simpa using hqx
  · have h1 := sub_smul_dslope (fun t => q₁ (p.1, t)) 0 (p.1.2 ^ (l + 1) * p.2)
    have h2 := hl p.1 (hmem.1 hp).1
    simp only [sub_zero, smul_eq_mul] at h1
    rw [hk _ (hmaps p hp), ← sub_add_cancel (q₁ _) (q₁ (p.1, 0)), ← h1, h2]
    ring

/-- **Two coordinates on an analytic set.** If near `0` there are common zeros of holomorphic
functions at which the last coordinate `t` is not zero and smaller than any given power of the
coordinate `u`, then for some `m` all pairs `(u, u ^ m t')` with small `u` and `t'` are the
coordinates of a common zero. -/
theorem exists_eventually_exists_common_zero (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = n → ∀ {ι : Type} {F : ι → E × ℂ × ℂ → ℂ} {U : Set (E × ℂ × ℂ)},
        IsOpen U → (0 : E × ℂ × ℂ) ∈ U → (∀ i, DifferentiableOn ℂ (F i) U) →
        (∀ M : ℕ, ∃ᶠ p in 𝓝 (0 : E × ℂ × ℂ), p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ ‖p.2.2‖ ≤ ‖p.2.1‖ ^ M ∧
          ∀ i, F i p = 0) →
        ∃ m : ℕ, ∀ᶠ s in 𝓝 (0 : ℂ × ℂ), ∃ x, (x, s.1, s.1 ^ m * s.2) ∈ U ∧
          ∀ i, F i (x, s.1, s.1 ^ m * s.2) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hE ι F U hU h0U hF hfr
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hρU⟩ : ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ball (0 : E × ℂ × ℂ) ρ ⊆ U := by
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hU 0 h0U
    exact ⟨min ρ 1, ⟨by positivity, min_le_right _ _⟩,
      (ball_subset_ball (min_le_left _ _)).trans h⟩
  have hmem : ∀ {p : E × ℂ × ℂ}, p ∈ ball 0 ρ ↔ ‖p.1‖ < ρ ∧ ‖p.2.1‖ < ρ ∧ ‖p.2.2‖ < ρ :=
    fun {p} => by rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  have hmem' : ∀ {p : (E × ℂ) × ℂ}, p ∈ ball 0 ρ ↔ (‖p.1.1‖ < ρ ∧ ‖p.1.2‖ < ρ) ∧ ‖p.2‖ < ρ :=
    fun {p} => by rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  by_cases hall : ∀ i, ∀ p ∈ ball (0 : E × ℂ × ℂ) ρ, F i p = 0
  · refine ⟨0, ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) hρ] with s hs
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hs
    have hs' : ((0 : E), s.1, s.1 ^ 0 * s.2) ∈ ball (0 : E × ℂ × ℂ) ρ :=
      hmem.2 ⟨by simpa using hρ, hs.1, by simpa using hs.2⟩
    exact ⟨0, hρU hs', fun i => hall i _ hs'⟩
  push Not at hall
  obtain ⟨i₀, p₁, hp₁, hp₁0⟩ := hall
  -- powers of the two coordinates split off
  obtain ⟨m, a, b, q, hq, ⟨x₁, hx₁, hqx₁⟩, hqk⟩ :=
    exists_pow_mul_pow_mul hρ1 (F := fun p => F i₀ (p.1.1, p.1.2, p.2))
      (p₁ := ((p₁.1, p₁.2.1), p₁.2.2)) (((hF i₀).mono hρU).comp (by fun_prop) fun p hp => by
        rw [hmem'] at hp
        exact hmem.2 ⟨hp.1.1, hp.1.2, hp.2⟩) (by
        rw [hmem] at hp₁
        exact hmem'.2 ⟨⟨hp₁.1, hp₁.2.1⟩, hp₁.2.2⟩) hp₁0
  let κ : E × ℂ × ℂ → E × ℂ × ℂ := fun p => (p.1, p.2.1, p.2.1 ^ m * p.2.2)
  have hκ : Differentiable ℂ κ := by fun_prop
  have hκρ : MapsTo κ (ball 0 ρ) (ball 0 ρ) := fun p hp => by
    rw [hmem] at hp ⊢
    refine ⟨hp.1, hp.2.1, ?_⟩
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (hp.2.1.le.trans hρ1))).trans_lt hp.2.2
  let G : Option ι → E × ℂ × ℂ → ℂ := fun o =>
    o.elim (fun p => q ((p.1, p.2.1), p.2.2)) fun i => F i ∘ κ
  have hG : ∀ o, DifferentiableOn ℂ (G o) (ball 0 ρ) := fun o => by
    cases o
    · exact hq.comp (by fun_prop) fun p hp => by
        rw [hmem] at hp
        exact hmem'.2 ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
    · exact ((hF _).mono hρU).comp hκ.differentiableOn hκρ
  have hGfr : ∀ M : ℕ, ∃ᶠ p in 𝓝 (0 : E × ℂ × ℂ), p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
      ‖p.2.2‖ ≤ ‖p.2.1‖ ^ M ∧ ∀ o, G o p = 0 := fun M => by
    rw [nhds_basis_ball.frequently_iff]
    intro ε hε
    obtain ⟨p, hp, hu, ht, hle, hpF⟩ := nhds_basis_ball.frequently_iff.1 (hfr (M + 1 + m))
      (min ε ρ) (by positivity)
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at hp
    have hu1 : ‖p.2.1‖ ≤ 1 := (hp.2.1.le.trans (min_le_right _ _)).trans hρ1
    have hle' : ‖p.2.2 / p.2.1 ^ m‖ ≤ ‖p.2.1‖ ^ (M + 1) := by
      rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 hu) m), ← pow_add]
    have hlt : ‖p.2.2 / p.2.1 ^ m‖ < min ε ρ :=
      (hle'.trans (pow_le_of_le_one (norm_nonneg _) hu1 M.succ_ne_zero)).trans_lt hp.2.1
    have ht' : p.2.2 / p.2.1 ^ m ≠ 0 := div_ne_zero ht (pow_ne_zero m hu)
    have hκp : κ (p.1, p.2.1, p.2.2 / p.2.1 ^ m) = p := by
      simp only [κ, mul_div_cancel₀ _ (pow_ne_zero m hu)]
    refine ⟨(p.1, p.2.1, p.2.2 / p.2.1 ^ m), ?_, hu, ht',
      hle'.trans (pow_le_pow_of_le_one (norm_nonneg _) hu1 M.le_succ), fun o => ?_⟩
    · rw [mem_ball_zero_iff, Prod.norm_mk, Prod.norm_mk, max_lt_iff, max_lt_iff]
      exact ⟨hp.1.trans_le (min_le_left _ _), hp.2.1.trans_le (min_le_left _ _),
        hlt.trans_le (min_le_left _ _)⟩
    · cases o
      · have h1 := hqk ((p.1, p.2.1), p.2.2 / p.2.1 ^ m) (hmem'.2
          ⟨⟨hp.1.trans_le (min_le_right _ _), hp.2.1.trans_le (min_le_right _ _)⟩,
            hlt.trans_le (min_le_right _ _)⟩)
        have h2 : F i₀ (κ (p.1, p.2.1, p.2.2 / p.2.1 ^ m)) = 0 := by rw [hκp, hpF]
        exact (mul_eq_zero.1 (h1.symm.trans h2)).resolve_left
          (mul_ne_zero (pow_ne_zero a hu) (pow_ne_zero b ht'))
      · exact (congrArg (F _) hκp).trans (hpF _)
  -- eliminate a direction
  have hG0 : G none 0 = 0 := by
    by_contra h
    obtain ⟨p, ⟨-, -, -, hp⟩, hp'⟩ := ((hGfr 0).and_eventually
      (((hG none).differentiableAt (ball_mem_nhds 0 hρ)).continuousAt.eventually_ne h)).exists
    exact hp' (hp none)
  obtain ⟨K, S, W, Φ, hK, hW, h0W, hΦ, hup, hdown⟩ := exists_elimination hG hG0 (x₁ := x₁)
    (hmem.2 (by simpa [hmem'] using hx₁)) hqx₁
  obtain ⟨r, hr, hrρ⟩ := nhds_basis_ball.eventually_iff.1
    ((by fun_prop : Continuous fun z : (K × ℂ × ℂ) × ℂ =>
      ((z.1.1 : E) + z.2 • x₁, z.1.2)).tendsto' 0 0 (by simp)
        |>.eventually_mem (ball_mem_nhds (0 : E × ℂ × ℂ) hρ))
  obtain ⟨δ, hδ, hδr⟩ := nhds_basis_ball.eventually_iff.1 ((hdown r hr).and (ball_mem_nhds _ hr))
  obtain ⟨m', hm'⟩ := ih _ (hE ▸ hK) rfl (hW.inter isOpen_ball) ⟨h0W, mem_ball_self hδ⟩
    (fun c => (hΦ c).mono inter_subset_left) fun M =>
      ((by fun_prop : Continuous fun p : E × ℂ × ℂ => (S p.1, p.2)).tendsto' 0 0
        (by simp)).frequently (((hGfr M).and_eventually hup).mono fun p hp =>
          ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.2 hp.1.2.2.2⟩)
  refine ⟨m + m', hm'.mono ?_⟩
  rintro s ⟨y, hy, hyΦ⟩
  obtain ⟨w, hw, hwG⟩ := (hδr hy.2).1 hyΦ
  have h1 : ((y : E) + w • x₁, s.1, s.1 ^ m' * s.2) ∈ ball (0 : E × ℂ × ℂ) ρ :=
    hrρ (x := ((y, s.1, s.1 ^ m' * s.2), w)) (by
      rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
      exact ⟨mem_ball_zero_iff.1 (hδr hy.2).2, mem_ball_zero_iff.1 hw⟩)
  have h2 := hκρ h1
  simp only [κ, ← mul_assoc, ← pow_add] at h2
  refine ⟨_, hρU h2, fun j => ?_⟩
  have h3 : F j (κ ((y : E) + w • x₁, s.1, s.1 ^ m' * s.2)) = 0 := hwG (some j)
  simpa only [κ, ← mul_assoc, ← pow_add] using h3

end FurtherNotions.VanishingCycles
