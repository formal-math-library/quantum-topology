/-
Circle valued functions on a set of bands that see the direction of one band.
-/
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree
import Canon.Lemmas.Homfly.SpaceValue.Band

/-!
# Windows on bands

Let two families of bands agree, as sets and with the directions of their cores, outside a closed
set `U` which a band meets only in whole fibres.  A window on a band of the first family outside
`U` gives a circle valued function on the bands: it turns once across the window and is `1`
elsewhere.  Along every core it has a non-negative degree, and a positive one along a core
through the window.

## Main results

* `Homfly.SpaceValue.exists_window_degree`: the function.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open scoped ContDiff Manifold Topology Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A continuous lift agrees near a point with any other up to a constant. -/
theorem eventually_lift_eq {L g : ℝ → ℝ} {s : ℝ} (hL : ContinuousAt L s) (hg : ContinuousAt g s)
    (h : ∀ᶠ u in 𝓝 s, Circle.exp (L u) = Circle.exp (g u)) :
    ∀ᶠ u in 𝓝 s, L u = g u + (L s - g s) := by
  have hd : ContinuousAt (fun u => |L u - g u - (L s - g s)|) s :=
    ((hL.sub hg).sub continuousAt_const).abs
  filter_upwards [h, hd.eventually_lt continuousAt_const (show |L s - g s - (L s - g s)| < 2 * π by
    simp [Real.pi_pos])] with u hu hlt
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 hu
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 h.self_of_nhds
  have hab : |((a - b : ℤ) : ℝ)| < 1 := by
    rw [show L u - g u - (L s - g s) = ((a - b : ℤ) : ℝ) * (2 * π) by push_cast; linarith,
      abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.pi_pos, abs_nonneg ((a - b : ℤ) : ℝ)]
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at hab
  rw [hab] at ha
  linarith

/-- A continuous function that increases weakly near every point increases weakly. -/
theorem monotone_of_eventually_le {L : ℝ → ℝ} (hL : Continuous L)
    (h : ∀ s, ∀ᶠ u in 𝓝 s, s ≤ u → L s ≤ L u) : Monotone L := by
  intro a b hab
  refine IsClosed.Icc_subset_of_forall_exists_gt (s := {u | L a ≤ L u})
    ((isClosed_le continuous_const hL).inter isClosed_Icc) (show L a ≤ L a from le_rfl)
    (fun x hx y hy => ?_)
    ⟨hab, le_rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h x)
  have hxy : x < y := hy
  refine ⟨min y (x + δ / 2), hx.1.trans (hball ?_ (le_min hxy.le (by linarith))),
    lt_min hxy (by linarith), min_le_left _ _⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith [le_min hxy.le (show x ≤ x + δ / 2 by linarith)])]
  linarith [min_le_right y (x + δ / 2)]

namespace SpaceValue

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → R3} {c : Fin m → ℝ × ℝ → R3} {U : Set R3}

/-- **A window on a band.** -/
theorem exists_window_degree (hU : IsClosed U) (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hc : IsBandFamily 𝓘(ℝ, R3) c) (hset : bandSet c \ U = bandSet b \ U)
    (hfib : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ U → b i (s, 0) ∈ U) (hrun : RunsAlong U c b)
    {j : Fin m} {s₀ : ℝ} (hs₀ : core c j s₀ ∉ U) :
    ∃ G : R3 → Circle, ContinuousOn G (bandSet c) ∧
      (∃ k, 0 < k ∧ HasDegree (fun s => G (core c j s)) k) ∧
      ∀ {m' : ℕ} (c' : Fin m' → ℝ × ℝ → R3), IsBandFamily 𝓘(ℝ, R3) c' →
        bandSet c' = bandSet c → RunsAlong U c' b →
          ∀ i, ∃ l, 0 ≤ l ∧ HasDegree (fun s => G (core c' i s)) l := by
  classical
  have hb0 := isBandFamily_iff_fderiv.1 hb
  obtain ⟨i, ε, ρ, hε, hρ, he⟩ := hrun j s₀ hs₀
  set x₀ := ρ s₀
  have hx₀ : core b i x₀ = core c j s₀ := he s₀ ⟨by linarith, by linarith⟩
  obtain ⟨d, hd, hdball⟩ := Metric.eventually_nhds_iff.1
    ((((isFramed_band hb).contDiff i).continuous.continuousAt (x := x₀)).eventually
      (hU.isOpen_compl.mem_nhds (x := core b i x₀) (by rwa [hx₀])))
  set w := min d (1 / 2) with hw
  have hw0 : 0 < w := lt_min hd (by norm_num)
  have hw1 : w < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set x₁ := x₀ - w / 2 with hx₁
  have hout : ∀ x ∈ Icc x₁ (x₁ + w), ∀ t, |t| ≤ 1 → b i (x, t) ∉ U := fun x hx t ht hm => by
    refine hdball (y := x) ?_ (hfib i x t ht hm)
    rw [Real.dist_eq, abs_lt]
    constructor <;> simp only [hx₁] at hx <;> linarith [hx.1, hx.2, min_le_left d (1 / 2)]
  let clamp : ℝ → ℝ := fun y => max 0 (min 1 ((y - x₁) / w))
  have hclampc : Continuous clamp := by fun_prop
  have hclampm : Monotone clamp := fun y y' hy =>
    max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hw0.le))
  have hclamp : ∀ y ∈ Icc x₁ (x₁ + w), clamp y = (y - x₁) / w := fun y hy => by
    have h1 : (y - x₁) / w ≤ 1 := by rw [div_le_one hw0]; linarith [hy.2]
    simp [clamp, h1, div_nonneg (sub_nonneg.2 hy.1) hw0.le]
  let G : R3 → Circle := fun p =>
    if h : ∃ x ∈ Icc x₁ (x₁ + w), ∃ t, |t| ≤ 1 ∧ b i (x, t) = p then
      Circle.exp (2 * π * ((h.choose - x₁) / w)) else 1
  have hG : ∀ x ∈ Icc x₁ (x₁ + w), ∀ t, |t| ≤ 1 →
      G (b i (x, t)) = Circle.exp (2 * π * ((x - x₁) / w)) := by
    intro x hx t ht
    have h : ∃ x' ∈ Icc x₁ (x₁ + w), ∃ t', |t'| ≤ 1 ∧ b i (x', t') = b i (x, t) :=
      ⟨x, hx, t, ht, rfl⟩
    obtain ⟨h1, t', ht', h2⟩ := h.choose_spec
    obtain ⟨-, -, k, hk⟩ := hb0.2.2.2 i i _ _ _ _ ht' ht h2
    have hk0 : |(k : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, hx.1, hx.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hk0
    rw [hk0, Int.cast_zero, add_zero] at hk
    simp only [G, dif_pos h]
    rw [← hk]
  set Q : Set R3 := U ∪ (⋃ k ∈ {k : Fin n | k ≠ i}, b k '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∪
    b i '' (Icc (x₁ + w) (x₁ + 1) ×ˢ Icc (-1) 1) with hQ
  have hG1 : ∀ p ∈ Q, G p = 1 := by
    intro p hp
    by_cases h : ∃ x ∈ Icc x₁ (x₁ + w), ∃ t, |t| ≤ 1 ∧ b i (x, t) = p
    · obtain ⟨x, hx, t, ht, rfl⟩ := h
      rw [hG x hx t ht]
      rcases hp with (hp | hp) | hp
      · exact absurd hp (hout x hx t ht)
      · simp only [mem_iUnion, mem_image, exists_prop] at hp
        obtain ⟨k, hk, ⟨q₁, q₂⟩, ⟨-, hq⟩, e⟩ := hp
        exact absurd (hb0.2.2.2 k i q₁ q₂ x t (abs_le.2 hq) ht e).1 hk
      · obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, e⟩ := hp
        simp only at hq₁ hq₂
        obtain ⟨-, -, k, hk⟩ := hb0.2.2.2 i i q₁ q₂ x t (abs_le.2 hq₂) ht e
        have hk1 : (k : ℝ) ≤ 0 := by linarith [hq₁.1, hx.2]
        have hk2 : (-1 : ℝ) ≤ k := by linarith [hq₁.2, hx.1]
        have : k = 0 ∨ k = -1 := by
          have : k ≤ 0 := by exact_mod_cast hk1
          have : (-1 : ℤ) ≤ k := by exact_mod_cast hk2
          omega
        rcases this with rfl | rfl
        · have : x = x₁ + w := by push_cast at hk; linarith [hq₁.1, hx.2]
          simp [this, hw0.ne']
        · have : x = x₁ := by push_cast at hk; linarith [hq₁.2, hx.1]
          simp [this]
    · simp only [G, dif_neg h]
  have hQc : IsClosed Q :=
    (hU.union ((toFinite _).isClosed_biUnion fun k _ =>
      ((isCompact_Icc.prod isCompact_Icc).image (hb0.1 k).continuous).isClosed)).union
      ((isCompact_Icc.prod isCompact_Icc).image (hb0.1 i).continuous).isClosed
  set W : Set R3 := b i '' (Icc x₁ (x₁ + w) ×ˢ Icc (-1) 1) with hW
  have hK : IsCompact (Icc x₁ (x₁ + w) ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hWc : IsClosed W := (hK.image (hb0.1 i).continuous).isClosed
  have hcover : bandSet c ⊆ W ∪ Q := by
    intro p hp
    by_cases hpU : p ∈ U
    · exact Or.inr (Or.inl (Or.inl hpU))
    obtain ⟨k, s, t, ht, rfl⟩ := (hset ▸ ⟨hp, hpU⟩ : p ∈ bandSet b \ U).1
    rcases eq_or_ne k i with rfl | hk
    · have e : b k (x₁ + Int.fract (s - x₁), t) = b k (s, t) := by
        rw [show x₁ + Int.fract (s - x₁) = s + ((-⌊s - x₁⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring]
        exact apply_add_int_of_periodic (hb0.2.1 k) _ _ _
      have h0 := Int.fract_nonneg (s - x₁)
      have h1 := Int.fract_lt_one (s - x₁)
      rcases le_or_gt (Int.fract (s - x₁)) w with hfr | hfr
      · exact Or.inl ⟨_, ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, e⟩
      · exact Or.inr (Or.inr ⟨_, ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, e⟩)
    · refine Or.inr (Or.inl (Or.inr (mem_biUnion hk ⟨(Int.fract s, t), ⟨⟨Int.fract_nonneg s,
        (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩)))
      rw [show Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring]
      exact apply_add_int_of_periodic (hb0.2.1 k) _ _ _
  have hGc : ContinuousOn G (bandSet c) := by
    refine (ContinuousOn.union_of_isClosed ?_
      (continuousOn_const.congr hG1 : ContinuousOn G Q) hWc hQc).mono hcover
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨b i '' ((Icc x₁ (x₁ + w) ×ˢ Icc (-1) 1) ∩
      (fun q : ℝ × ℝ => Circle.exp (2 * π * ((q.1 - x₁) / w))) ⁻¹' C),
      ((hK.inter_right (hC.preimage (Circle.exp.continuous.comp (by fun_prop)))).image
        (hb0.1 i).continuous).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩⟩
      refine ⟨⟨(x, t), ⟨⟨hx, ht⟩, ?_⟩, rfl⟩, ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩
      show Circle.exp _ ∈ C
      rw [← hG x hx t (abs_le.2 ht)]
      exact hp
    · rintro ⟨⟨⟨x, t⟩, ⟨⟨hx, ht⟩, hp⟩, rfl⟩, -⟩
      refine ⟨?_, ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩
      show G (b i (x, t)) ∈ C
      rw [hG x hx t (abs_le.2 ht)]
      exact hp
  have hGb : ∀ y ∈ Icc (x₁ + w - 1) (x₁ + 1),
      G (core b i y) = Circle.exp (2 * π * clamp y) := by
    intro y hy
    rcases le_or_gt x₁ y with h1 | h1
    · rcases le_or_gt y (x₁ + w) with h2 | h2
      · rw [hclamp y ⟨h1, h2⟩]
        exact hG y ⟨h1, h2⟩ 0 (by simp)
      · rw [core, hG1 _ (Or.inr ⟨(y, 0), ⟨⟨h2.le, hy.2⟩, by norm_num, by norm_num⟩, rfl⟩)]
        have : 1 ≤ (y - x₁) / w := by rw [one_le_div hw0]; linarith
        simp [clamp, this]
    · rw [← (isFramed_band hb).periodic i y, core,
        hG1 _ (Or.inr ⟨(y + 1, 0), ⟨⟨by linarith [hy.1], by linarith⟩, by norm_num, by norm_num⟩,
          rfl⟩)]
      have : (y - x₁) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le
      simp [clamp, this]
  -- along the cores of bands with this point set the function turns forwards
  have key : ∀ {m' : ℕ} (c' : Fin m' → ℝ × ℝ → R3), IsBandFamily 𝓘(ℝ, R3) c' →
      bandSet c' = bandSet c → RunsAlong U c' b → ∀ (i' : Fin m'), ∃ (L : ℝ → ℝ) (k : ℤ),
        Continuous L ∧ (∀ u, Circle.exp (L u) = G (core c' i' u)) ∧
          (∀ u, L (u + 1) = L u + k * (2 * π)) ∧ Monotone L := by
    intro m' c' hc' hset' hrun' i'
    have hf' := isFramed_band hc'
    have hmem : ∀ u, core c' i' u ∈ bandSet c := fun u =>
      hset' ▸ ⟨i', u, 0, by simp, rfl⟩
    obtain ⟨k, L, hL, hLe, hLk⟩ := exists_hasDegree (γ := fun u => G (core c' i' u))
      (hGc.comp_continuous (hf'.contDiff i').continuous hmem) fun u => by rw [hf'.periodic i' u]
    replace hLe : ∀ u, Circle.exp (L u) = G (core c' i' u) := hLe
    refine ⟨L, k, hL, hLe, hLk, monotone_of_eventually_le hL fun s => ?_⟩
    have hconst : (∀ᶠ u in 𝓝 s, core c' i' u ∈ Q) → ∀ᶠ u in 𝓝 s, s ≤ u → L s ≤ L u := fun h => by
      filter_upwards [eventually_lift_eq hL.continuousAt (continuousAt_const (y := (0 : ℝ)))
        (h.mono fun u hu => by rw [hLe, hG1 _ hu, Circle.exp_zero])] with u hu _
      rw [hu]; simp
    by_cases hsU : core c' i' s ∈ U
    · refine hconst ?_
      filter_upwards [(hf'.contDiff i').continuous.continuousAt.eventually
        (hWc.isOpen_compl.mem_nhds (x := core c' i' s) (by
          rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, e⟩
          exact hout x hx t (abs_le.2 ht) (e ▸ hsU)))] with u hu
      exact (hcover (hmem u)).resolve_left hu
    obtain ⟨k', ε', ρ', hε', hρ', he'⟩ := hrun' i' s hsU
    obtain ⟨δ, hδ, θ, hθc, hθm, hθe, -⟩ :=
      hf'.exists_local_lift (isFramed_band hb) hε' hρ' he'
    have hnhds : Ioo (s - δ) (s + δ) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    rcases eq_or_ne k' i with rfl | hk'
    · set mθ := ⌊θ s - x₁⌋
      have hgc : ContinuousAt (fun u => θ u - mθ) s :=
        (hθc.continuousAt hnhds).sub continuousAt_const
      have h0 : θ s - mθ ∈ Ioo (x₁ + w - 1) (x₁ + 1) :=
        ⟨by linarith [Int.floor_le (θ s - x₁)], by linarith [Int.lt_floor_add_one (θ s - x₁)]⟩
      have hev : ∀ᶠ u in 𝓝 s, Circle.exp (L u) = Circle.exp (2 * π * clamp (θ u - mθ)) := by
        filter_upwards [hnhds, hgc.eventually (Ioo_mem_nhds h0.1 h0.2)] with u hu hu'
        rw [hLe, hθe u hu, ← hGb _ (Ioo_subset_Icc_self hu'),
          show θ u - mθ = θ u + ((-mθ : ℤ) : ℝ) by push_cast; ring]
        exact congrArg G (apply_add_int_of_periodic (hb0.2.1 k') _ _ _).symm
      filter_upwards [hnhds, eventually_lift_eq hL.continuousAt
        (continuousAt_const.mul (hclampc.continuousAt.comp hgc)) hev] with u hu hu' hsu
      have := hclampm (show θ s - mθ ≤ θ u - mθ by
        linarith [hθm.monotoneOn ⟨by linarith, by linarith⟩ hu hsu])
      rw [hu']
      show L s ≤ 2 * π * clamp (θ u - mθ) + (L s - 2 * π * clamp (θ s - mθ))
      linarith [mul_le_mul_of_nonneg_left this Real.two_pi_pos.le]
    · refine hconst ?_
      filter_upwards [hnhds] with u hu
      refine Or.inl (Or.inr (mem_biUnion hk' ⟨(Int.fract (θ u), 0), ⟨⟨Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, by norm_num, by norm_num⟩, ?_⟩))
      rw [hθe u hu, show Int.fract (θ u) = θ u + ((-⌊θ u⌋ : ℤ) : ℝ) by
        rw [Int.fract]; push_cast; ring]
      exact apply_add_int_of_periodic (hb0.2.1 k') _ _ _
  refine ⟨G, hGc, ?_, fun c' hc' hset' hrun' i' => ?_⟩
  swap
  · obtain ⟨L, k, hL, hLe, hLk, hm⟩ := key c' hc' hset' hrun' i'
    refine ⟨k, ?_, L, hL, hLe, hLk⟩
    have := hm (show (0 : ℝ) ≤ 0 + 1 by norm_num)
    rw [hLk] at this
    exact_mod_cast show (0 : ℝ) ≤ k by nlinarith [Real.pi_pos]
  obtain ⟨L, k, hL, hLe, hLk, hm⟩ := key c hc rfl hrun j
  have h01 := hm (show (0 : ℝ) ≤ 0 + 1 by norm_num)
  rw [hLk] at h01
  have hk0 : 0 ≤ k := by exact_mod_cast show (0 : ℝ) ≤ k by nlinarith [Real.pi_pos]
  refine ⟨k, lt_of_le_of_ne hk0 fun hk => ?_, L, hL, hLe, hLk⟩
  subst hk
  have hp : Periodic L 1 := fun u => by simpa using hLk u
  obtain ⟨δ, hδ, θ, hθc, hθm, hθe, -⟩ :=
    (isFramed_band hc).exists_local_lift (isFramed_band hb) hε hρ he
  have hs : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨-, -, l, hl⟩ := hb0.2.2.2 i i _ 0 x₀ 0 (by simp) (by simp)
    ((hθe s₀ hs).symm.trans hx₀.symm)
  have hcont : ContinuousAt (fun u => θ u + l) s₀ :=
    (hθc.continuousAt (Ioo_mem_nhds hs.1 hs.2)).add continuousAt_const
  have hev := hcont.eventually (Ioo_mem_nhds (a := x₁) (b := x₁ + w)
    (show x₁ < θ s₀ + l by rw [← hl]; simp only [hx₁]; linarith)
    (show θ s₀ + l < x₁ + w by rw [← hl]; simp only [hx₁]; linarith))
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 (hev.and (Ioo_mem_nhds hs.1 hs.2))
  set u := s₀ + η / 2
  obtain ⟨hu, huδ⟩ := hηball (y := u) (by
    rw [Real.dist_eq, abs_of_pos (by simp only [u]; linarith)]; simp only [u]; linarith)
  have hval : ∀ r ∈ Ioo (s₀ - δ) (s₀ + δ), θ r + l ∈ Icc x₁ (x₁ + w) →
      Circle.exp (L r) = Circle.exp (2 * π * ((θ r + l - x₁) / w)) := fun r hr hr' => by
    rw [hLe, hθe r hr, ← hG _ hr' 0 (by simp), apply_add_int_of_periodic (hb0.2.1 i)]
    rfl
  have hLeq : L u = L s₀ := by
    have e : ∀ r, L (r + ((⌈u - s₀⌉ : ℤ) : ℝ)) = L r := fun r => by
      simpa using hp.int_mul ⌈u - s₀⌉ r
    refine le_antisymm ?_ (hm (by simp only [u]; linarith))
    rw [← e s₀]
    exact hm (by linarith [Int.le_ceil (u - s₀)])
  have h2 := hval u huδ (Ioo_subset_Icc_self hu)
  have h3 := hval s₀ hs (by rw [← hl]; simp only [hx₁]; constructor <;> linarith)
  rw [hLeq, h3, ← hl] at h2
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 h2
  have hlt := hθm hs huδ (show s₀ < u by simp only [u]; linarith)
  have e1 : (x₀ - x₁) / w - (θ u + l - x₁) / w = a := by
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    linarith
  rw [← sub_div, div_eq_iff hw0.ne'] at e1
  have hx : x₀ < θ u + l := by linarith
  have ha1 : (a : ℝ) * w < 0 := by linarith
  have ha2 : -w < (a : ℝ) * w := by simp only [hx₁] at hu; linarith [hu.2]
  have : (a : ℝ) < 0 := by nlinarith
  have : (-1 : ℝ) < a := by nlinarith
  have h4 : a < 0 := by exact_mod_cast ‹(a : ℝ) < 0›
  have h5 : (-1 : ℤ) < a := by exact_mod_cast this
  omega

end SpaceValue

end Homfly
