/-
A path splitting the bad pair and the shifts at the pair give corresponding values.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Margins
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation

/-!
# A splitting path and the shifts

Let a path through a ball raise its positive tangency on the level `c` and lower the negative one
by the parameter. Shifts at the tangencies by `σ`, upwards at the positive and downwards at the
negative one, then correspond to the ball at parameter `u` of the same sign, both small.

## Main definitions and results

* `HandleCalculus.Gamma4.IsSplitting`
* `HandleCalculus.Gamma4.IsSplitting.sameValue_shift`
* `HandleCalculus.Gamma4.IsSplitting.sameValue_of_still`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Shifts starting at the identity keep the orientation. -/
theorem isPositive_shift {T : Finset (ℂ × ℝ)} {V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hV : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2)
    (hVi : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => (V q.1).symm q.2) (hV0 : ∀ p, V 0 p = p)
    (s : T → ℝ) : IsPositive (V s) := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 • s := contDiff_fst.smul contDiff_const
  simpa using isPositive_of_path_refl (Q := fun a => V (a • s))
    ⟨hV.comp (hs.prodMk contDiff_snd), hVi.comp (hs.prodMk contDiff_snd)⟩
    (by simpa using hV0) 1

/-- The path is a path of markings whose first ball has on the level `c` at most a positive
tangency at `x` and a negative one at `y`, and no further pair of opposite signs on one height;
for small times the tangencies near the level are moved from it by the time, according to their
signs. -/
structure IsSplitting (Ω : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (G : Finset ℝ) (η c : ℝ)
    (x y : ℂ × ℝ) : Prop where
  isDiffeoPath : IsDiffeoPath Ω
  isPositive : ∀ t, IsPositive (Ω t)
  finite : {z | ∃ τ, IsTangency (Ω 0 '' unitBall) z τ}.Finite
  margin : IsMargin G η (Ω 0 '' unitBall)
  gap_mid : ∀ a ∈ G, η < |a - c|
  two_mul_le_mid : ∀ z τ, IsTangency (Ω 0 '' unitBall) z τ → z.2 ≠ c → 2 * η ≤ |z.2 - c|
  sign : ∀ z τ, IsTangency (Ω 0 '' unitBall) z τ → z.2 = c →
    (0 < τ ∧ z = x) ∨ (τ < 0 ∧ z = y)
  same : ∀ i τ j υ, IsTangency (Ω 0 '' unitBall) i τ → IsTangency (Ω 0 '' unitBall) j υ →
    i.2 = j.2 → τ * υ < 0 → i.2 = c
  split : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z τ, IsTangency (Ω u '' unitBall) z τ → |z.2 - c| < η →
    (0 < τ ∧ z.2 = c + u) ∨ (τ < 0 ∧ z.2 = c - u)

namespace IsSplitting

variable {Ω : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {G : Finset ℝ} {η c : ℝ} {x y : ℂ × ℝ}

/-- The levels with `c` are valid when the tangencies are split. -/
theorem isValid_of_near (h : IsSplitting Ω G η c x y) {B' : Set (ℂ × ℝ)} {w : ℝ} (hw : w ≠ 0)
    (hwη : |w| < η)
    (hnear : ∀ z τ, IsTangency B' z τ → ∃ i τi, IsTangency (Ω 0 '' unitBall) i τi ∧ 0 < τi * τ ∧
      |z.2 - i.2| < η ∧ (i.2 = c → (0 < τ → z.2 = c + w) ∧ (τ < 0 → z.2 = c - w))) :
    IsValid (insert c G) B' := by
  refine h.margin.isValid_of_shifted h.same (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
    hw (fun a ha => ?_) hnear
  rcases Finset.mem_insert.1 ha with rfl | ha
  · refine ⟨.inl rfl, fun i τ hi hic => ?_⟩
    rw [abs_sub_comm]
    linarith [h.two_mul_le_mid i τ hi hic, h.margin.pos]
  · exact ⟨.inr (hwη.trans (h.gap_mid a ha)), fun i τ hi _ => (h.margin.gap a ha i τ hi).le⟩

/-- A path whose first ball has only some of these tangencies and which splits them alike. -/
theorem congr (h : IsSplitting Ω G η c x y) {Q : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hQ : IsDiffeoPath Q) (hpos : ∀ t, Gamma4.IsPositive (Q t))
    (hsub : ∀ z τ, IsTangency (Q 0 '' unitBall) z τ →
      ∃ τ', IsTangency (Ω 0 '' unitBall) z τ' ∧ 0 < τ' * τ)
    (hsplit : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z τ, IsTangency (Q u '' unitBall) z τ → |z.2 - c| < η →
      (0 < τ ∧ z.2 = c + u) ∨ (τ < 0 ∧ z.2 = c - u)) :
    IsSplitting Q G η c x y where
  isDiffeoPath := hQ
  isPositive := hpos
  finite := h.finite.subset fun _ ⟨τ, hz⟩ => let ⟨τ', hz', _⟩ := hsub _ τ hz; ⟨τ', hz'⟩
  margin := h.margin.mono fun z τ hz => let ⟨τ', hz', _⟩ := hsub z τ hz; ⟨τ', hz'⟩
  gap_mid := h.gap_mid
  two_mul_le_mid z τ hz hzc :=
    let ⟨τ', hz', _⟩ := hsub z τ hz; h.two_mul_le_mid z τ' hz' hzc
  sign z τ hz hzc := by
    obtain ⟨τ', hz', hpm⟩ := hsub z τ hz
    exact (h.sign z τ' hz' hzc).imp
      (fun e => ⟨(mul_pos_iff_of_pos_left e.1).1 hpm, e.2⟩)
      fun e => ⟨neg_of_mul_pos_right hpm e.1.le, e.2⟩
  same i τ j υ hi hj hij hneg := by
    obtain ⟨τ', hi', hτ⟩ := hsub i τ hi
    obtain ⟨υ', hj', hυ⟩ := hsub j υ hj
    exact h.same i τ' j υ' hi' hj' hij (by nlinarith [_root_.mul_pos hτ hυ])
  split := hsplit

/-- A splitting path followed by a diffeomorphism keeping the heights splits the images. -/
theorem image (h : IsSplitting Ω G η c x y) {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hL : ∀ p, (L p).2 = p.2) (hpos : Gamma4.IsPositive L) :
    IsSplitting (fun t => (Ω t).trans L) G η c (L x) (L y) := by
  have key : ∀ {t z τ}, IsTangency ((Ω t).trans L '' unitBall) z τ →
      IsTangency (Ω t '' unitBall) (L.symm z) τ := fun hz =>
    isTangency_of_image_of_height hL (by rwa [← image_trans])
  have hs := symm_snd_of_height hL
  have e : ∀ z, L (L.symm z) = z := L.apply_symm_apply
  refine ⟨h.isDiffeoPath.trans_const L, fun t => (h.isPositive t).trans hpos,
    (h.finite.image L).subset fun z ⟨τ, hz⟩ => ⟨L.symm z, ⟨τ, key hz⟩, e z⟩,
    by rw [image_trans]; exact h.margin.image hL, h.gap_mid, fun z τ hz hzc => ?_,
    fun z τ hz hzc => ?_, fun i τ j υ hi hj hij hneg => ?_, ?_⟩
  · rw [← hs z] at hzc ⊢
    exact h.two_mul_le_mid _ τ (key hz) hzc
  · exact (h.sign _ τ (key hz) ((hs z).trans hzc)).imp
      (fun e' => ⟨e'.1, by rw [← e z, e'.2]⟩) fun e' => ⟨e'.1, by rw [← e z, e'.2]⟩
  · rw [← hs i]
    exact h.same _ τ _ υ (key hi) (key hj) (by rw [hs, hs]; exact hij) hneg
  · filter_upwards [h.split] with u hu z τ hz hzc
    rw [← hs z] at hzc ⊢
    exact hu _ τ (key hz) hzc

/-- For small nonzero times the levels with `c` are valid. -/
theorem eventually_isValid (h : IsSplitting Ω G η c x y) :
    ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → IsValid (insert c G) (Ω u '' unitBall) := by
  filter_upwards [h.split, eventually_near_signs h.isDiffeoPath h.finite h.margin.pos,
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const h.margin.pos]
    with u hsp hnear hu hu0
  refine h.isValid_of_near hu0 hu fun z τ hz => ?_
  obtain ⟨i, τi, hi, hzi, hsign⟩ := hnear z τ hz
  have hd : |z.2 - i.2| < η := lt_of_le_of_lt (by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _) hzi
  refine ⟨i, τi, hi, hsign, hd, fun hic => ?_⟩
  rcases hsp z τ hz (hic ▸ hd) with ⟨hp, e⟩ | ⟨hn, e⟩
  · exact ⟨fun _ => e, fun hn => absurd hp hn.not_gt⟩
  · exact ⟨fun hp => absurd hp hn.not_gt, fun _ => e⟩

/-- **The path and the shifts correspond.** -/
theorem sameValue_shift (h : IsSplitting Ω G η c x y) {T : Finset (ℂ × ℝ)}
    (hT : ∀ i τ, IsTangency (Ω 0 '' unitBall) i τ → i ∈ T)
    {V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hV : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2)
    (hVi : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => (V q.1).symm q.2) (hV0 : ∀ p, V 0 p = p)
    {r : ℝ} (hr : 0 < r)
    (hshift : ∀ s : T → ℝ, ‖s‖ ≤ r → ∀ i : T, ∀ p, dist p (i : ℂ × ℝ) ≤ r →
      V s p = (p.1, p.2 + s i))
    {v : T → ℝ} (hv : ∀ i : T, ((i : ℂ × ℝ) = x → v i = 1) ∧ ((i : ℂ × ℝ) = y → v i = -1)) :
    ∃ ε > 0, ∀ u σ : ℝ, |u| < ε → |σ| < ε → 0 < u * σ →
      SameValue (Ω u) ((Ω 0).trans (V (σ • v))) ∧
        IsValid (insert c G) ((Ω 0).trans (V (σ • v)) '' unitBall) := by
  obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ > 0, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ < dist i j := by
    have h0 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * R < dist i j :=
      T.eventually_all.2 fun i _ => T.eventually_all.2 fun j _ => by
        by_cases hij : i = j
        · exact .of_forall fun _ h => absurd hij h
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (dist_pos.2 hij)))]
            with R hR _
          linarith
    obtain ⟨R, hR, hR0⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨R, hR0, hR⟩
  set e := min (η / 3) ρ
  have he : 0 < e := lt_min (by linarith [h.margin.pos]) hρ
  have hsh := eventually_shift_tangency h.isDiffeoPath hV hVi hV0 hr hshift (t₀ := 0)
    hT he
  have hmap : Continuous fun q : ℝ × ℝ => (q.1, q.2 • v) :=
    continuous_fst.prodMk (continuous_snd.smul continuous_const)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.1 + q.2 ≠ 0 →
      IsValid (insert c G) ((Ω q.1).trans (V (q.2 • v)) '' unitBall) := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), |q.1 + q.2| < η ∧ ‖q.2 • v‖ < η / 3 :=
      (((continuous_fst.add continuous_snd).abs.tendsto' ((0 : ℝ), (0 : ℝ)) 0
          (by simp)).eventually_lt_const h.margin.pos).and
        (((continuous_snd.smul continuous_const).norm.tendsto' ((0 : ℝ), (0 : ℝ)) 0
          (by simp)).eventually_lt_const (by linarith [h.margin.pos]))
    filter_upwards [h1, (hmap.tendsto' (0, 0) (0, 0) (by simp)).eventually hsh,
      (continuous_fst.tendsto' ((0 : ℝ), (0 : ℝ)) 0 rfl).eventually h.split,
      (continuous_fst.tendsto' ((0 : ℝ), (0 : ℝ)) 0 rfl).eventually
        (eventually_near_signs h.isDiffeoPath h.finite he)] with q ⟨hqw, hqv⟩ hq hsp hnear hne
    refine h.isValid_of_near hne hqw fun z τ hz => ?_
    obtain ⟨i, p, hpi, hp, rfl⟩ := hq z τ hz
    obtain ⟨j, τj, hj, hpj, hsign⟩ := hnear p τ hp
    obtain rfl : (i : ℂ × ℝ) = j := by_contra fun hne => by
      have := hρT i i.2 j (hT j τj hj) hne
      linarith [dist_triangle_left (i : ℂ × ℝ) j p, min_le_right (η / 3) ρ]
    have hd : |p.2 - (i : ℂ × ℝ).2| < η / 3 := lt_of_le_of_lt (by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _) (hpj.trans_le (min_le_left _ _))
    have hvi : |(q.2 • v) i| < η / 3 := (norm_le_pi_norm (q.2 • v) i).trans_lt hqv
    refine ⟨i, τj, hj, hsign, ?_, fun hic => ?_⟩
    · show |p.2 + (q.2 • v) i - (i : ℂ × ℝ).2| < η
      rw [add_sub_right_comm]
      linarith [abs_add_le (p.2 - (i : ℂ × ℝ).2) ((q.2 • v) i), h.margin.pos]
    · have hpc : |p.2 - c| < η := by rw [← hic]; linarith [h.margin.pos]
      have hsg := h.sign i τj hj hic
      rcases hsp p τ hp hpc with ⟨hpos, e⟩ | ⟨hneg, e⟩
      · have hv1 := (hv i).1 (hsg.resolve_right fun e' =>
          ((mul_pos_iff_of_pos_right hpos).1 hsign).not_gt e'.1).2
        refine ⟨fun _ => ?_, fun hn => absurd hpos hn.not_gt⟩
        show p.2 + (q.2 • v) i = c + (q.1 + q.2)
        rw [Pi.smul_apply, smul_eq_mul, hv1, e]
        ring
      · have hv1 := (hv i).2 (hsg.resolve_left fun e' =>
          (neg_of_mul_pos_left hsign hneg.le).not_gt e'.1).2
        refine ⟨fun hp' => absurd hp' hneg.not_gt, fun _ => ?_⟩
        show p.2 + (q.2 • v) i = c - (q.1 + q.2)
        rw [Pi.smul_apply, smul_eq_mul, hv1, e]
        ring
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun u σ hu hσ huσ => ?_⟩
  let P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun s => (Ω ((1 - s) * u)).trans (V ((s * σ) • v))
  have hc1 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (q.1 * σ) • v :=
    (contDiff_fst.mul contDiff_const).smul contDiff_const
  have hP : IsDiffeoPath P :=
    (h.isDiffeoPath.reparam ((contDiff_const.sub contDiff_id).mul contDiff_const)).trans
      ⟨hV.comp (hc1.prodMk contDiff_snd), hVi.comp (hc1.prodMk contDiff_snd)⟩
  have e0 : P 0 = Ω u := Diffeomorph.ext fun p => by
    show V ((0 * σ) • v) (Ω ((1 - 0) * u) p) = Ω u p
    simp [hV0]
  have e1 : P 1 = (Ω 0).trans (V (σ • v)) := by simp [P]
  have hPv : ∀ s ∈ Icc (0 : ℝ) 1, IsValid (insert c G) (P s '' unitBall) := fun s hs => by
    refine hball (y := ((1 - s) * u, s * σ)) ?_ ?_
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul,
        abs_mul,
        abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans_lt hu,
        (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hσ⟩
    · intro h0
      have h0' : (1 - s) * u + s * σ = 0 := h0
      have h1 : 0 ≤ (1 - s) * (u * u) :=
        mul_nonneg (sub_nonneg.2 hs.2) (mul_self_nonneg u)
      have h2 : (1 - s) * (u * u) + s * (u * σ) = 0 := by linear_combination u * h0'
      rcases hs.1.eq_or_lt with e | hs0
      · subst e
        simp [left_ne_zero_of_mul huσ.ne'] at h2
      · linarith [mul_pos hs0 huσ]
  have := SameValue.of_path hP
    (fun s => IsPositive.of_path hP (s := 0) (by rw [e0]; exact h.isPositive u) s) hPv
  rw [e0, e1] at this
  exact ⟨this, e1 ▸ hPv 1 (right_mem_Icc.2 zero_le_one)⟩

/-- **Shifts of a resting pair**: along a path on which no tangency moves, the shifts at the two
points correspond. -/
theorem sameValue_of_still (h : IsSplitting Ω G η c x y)
    {P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hP : IsDiffeoPath P) (hpos : ∀ t, Gamma4.IsPositive (P t))
    (hstill : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z τ, IsTangency (P s '' unitBall) z τ →
      ∃ τ', IsTangency (Ω 0 '' unitBall) z τ' ∧ 0 < τ' * τ)
    {T : Finset (ℂ × ℝ)} (hT : ∀ i τ, IsTangency (Ω 0 '' unitBall) i τ → i ∈ T)
    {V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hV : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2)
    (hVi : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => (V q.1).symm q.2) (hV0 : ∀ p, V 0 p = p)
    {r : ℝ} (hr : 0 < r)
    (hshift : ∀ s : T → ℝ, ‖s‖ ≤ r → ∀ i : T, ∀ p, dist p (i : ℂ × ℝ) ≤ r →
      V s p = (p.1, p.2 + s i))
    {v : T → ℝ} (hv : ∀ i : T, ((i : ℂ × ℝ) = x → v i = 1) ∧ ((i : ℂ × ℝ) = y → v i = -1)) :
    ∃ ε > 0, ∀ σ : ℝ, σ ≠ 0 → |σ| < ε →
      SameValue ((P 0).trans (V (σ • v))) ((P 1).trans (V (σ • v))) ∧
        IsValid (insert c G) ((P 1).trans (V (σ • v)) '' unitBall) := by
  obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ > 0, ∀ i ∈ T, ∀ j ∈ T, dist i j < ρ → i = j := by
    have h0 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ i ∈ T, ∀ j ∈ T, dist i j < R → i = j :=
      T.eventually_all.2 fun i _ => T.eventually_all.2 fun j _ => by
        by_cases hij : i = j
        · exact .of_forall fun _ _ => hij
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (dist_pos.2 hij))] with R hR hd
          exact absurd hd hR.le.not_gt
    obtain ⟨R, hR, hR0⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨R, hR0, hR⟩
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), q.2 ∈ Icc (0 : ℝ) 1 → q.1 ≠ 0 →
      IsValid (insert c G) ((P q.2).trans (V (q.1 • v)) '' unitBall) := fun t ht => by
    have hsh := eventually_shift_tangency hP hV hVi hV0 hr hshift (t₀ := t)
      (fun z τ hz => let ⟨τ', hz', _⟩ := hstill t ht z τ hz; hT z τ' hz') hρ
    have hc : Continuous fun q : ℝ × ℝ => (q.2, q.1 • v) :=
      continuous_snd.prodMk (continuous_fst.smul continuous_const)
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), |q.1| < η ∧ ‖q.1 • v‖ < η :=
      ((continuous_fst.abs.tendsto' ((0 : ℝ), t) 0 (by simp)).eventually_lt_const h.margin.pos).and
        (((continuous_fst.smul continuous_const).norm.tendsto' ((0 : ℝ), t) 0
          (by simp)).eventually_lt_const h.margin.pos)
    filter_upwards [(hc.tendsto' ((0 : ℝ), t) (t, 0) (by simp)).eventually hsh, h1]
      with q hq ⟨hqw, hqv⟩ hqI hne
    refine h.isValid_of_near hne hqw fun z τ hz => ?_
    obtain ⟨i, p, hpi, hp, rfl⟩ := hq z τ hz
    obtain ⟨τ', hp', hsign⟩ := hstill q.2 hqI p τ hp
    obtain rfl : p = (i : ℂ × ℝ) := hρT p (hT p τ' hp') i i.2 hpi
    refine ⟨i, τ', hp', hsign, ?_, fun hic => ?_⟩
    · show |(i : ℂ × ℝ).2 + (q.1 • v) i - (i : ℂ × ℝ).2| < η
      rw [add_sub_cancel_left]
      exact (norm_le_pi_norm (q.1 • v) i).trans_lt hqv
    · have hsg := h.sign i τ' hp' hic
      refine ⟨fun hτ => ?_, fun hτ => ?_⟩
      · have hv1 := (hv i).1 (hsg.resolve_right fun e' =>
          ((mul_pos_iff_of_pos_right hτ).1 hsign).not_gt e'.1).2
        show (i : ℂ × ℝ).2 + (q.1 • v) i = c + q.1
        simp [hic, hv1]
      · have hv1 := (hv i).2 (hsg.resolve_left fun e' =>
          (neg_of_mul_pos_left hsign hτ.le).not_gt e'.1).2
        show (i : ℂ × ℝ).2 + (q.1 • v) i = c - q.1
        simp [hic, hv1, sub_eq_add_neg]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun a t => t ∈ Icc (0 : ℝ) 1 → a ≠ 0 →
        IsValid (insert c G) ((P t).trans (V (a • v)) '' unitBall)) hev)
  refine ⟨ε, hε, fun σ hσ hσε => ?_⟩
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, IsValid (insert c G) ((P s).trans (V (σ • v)) '' unitBall) :=
    fun s hs => hball (y := σ) (by rwa [dist_zero_right]) s hs hs hσ
  exact ⟨SameValue.of_path (hP.trans_const _)
    (fun s => (hpos s).trans (isPositive_shift hV hVi hV0 _)) hval,
    hval 1 (right_mem_Icc.2 zero_le_one)⟩

end IsSplitting

end HandleCalculus.Gamma4

end
