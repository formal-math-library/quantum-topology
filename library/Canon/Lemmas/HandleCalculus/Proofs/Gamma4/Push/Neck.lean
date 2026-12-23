/-
The pocket next to the neck, and squeezing the neck to the cap.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Squeeze
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Sides

/-!
# The pocket next to the neck

Above height `-3` a pocket is, in the chart of its cut, the solid cylinder under the cap, as the
puck is. A vertical flow towards the cap, keeping both sides of it, carries the neck, also
lengthened downwards, into any neighbourhood of the zeros of the gap in it.

## Main definitions and results

* `HandleCalculus.Gamma4.capGap`, `HandleCalculus.Gamma4.neckRegion`
* `HandleCalculus.Gamma4.mem_puckBall_iff_capGap`, `HandleCalculus.Gamma4.Cut.Splits.mem_iff_capGap`
* `HandleCalculus.Gamma4.exists_neckSqueeze`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm capProfile cylinder capAbove cutBox roundBall roundSphere)

/-- The defining function of the cap above the pocket and the cylinder below it. -/
def capGap (p : ℂ × ℝ) : ℝ := ‖p.1‖ ^ 2 - capProfile (p.2 + 2)

/-- The region about the neck and the top of the pocket. -/
def neckRegion (κ : ℝ) : Set (ℂ × ℝ) := ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-3 : ℝ) 5

/-- It is smooth. -/
theorem contDiff_capGap : ContDiff ℝ ∞ capGap :=
  (contDiff_fst.norm_sq ℝ).sub
    (Canon.Alexander.contDiff_capProfile.comp (contDiff_snd.add contDiff_const))

/-- From height `-1` up the gap is not negative. -/
theorem capGap_nonneg {p : ℂ × ℝ} (h : -1 ≤ p.2) : 0 ≤ capGap p := by
  have h1 : capProfile (p.2 + 2) ≤ 0 := by
    rw [Canon.Alexander.capProfile_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Canon.Alexander.capFactor_pos _).le
  exact sub_nonneg.2 (h1.trans (sq_nonneg _))

/-- Near the neck the puck is where the gap is not positive. -/
theorem mem_puckBall_iff_capGap {κ : ℝ} {p : ℂ × ℝ} (hp : p ∈ neckRegion κ) :
    p ∈ puckBall ↔ capGap p ≤ 0 := by
  have h1 : capProfile (-3 - p.2) = 1 :=
    Canon.Alexander.capProfile_of_nonpos (by linarith [hp.2.1])
  constructor
  · rintro ⟨-, h⟩
    rw [h1, one_mul] at h
    exact sub_nonpos.2 h
  · intro h
    refine ⟨⟨by linarith [hp.2.1], not_lt.1 fun hlt => ?_⟩, by
      rw [h1, one_mul]; exact sub_nonpos.1 h⟩
    have h2 : capProfile (p.2 + 2) < 0 := by
      rw [Canon.Alexander.capProfile_eq_mul]
      exact mul_neg_of_neg_of_pos (by linarith) (Canon.Alexander.capFactor_pos _)
    simp only [capGap] at h
    linarith [sq_nonneg ‖p.1‖]

/-- A ball is the closure of its inside. -/
theorem IsBall.frontier_subset_closure_interior {B : Set (ℂ × ℝ)} (h : IsBall B) :
    frontier B ⊆ closure (interior B) := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [frontier_image, interior_image]
  rintro _ ⟨u, hu, rfl⟩
  refine image_closure_subset_closure_image φ.continuous ⟨u, ?_, rfl⟩
  have hc : Continuous fun s : ℝ => s • u := continuous_id.smul continuous_const
  refine mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ))
    (hf := (hc.tendsto' 1 u (one_smul ℝ u)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
  have hu' : sqNorm u = 1 := hu
  show sqNorm (s • u) < 1
  simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow,
    Real.norm_eq_abs, sq_abs] at hu' ⊢
  rw [← mul_add, hu', mul_one]
  exact (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)

/-- Where the gap is negative the region is connected. -/
theorem isPreconnected_capGap_neg (κ : ℝ) :
    IsPreconnected {p | p ∈ neckRegion κ ∧ capGap p < 0} := by
  refine isPreconnected_of_forall ((0 : ℂ), (-5 / 2 : ℝ)) fun p hp => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  obtain ⟨x, z⟩ := p
  have hz : z < -1 := not_le.1 fun h => h3.not_ge (capGap_nonneg h)
  refine ⟨(fun s : ℝ => (s • x, z)) '' Icc 0 1 ∪ (fun w : ℝ => ((0 : ℂ), w)) '' uIcc z (-5 / 2),
    ?_, Or.inr ⟨_, right_mem_uIcc, rfl⟩, Or.inl ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩,
    (isPreconnected_Icc.image _ (by fun_prop)).union' ⟨(0, z), ⟨0, left_mem_Icc.2 zero_le_one,
      by simp⟩, z, left_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ (by fun_prop))⟩
  rintro q (⟨s, hs, rfl⟩ | ⟨w, hw, rfl⟩)
  · have hn : ‖s • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg x) hs.2
    refine ⟨⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hn (mem_ball_zero_iff.1 h1)), h2⟩, ?_⟩
    simp only [capGap] at h3 ⊢
    linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  · have hw' : w ∈ Ioo (-3 : ℝ) (-1) :=
      ordConnected_Ioo.uIcc_subset ⟨h2.1, hz⟩ (by constructor <;> norm_num) hw
    refine ⟨⟨mem_ball_zero_iff.2 ?_, hw'.1, by linarith [hw'.2]⟩, ?_⟩
    · simpa using lt_of_le_of_lt (norm_nonneg x) (mem_ball_zero_iff.1 h1)
    · have : 0 < capProfile (w + 2) := by
        rw [Canon.Alexander.capProfile_eq_mul]
        exact mul_pos (by linarith [hw'.2]) (Canon.Alexander.capFactor_pos _)
      simp only [capGap, norm_zero]
      linarith

/-- Where the gap is positive the region is connected. -/
theorem isPreconnected_capGap_pos {κ : ℝ} (hκ : 0 < κ) :
    IsPreconnected {p | p ∈ neckRegion κ ∧ 0 < capGap p} := by
  refine isPreconnected_of_forall (0 : ℂ × ℝ) fun p hp => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  obtain ⟨x, z⟩ := p
  have hx1 : ‖x‖ < 1 + κ := mem_ball_zero_iff.1 h1
  have hz5 : ∀ {w : ℝ}, w ∈ uIcc z 0 → w ∈ Ioo (-3 : ℝ) 5 := fun hw =>
    ordConnected_Ioo.uIcc_subset h2 (by constructor <;> norm_num) hw
  have hpos : ∀ {w : ℝ}, -1 < w → ∀ y : ℂ, 0 < capGap (y, w) := fun {w} hw y => by
    have : capProfile (w + 2) < 0 := by
      rw [Canon.Alexander.capProfile_eq_mul]
      exact mul_neg_of_neg_of_pos (by linarith) (Canon.Alexander.capFactor_pos _)
    simp only [capGap]
    linarith [sq_nonneg ‖y‖]
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : -1 < z := not_le.1 fun h => by
      have : 0 ≤ capProfile (z + 2) := by
        rw [Canon.Alexander.capProfile_eq_mul]
        exact mul_nonneg (by linarith) (Canon.Alexander.capFactor_pos _).le
      simp only [capGap, norm_zero] at h3
      linarith
    refine ⟨(fun w : ℝ => ((0 : ℂ), w)) '' uIcc z 0, ?_, ⟨0, right_mem_uIcc, rfl⟩,
      ⟨z, left_mem_uIcc, rfl⟩, isPreconnected_uIcc.image _ (by fun_prop)⟩
    rintro q ⟨w, hw, rfl⟩
    exact ⟨⟨mem_ball_zero_iff.2 (by simp; linarith), hz5 hw⟩,
      hpos (ordConnected_Ioi.uIcc_subset hz (show (0 : ℝ) ∈ Ioi (-1) by norm_num) hw) 0⟩
  -- out to a wide cylinder, along it, and in
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set m : ℝ := max ‖x‖ (1 + κ / 2) / ‖x‖
  have hm1 : 1 ≤ m := (one_le_div hx0).2 (le_max_left _ _)
  have hmx : m * ‖x‖ = max ‖x‖ (1 + κ / 2) := div_mul_cancel₀ _ hx0.ne'
  have hmlt : m * ‖x‖ < 1 + κ := hmx ▸ max_lt hx1 (by linarith)
  have hn : ∀ {s : ℝ}, 0 ≤ s → ‖s • x‖ = s * ‖x‖ := fun hs => by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hA : IsPreconnected ((fun s : ℝ => (s • x, z)) '' Icc 1 m ∪
      (fun w : ℝ => (m • x, w)) '' uIcc z 0) :=
    (isPreconnected_Icc.image _ (by fun_prop)).union' ⟨(m • x, z), ⟨m, right_mem_Icc.2 hm1, rfl⟩,
      z, left_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ (by fun_prop))
  have hB : IsPreconnected ((fun s : ℝ => (s • x, (0 : ℝ))) '' Icc 0 m) :=
    isPreconnected_Icc.image _ (by fun_prop)
  refine ⟨(fun s : ℝ => (s • x, z)) '' Icc 1 m ∪ (fun w : ℝ => (m • x, w)) '' uIcc z 0 ∪
      (fun s : ℝ => (s • x, (0 : ℝ))) '' Icc 0 m, ?_,
    Or.inr ⟨0, left_mem_Icc.2 (by linarith), by simp⟩,
    Or.inl (Or.inl ⟨1, left_mem_Icc.2 hm1, by simp⟩),
    hA.union' ⟨(m • x, 0), Or.inr ⟨0, right_mem_uIcc, rfl⟩, m, right_mem_Icc.2 (by linarith),
      rfl⟩ hB⟩
  rintro q ((⟨s, hs, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨s, hs, rfl⟩)
  · have hs0 : 0 ≤ s := by linarith [hs.1]
    refine ⟨⟨mem_ball_zero_iff.2 ?_, h2⟩, ?_⟩
    · rw [hn hs0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 hx0.le) hmlt
    · simp only [capGap, hn hs0] at h3 ⊢
      nlinarith [mul_le_mul_of_nonneg_right hs.1 hx0.le]
  · have hm0 : 0 ≤ m := by linarith
    refine ⟨⟨mem_ball_zero_iff.2 (by rw [hn hm0]; exact hmlt), hz5 hw⟩, ?_⟩
    simp only [capGap, hn hm0, hmx]
    have h4 : 1 + κ / 2 ≤ max ‖x‖ (1 + κ / 2) := le_max_right _ _
    nlinarith [Canon.Alexander.capProfile_le_one (w + 2), pow_le_pow_left₀ (by linarith) h4 2]
  · refine ⟨⟨mem_ball_zero_iff.2 ?_, by norm_num, by norm_num⟩, hpos (by norm_num) _⟩
    rw [hn hs.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 hx0.le) hmlt

/-- **Near the neck the pocket is where the gap is not positive.** -/
theorem Cut.Splits.mem_iff_capGap {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} (h : c.Splits B B₁ B₂) :
    ∃ κ, 0 < κ ∧ ∀ p ∈ neckRegion κ, c.map p ∈ B₁ ↔ capGap p ≤ 0 := by
  obtain ⟨-, hB₁, -, h0, κ, hκ, P, Q, -, -, -, -, hQb, -, e1, -⟩ := h
  refine ⟨κ, hκ, ?_⟩
  have hbox : ∀ {p}, p ∈ neckRegion κ → p ∈ cutBox κ := fun {p} hp =>
    ⟨ball_subset_closedBall hp.1, by linarith [hp.2.1], hp.2.2.le⟩
  have hfr : ∀ p ∈ neckRegion κ, (c.map p ∈ frontier B₁ ↔ capGap p = 0) := fun p hp => by
    rw [show c.map p ∈ frontier B₁ ↔ p ∈ Q ∪ capAbove (-2) from Set.ext_iff.1 e1 p]
    constructor
    · rintro (hq | hq)
      · obtain ⟨h1, -, h2⟩ : p ∈ cylinder (Icc (-5) (-2)) := hQb ▸ ⟨hq, hbox hp⟩
        simp [capGap, h1, Canon.Alexander.capProfile_of_nonpos (by linarith : p.2 + 2 ≤ 0)]
      · rw [capGap, hq.2, sub_neg_eq_add, sub_self]
    · intro he
      rw [capGap, sub_eq_zero] at he
      rcases le_or_gt p.2 (-2) with h2 | h2
      · refine Or.inl (hQb.ge ⟨?_, by linarith [hp.2.1], h2⟩).1
        rwa [Canon.Alexander.capProfile_of_nonpos (by linarith),
          pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at he
      · exact Or.inr ⟨h2.le, by rw [he, sub_neg_eq_add]⟩
  have hside : ∀ {S : Set (ℂ × ℝ)}, IsPreconnected S → (∀ p ∈ S, p ∈ neckRegion κ ∧ capGap p ≠ 0) →
      c.map '' S ⊆ interior B₁ ∨ c.map '' S ⊆ B₁ᶜ := fun {S} hS hS' =>
    hB₁.subset_interior_or_compl (hS.image _ c.map.continuous.continuousOn) (disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ hf
      exact (hS' p hp).2 ((hfr p (hS' p hp).1).1 hf)))
  have hout : ∀ p ∈ neckRegion κ, 0 < capGap p → c.map p ∉ B₁ := by
    intro p hp hp'
    rcases hside (isPreconnected_capGap_pos hκ) (fun q hq => ⟨hq.1, hq.2.ne'⟩) with hs | hs
    · refine absurd (interior_subset (hs ⟨0, ⟨⟨?_, by norm_num, by norm_num⟩, ?_⟩, rfl⟩)) h0
      · exact mem_ball_zero_iff.2 (by simp; linarith)
      · have : capProfile 2 < 0 := by
          rw [Canon.Alexander.capProfile_eq_mul]
          exact mul_neg_of_neg_of_pos (by norm_num) (Canon.Alexander.capFactor_pos _)
        simp [capGap, this]
    · exact hs ⟨p, ⟨hp, hp'⟩, rfl⟩
  have hin : ∀ p ∈ neckRegion κ, capGap p < 0 → c.map p ∈ B₁ := by
    intro p hp hp'
    rcases hside (isPreconnected_capGap_neg κ) (fun q hq => ⟨hq.1, hq.2.ne⟩) with hs | hs
    · exact interior_subset (hs ⟨p, ⟨hp, hp'⟩, rfl⟩)
    exfalso
    have htop : ((0 : ℂ), (-1 : ℝ)) ∈ neckRegion κ :=
      ⟨mem_ball_zero_iff.2 (by simp; linarith), by norm_num, by norm_num⟩
    have htopf : c.map (0, -1) ∈ frontier B₁ := (hfr _ htop).2 (by
      rw [capGap, Canon.Alexander.capProfile_eq_mul]; norm_num)
    obtain ⟨y, hy, hyi⟩ := mem_closure_iff_nhds.1 (hB₁.frontier_subset_closure_interior htopf)
      (c.map '' neckRegion κ)
      ((c.map.toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_Ioo)).mem_nhds ⟨_, htop, rfl⟩)
    obtain ⟨q, hq, rfl⟩ := hy
    rcases lt_trichotomy (capGap q) 0 with hg | hg | hg
    · exact hs ⟨q, ⟨hq, hg⟩, rfl⟩ (interior_subset hyi)
    · exact ((hfr q hq).2 hg).2 hyi
    · exact hout q hq hg (interior_subset hyi)
  intro p hp
  refine ⟨fun hm => not_lt.1 fun hg => hout p hp hg hm, fun hg => ?_⟩
  rcases hg.lt_or_eq with hg | hg
  · exact hin p hp hg
  · exact hB₁.frontier_subset ((hfr p hp).2 hg)

/-- **The neck can be squeezed towards the cap**, keeping the two sides of it, by moves supported
near the neck. -/
theorem exists_neckSqueeze {κ β : ℝ} (hκ : 0 < κ) (hβ : β ∈ Icc (-5 / 2 : ℝ) (-2))
    {V : Set (ℂ × ℝ)} (hV : IsOpen V)
    (hcap : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2), capGap p = 0 → p ∈ V) :
    ∃ τ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath τ ∧ (∀ p, τ 0 p = p) ∧
      MapsTo (τ 1) (closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2)) V ∧
      (∀ s, MapsTo (τ s) (closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2))
        (closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2))) ∧
      ∀ X : Set (ℂ × ℝ), (∀ p ∈ neckRegion κ, p ∈ X ↔ capGap p ≤ 0) →
        ∀ s p, τ s p ∈ X ↔ p ∈ X := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 1 + κ, one_pos, by linarith⟩
  let w : ContDiffBump (0 : ℝ) := ⟨5 / 2, 11 / 4, by norm_num, by norm_num⟩
  set K : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Icc β (5 / 2)
  set a : ℂ × ℝ → ℝ := fun p => b p.1 * w p.2
  have ha : ContDiff ℝ ∞ a := (b.contDiff.comp contDiff_fst).mul (w.contDiff.comp contDiff_snd)
  have ha0 : ∀ p, 0 ≤ a p := fun p => mul_nonneg b.nonneg w.nonneg
  have ha1 : ∀ p, a p ≤ 1 := fun p => mul_le_one₀ b.le_one w.nonneg w.le_one
  have hsupp : ∀ p, a p ≠ 0 → p ∈ neckRegion κ ∧ p.2 ∈ Icc (-11 / 4 : ℝ) (11 / 4) := fun p hp => by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
    have h2' : dist p.2 0 < 11 / 4 := by
      have : p.2 ∈ support w := h2
      rwa [w.support_eq, mem_ball] at this
    rw [Real.dist_eq, sub_zero, abs_lt] at h2'
    refine ⟨⟨?_, by linarith, by linarith⟩, by linarith, by linarith⟩
    have : p.1 ∈ support b := h1
    rwa [b.support_eq] at this
  have haN : ∀ p ∈ K, a p = 1 := fun p hp => by
    simp only [a]
    rw [b.one_of_mem_closedBall hp.1, w.one_of_mem_closedBall (by
      show p.2 ∈ closedBall (0 : ℝ) (5 / 2)
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2, hβ.1]), mul_one]
  set h : ℂ × ℝ → ℝ := fun p => a p * capGap p
  have hh : ContDiff ℝ ∞ h := ha.mul contDiff_capGap
  have hhc : HasCompactSupport h := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) (1 + κ)).prod
      (isCompact_Icc (a := (-11 / 4 : ℝ)) (b := 11 / 4))) fun p hp => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := hsupp p (left_ne_zero_of_mul hne)
    exact hp ⟨ball_subset_closedBall h1.1, h2⟩
  obtain ⟨M, hM⟩ := (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hhc.fderiv ℝ)
  obtain ⟨N₀, hN₀⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 8)).exists_bound_of_continuousOn
    (Canon.Alexander.contDiff_capProfile.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N₀ := (norm_nonneg _).trans (hN₀ 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by constructor <;> norm_num))
  set c : ℝ := 1 / (2 * (M + N₀ + L + 1))
  have hc0 : 0 < c := by positivity
  have hcK : c * (M + N₀ + L + 1) = 1 / 2 := by simp only [c]; field_simp
  set σ := Real.smoothTransition
  -- one move
  have hfib : ∀ s, ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ p, Φ p = (p.1, p.2 + -(σ s * c) * h p) :=
    fun s => Canon.exists_diffeomorph_fibre (contDiff_const.mul hh) fun p v => by
      rw [show fderiv ℝ (fun p => -(σ s * c) * h p) p = -(σ s * c) • fderiv ℝ h p from
        ((hh.differentiable (by simp) p).hasFDerivAt.const_mul _).fderiv, smul_apply, norm_smul,
        norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg s) hc0.le)]
      calc σ s * c * ‖fderiv ℝ h p (0, v)‖
          ≤ 1 * c * (M * ‖v‖) := by
            gcongr
            · exact Real.smoothTransition.le_one s
            · refine ((fderiv ℝ h p).le_opNorm _).trans ?_
              rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]
              gcongr
              exact hM p
        _ ≤ 1 / 2 * ‖v‖ := by
            rw [one_mul, ← mul_assoc]
            gcongr
            nlinarith
  obtain ⟨T, hT, hTa⟩ := exists_isDiffeoPath
    (f := fun s p => (p.1, p.2 + -(σ s * c) * h p))
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).neg).mul
        (hh.comp contDiff_snd))))
    (fun s => by
      obtain ⟨Φ, hΦ⟩ := hfib s
      exact funext hΦ ▸ Φ.bijective)
    (fun s p => by
      obtain ⟨Φ, hΦ⟩ := hfib s
      rw [← funext hΦ]
      exact LeftInverse.injective (g := fderiv ℝ Φ.symm (Φ p)) fun v => by
        have h3 := fderiv_comp p (Φ.symm.contDiff.differentiable (by simp) (Φ p))
          (Φ.contDiff.differentiable (by simp) p)
        rw [show (Φ.symm ∘ Φ : ℂ × ℝ → ℂ × ℝ) = id from funext Φ.symm_apply_apply,
          fderiv_id] at h3
        exact (DFunLike.congr_fun h3 v).symm)
  -- the profile along one move
  have hlip : ∀ {z z' : ℝ}, z + 2 ∈ Icc (-2 : ℝ) 8 → z' + 2 ∈ Icc (-2 : ℝ) 8 →
      |capProfile (z + 2) - capProfile (z' + 2)| ≤ L * |z - z'| := fun {z z'} h1 h2 => by
    have h3 := (convex_Icc (-2 : ℝ) 8).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => Canon.Alexander.contDiff_capProfile.differentiable (by simp) y) hL h2 h1
    simpa [Real.norm_eq_abs] using h3
  have hstep : ∀ s p, a p ≠ 0 → |capGap (T s p) - capGap p| ≤ 1 / 2 * |capGap p| := by
    intro s p hp
    obtain ⟨-, h1, h2⟩ := hsupp p hp
    have hd : |σ s * c * h p| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg s) hc0.le)]
      calc σ s * c * |h p| ≤ 1 * c * N₀ := by
            gcongr
            · exact Real.smoothTransition.le_one s
            · exact hN₀ p
        _ ≤ 1 / 2 := by nlinarith
    rw [hTa]
    simp only [capGap]
    rw [sub_sub_sub_cancel_left]
    refine (hlip ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.1 hd).2], by linarith [(abs_le.1 hd).1]⟩).trans ?_
    rw [show p.2 - (p.2 + -(σ s * c) * h p) = σ s * c * a p * capGap p by simp only [h]; ring,
      abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg s) hc0.le)
        (ha0 p)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc L * (σ s * c * a p) ≤ L * (1 * c * 1) := by
          gcongr
          all_goals first
            | exact ha0 p | exact ha1 p | exact Real.smoothTransition.le_one s
      _ ≤ 1 / 2 := by nlinarith
  have hfix : ∀ s p, a p = 0 → T s p = p := fun s p hp => by
    rw [hTa]
    simp [h, hp]
  have hkeep : ∀ X : Set (ℂ × ℝ), (∀ p ∈ neckRegion κ, p ∈ X ↔ capGap p ≤ 0) →
      ∀ s p, T s p ∈ X ↔ p ∈ X := fun X hX s p => by
    rcases eq_or_ne (a p) 0 with hp | hp
    · rw [hfix s p hp]
    obtain ⟨hm, h1, h2⟩ := hsupp p hp
    have hm' : T s p ∈ neckRegion κ := by
      by_contra hno
      have ha' : a (T s p) = 0 := not_not.1 fun hne => hno (hsupp _ hne).1
      exact hno (((T s).injective (hfix s _ ha')).symm ▸ hm)
    rw [hX _ hm', hX _ hm]
    obtain ⟨h3, h4⟩ := abs_le.1 (hstep s p hp)
    rcases le_or_gt (capGap p) 0 with hg | hg
    · rw [abs_of_nonpos hg] at h4
      exact iff_of_true (by linarith) hg
    · rw [abs_of_pos hg] at h3
      exact iff_of_false (by linarith) (by linarith)
  -- moves stay in the neck, and full ones go towards the cap
  have hin : ∀ s, MapsTo (T s) K K := fun s p hp => by
    have hfst : (T s p).1 = p.1 := by rw [hTa]
    have hsnd : (T s p).2 = p.2 - σ s * c * capGap p := by
      rw [hTa]
      simp [h, haN p hp]
      ring
    have hbot : capGap (p.1, β) ≤ 0 := by
      rw [capGap, Canon.Alexander.capProfile_of_nonpos (by linarith [hβ.2])]
      linarith [(sq_le_one_iff₀ (norm_nonneg p.1)).2 (mem_closedBall_zero_iff.1 hp.1)]
    have htop : 0 ≤ capGap (p.1, 5 / 2) := capGap_nonneg (by norm_num)
    have hlow : capGap p - capGap (p.1, β) ≤ L * (p.2 - β) := by
      have := (le_abs_self _).trans (hlip (z := β) (z' := p.2)
        ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
        ⟨by linarith [hp.2.1, hβ.1], by linarith [hp.2.2]⟩)
      rw [abs_of_nonpos (by linarith [hp.2.1] : β - p.2 ≤ 0)] at this
      simp only [capGap] at this ⊢
      linarith
    have hhigh : capGap (p.1, 5 / 2) - capGap p ≤ L * (5 / 2 - p.2) := by
      have := (le_abs_self _).trans (hlip (z := p.2) (z' := 5 / 2)
        ⟨by linarith [hp.2.1, hβ.1], by linarith [hp.2.2]⟩ ⟨by norm_num, by norm_num⟩)
      rw [abs_of_nonpos (by linarith [hp.2.2] : p.2 - 5 / 2 ≤ 0)] at this
      simp only [capGap] at this ⊢
      linarith
    have hs0 : 0 ≤ σ s * c := mul_nonneg (Real.smoothTransition.nonneg s) hc0.le
    have hsL : σ s * c * L ≤ 1 / 2 := by
      calc σ s * c * L ≤ 1 * c * L := by gcongr; exact Real.smoothTransition.le_one s
        _ ≤ 1 / 2 := by nlinarith
    refine ⟨hfst.symm ▸ hp.1, ?_, ?_⟩
    · rw [hsnd]
      nlinarith [mul_le_mul_of_nonneg_left hlow hs0,
        mul_le_mul_of_nonneg_right hsL (show 0 ≤ p.2 - β by linarith [hp.2.1]), hp.2.1,
        mul_nonneg hs0 (neg_nonneg.2 hbot)]
    · rw [hsnd]
      nlinarith [mul_le_mul_of_nonneg_left hhigh hs0,
        mul_le_mul_of_nonneg_right hsL (show 0 ≤ 5 / 2 - p.2 by linarith [hp.2.2]), hp.2.2,
        mul_nonneg hs0 htop]
  have hneck : ∀ p ∈ K, T 1 p ∈ K ∧ |capGap (T 1 p)| ≤ |capGap p| ∧
      (0 < capGap p → 0 < capGap (T 1 p) ∧ (T 1 p).2 = p.2 - c * capGap p) ∧
      (capGap p < 0 → capGap (T 1 p) < 0 ∧ (T 1 p).2 = p.2 - c * capGap p) := by
    intro p hp
    have hsnd : (T 1 p).2 = p.2 - c * capGap p := by
      rw [hTa]
      simp [h, haN p hp, σ]
      ring
    have hfst : (T 1 p).1 = p.1 := by rw [hTa]
    obtain ⟨h3, h4⟩ := abs_le.1 (hstep 1 p (by rw [haN p hp]; exact one_ne_zero))
    refine ⟨hin 1 hp, ?_, fun hg => ⟨?_, hsnd⟩, fun hg => ⟨?_, hsnd⟩⟩
    · rcases le_or_gt (capGap p) 0 with hg | hg
      · have hup : capGap p ≤ capGap (T 1 p) := by
          simp only [capGap, hfst]
          have : capProfile ((T 1 p).2 + 2) ≤ capProfile (p.2 + 2) :=
            Canon.Alexander.antitone_capProfile (by nlinarith)
          linarith
        rw [abs_of_nonpos hg] at h4 ⊢
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have hdn : capGap (T 1 p) ≤ capGap p := by
          simp only [capGap, hfst]
          have : capProfile (p.2 + 2) ≤ capProfile ((T 1 p).2 + 2) :=
            Canon.Alexander.antitone_capProfile (by nlinarith)
          linarith
        rw [abs_of_pos hg] at h3 ⊢
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [abs_of_pos hg] at h3
      linarith
    · rw [abs_of_neg hg] at h4
      linarith
  -- close to the cap after enough moves
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ, 0 < δ ∧ ∀ p ∈ K \ V, δ ≤ |capGap p| :=
    ((((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
      ((isClosed_closedBall.prod isClosed_Icc).inter hV.isClosed_compl)
      inter_subset_left).exists_forall_le'
      contDiff_capGap.continuous.abs.continuousOn (a := 0) fun p hp => abs_pos.2 fun hg =>
        hp.2 (hcap p hp.1 hg))
  have hiter : ∀ n : ℕ, ∀ p ∈ K, (T 1)^[n] p ∈ K ∧
      (|capGap ((T 1)^[n] p)| < δ ∨
      (0 < capGap ((T 1)^[n] p) ∧ ((T 1)^[n] p).2 ≤ 5 / 2 - n * (c * δ)) ∨
      (capGap ((T 1)^[n] p) < 0 ∧ β + n * (c * δ) ≤ ((T 1)^[n] p).2)) := by
    intro n p hp
    induction n with
    | zero =>
      refine ⟨hp, ?_⟩
      rcases lt_trichotomy (capGap p) 0 with hg | hg | hg
      · exact Or.inr (Or.inr ⟨hg, by simpa using hp.2.1⟩)
      · exact Or.inl (by simpa [hg] using hδ)
      · exact Or.inr (Or.inl ⟨hg, by simpa using hp.2.2⟩)
    | succ n ih =>
      rw [iterate_succ_apply']
      set q := (T 1)^[n] p
      obtain ⟨hq, hcase⟩ := ih
      obtain ⟨hq1, hq2, hq3, hq4⟩ := hneck q hq
      refine ⟨hq1, ?_⟩
      push_cast
      by_cases hsmall : |capGap q| < δ
      · exact Or.inl (hq2.trans_lt hsmall)
      rcases hcase.resolve_left hsmall with ⟨hg, hz⟩ | ⟨hg, hz⟩
      · obtain ⟨hg', hz'⟩ := hq3 hg
        refine Or.inr (Or.inl ⟨hg', ?_⟩)
        rw [abs_of_pos hg, not_lt] at hsmall
        nlinarith
      · obtain ⟨hg', hz'⟩ := hq4 hg
        refine Or.inr (Or.inr ⟨hg', ?_⟩)
        rw [abs_of_neg hg, not_lt] at hsmall
        nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / (c * δ))
  obtain ⟨τ, hτ, hτa⟩ : ∃ τ, IsDiffeoPath τ ∧ ∀ s p, τ s p = (T s)^[N] p := by
    clear hN
    induction N with
    | zero => exact ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞, .const _, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨τ, hτ, hτa⟩ := ih
      exact ⟨fun s => (τ s).trans (T s), hτ.trans hT, fun s p => by
        rw [iterate_succ_apply', ← hτa]; rfl⟩
  refine ⟨τ, hτ, fun p => ?_, fun p hp => ?_, fun s p hp => ?_, fun X hX s p => ?_⟩
  · rw [hτa]
    exact iterate_fixed (by rw [hTa]; simp [σ]) N
  · rw [hτa]
    obtain ⟨h1, h2⟩ := hiter N p hp
    by_contra hout
    have h3 := hδV _ ⟨h1, hout⟩
    have h4 : 5 < N * (c * δ) := (div_lt_iff₀ (mul_pos hc0 hδ)).1 hN
    rcases h2 with h2 | ⟨-, h2⟩ | ⟨-, h2⟩
    · linarith
    · linarith [h1.2.1, hβ.1]
    · linarith [h1.2.2, hβ.1]
  · rw [hτa]
    exact MapsTo.iterate (hin s) N hp
  · rw [hτa]
    clear hN hτa
    induction N with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hkeep X hX, ih]

end HandleCalculus.Gamma4

end
