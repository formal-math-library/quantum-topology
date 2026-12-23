/-
The parts of the edge of the near side of a parallel sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.NearSide

/-!
# The parts of the edge on the near side

For small width the part of the new edge of the sheet's sign on the near side is exactly the
points at the outer depth beyond the slope of the suture function, and the other part contains
the points at the inner depth over the nonnegative part and is joined to them within itself.

## Main definitions

* `FloerLinks.Detection.Collar.nearPart`

## Main results

* `FloerLinks.Detection.Collar.nearPart_eq_depthLevel`
* `FloerLinks.Detection.Collar.depthLevel_subset_nearPart`, `exists_joinedIn_nearPart`
* `FloerLinks.Detection.Collar.eventually_roots`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The part of sign `b` of the edge of the cut on the near side. -/
def nearPart (P : Piece N) (a η ε b : ℝ) : Set N :=
  {x | x ∈ nearSet P a η ε ∧ P.cutHeight (collarSheet P a η) ε x = 0 ∧
    0 ≤ b * P.cutSign (collarSheet P a η) x}

variable {P : Piece N} {Φ S : ℝ → N → N} {ρ a η ε w₁ w₂ : ℝ} {x : N}

/-- On the edge of the near side the ledge is the profile of the depth. -/
theorem cutHeight_eq_zero_iff (ha : a ^ 2 = 1) (hη : 0 < η) (hu : dist P a η x < 0) :
    P.cutHeight (collarSheet P a η) ε x = 0 ↔
      ledge (part P a x) = profile (ε / (16 * η)) (-dist P a η x) := by
  rw [cutHeight_eq ha, sub_eq_zero, ← width_eq_iff hη (neg_pos.2 hu), neg_neg, height_eq hη x,
    sub_neg_eq_add]

/-- The mixed suture function on the near side. -/
theorem mul_cutSign_eq (ha : a ^ 2 = 1) (hη : 0 < η) (x : N) :
    a * P.cutSign (collarSheet P a η) x =
      gauge (dist P a η x) * part P a x +
        η * (ledge (part P a x) - -dist P a η x) * lift (dist P a η x) := by
  rw [cutSign_collarSheet ha, height_eq hη x, sub_neg_eq_add, ← mul_assoc, ← sq, ha, one_mul]

/-- On the near side the suture function has the sheet's sign exactly from a slope on. -/
theorem nonneg_mul_cutSign_iff (ha : a ^ 2 = 1) (hη : 0 < η) (hu : dist P a η x < 0) :
    0 ≤ a * P.cutSign (collarSheet P a η) x ↔
      η * (ledge (part P a x) - -dist P a η x) ≤ 4 * -dist P a η x * part P a x := by
  have h := mixed_nonneg_iff (η := η) (g := ledge (part P a x)) (s := part P a x) (neg_pos.2 hu)
  rwa [neg_neg, ← mul_cutSign_eq ha hη x] at h

/-- On the near side the suture function has the other sign exactly up to a slope. -/
theorem nonneg_neg_mul_cutSign_iff (ha : a ^ 2 = 1) (hη : 0 < η) (hu : dist P a η x < 0) :
    0 ≤ -a * P.cutSign (collarSheet P a η) x ↔
      4 * -dist P a η x * part P a x ≤ η * (ledge (part P a x) - -dist P a η x) := by
  rw [neg_mul, neg_nonneg]
  have h := mixed_nonpos_iff (η := η) (g := ledge (part P a x)) (s := part P a x) (neg_pos.2 hu)
  rwa [neg_neg, ← mul_cutSign_eq ha hη x] at h

/-- What the width and the two roots of the profile at half a unit satisfy. -/
structure IsSmallWidth (P : Piece N) (η ε w₁ w₂ : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < ε
  /-- The inner root is positive. -/
  root_pos : 0 < w₁
  /-- The roots are in order. -/
  lt : w₁ < w₂
  /-- The outer root is below half a unit. -/
  lt_half : w₂ < 1 / 2
  /-- The first root. -/
  root₁ : profile (ε / (16 * η)) w₁ = 1 / 2
  /-- The second root. -/
  root₂ : profile (ε / (16 * η)) w₂ = 1 / 2
  /-- The inner root is below every slope of the suture function. -/
  inner : ∀ x, 4 * w₁ * |P.sign x| < η * (1 / 2 - w₁)
  /-- The outer root is above the slope at one. -/
  outer : η * (1 / 2 - w₂) < 4 * w₂

/-- All small widths have such roots. -/
theorem eventually_roots [CompactSpace N] (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ w₁ w₂, IsSmallWidth P η ε w₁ w₂ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous_sign.continuousOn
  set B' := max B 1
  have hB1 : 1 ≤ B' := le_max_right _ _
  set c := η / (2 * (4 * B' + η))
  set d := η / (2 * (4 + η))
  have hc : 0 < c := by positivity
  have hcd : c ≤ d := div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
  have hd : d < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  filter_upwards [eventually_profile_lt (η := η) (hcd.trans_lt hd),
    eventually_profile_lt (η := η) hd, self_mem_nhdsWithin] with ε hεc hεd (hε : 0 < ε)
  obtain ⟨w₁, w₂, h0, h1, h2, h3, e1, e2⟩ :=
    exists_roots (k := ε / (16 * η)) (by positivity) hc hcd hd hεc hεd
  refine ⟨w₁, w₂, hε, h0, (h1.trans_le hcd).trans h2, h3, e1, e2, fun x => ?_, ?_⟩
  · have hx : |P.sign x| ≤ B' := (hB x (mem_univ x)).trans (le_max_left _ _)
    have h4 : w₁ * (2 * (4 * B' + η)) < η := (lt_div_iff₀ (by positivity)).1 h1
    have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * w₁ by positivity)
    nlinarith
  · have h4 : η < w₂ * (2 * (4 + η)) := (div_lt_iff₀ (by positivity)).1 h2
    nlinarith

/-- At small width the profile is at most a half between the two roots. -/
theorem IsSmallWidth.le_iff (h : IsSmallWidth P η ε w₁ w₂) {w : ℝ} (hw : 0 < w) :
    profile (ε / (16 * η)) w ≤ 1 / 2 ↔ w ∈ Icc w₁ w₂ :=
  profile_le_iff_mem_Icc h.root_pos h.lt h.root₁ h.root₂ hw

/-- At small width the profile is a half at the two roots alone. -/
theorem IsSmallWidth.eq_iff (h : IsSmallWidth P η ε w₁ w₂) {w : ℝ} (hw : 0 < w) :
    profile (ε / (16 * η)) w = 1 / 2 ↔ w = w₁ ∨ w = w₂ :=
  profile_eq_iff h.root_pos h.lt h.root₁ h.root₂ hw

/-- The least value of the part function on the part of the sheet's sign. -/
def slope (η w : ℝ) : ℝ := η * (1 / 2 - w) / (4 * w)

/-- At small width the slope at the outer root is between zero and one. -/
theorem IsSmallWidth.slope_mem (h : IsSmallWidth P η ε w₁ w₂) (hη : 0 < η) :
    slope η w₂ ∈ Ioo 0 1 := by
  have h2 := h.root_pos.trans h.lt
  have := h.lt_half
  exact ⟨div_pos (mul_pos hη (by linarith)) (by positivity),
    (div_lt_one (by positivity)).2 h.outer⟩

/-- The part of the sheet's sign lies at the outer depth. -/
theorem nearPart_eq_depthLevel (h : IsSmallWidth P η ε w₁ w₂) (ha : a ^ 2 = 1) (hη : 0 < η) :
    nearPart P a η ε a = depthLevel P a η ε w₂ (slope η w₂) := by
  have h2 := h.root_pos.trans h.lt
  refine Set.ext fun x => ⟨fun ⟨hx, hz, hs⟩ => ?_, fun ⟨hx, hr, hs⟩ => ?_⟩
  · have hu : dist P a η x < 0 := hx.2
    rw [nonneg_mul_cutSign_iff ha hη hu] at hs
    rw [cutHeight_eq_zero_iff ha hη hu] at hz
    have hlt := hz ▸ lt_profile (k := ε / (16 * η)) (by have := h.pos; positivity) (-dist P a η x)
    have hp : 0 < part P a x :=
      pos_of_mul_pos_right ((mul_pos hη (sub_pos.2 hlt)).trans_le hs) (by linarith)
    rw [ledge_of_nonneg hp.le] at hz hs
    rcases (h.eq_iff (neg_pos.2 hu)).1 hz.symm with e | e
    · rw [e] at hs
      have := h.inner x
      rw [← abs_part (P := P) ha x, abs_of_pos hp] at this
      linarith
    · refine ⟨hx, by linarith, ?_⟩
      rw [e] at hs
      rw [slope, div_le_iff₀ (by positivity)]
      linarith
  · have hu : dist P a η x < 0 := hx.2
    rw [slope, div_le_iff₀ (by positivity)] at hs
    have hp : 0 ≤ part P a x :=
      nonneg_of_mul_nonneg_left ((mul_nonneg hη.le (by linarith [h.lt_half])).trans hs)
        (by positivity)
    refine ⟨hx, ?_, ?_⟩
    · rw [cutHeight_eq_zero_iff ha hη hu, ledge_of_nonneg hp, hr, neg_neg, h.root₂]
    · rw [nonneg_mul_cutSign_iff ha hη hu, ledge_of_nonneg hp, hr, neg_neg]
      linarith

/-- The inner depth over the nonnegative part lies in the other part. -/
theorem depthLevel_subset_nearPart (h : IsSmallWidth P η ε w₁ w₂) (ha : a ^ 2 = 1) (hη : 0 < η) :
    depthLevel P a η ε w₁ 0 ⊆ nearPart P a η ε (-a) := fun x ⟨hx, hr, hs⟩ => by
  have hu : dist P a η x < 0 := hx.2
  refine ⟨hx, ?_, ?_⟩
  · rw [cutHeight_eq_zero_iff ha hη hu, ledge_of_nonneg hs, hr, neg_neg, h.root₁]
  · rw [nonneg_neg_mul_cutSign_iff ha hη hu, ledge_of_nonneg hs, hr, neg_neg]
    have := h.inner x
    rw [← abs_part (P := P) ha x, abs_of_nonneg hs] at this
    linarith

/-- The other part is joined to the inner depth within itself. -/
theorem exists_joinedIn_nearPart (h : IsSmallWidth P η ε w₁ w₂) (hV : IsVertical P Φ ρ)
    (hS : IsSlide P a S) (ha : a ^ 2 = 1) (hη : 0 < η) (hηρ : η < ρ)
    (hx : x ∈ nearPart P a η ε (-a)) :
    ∃ y ∈ depthLevel P a η ε w₁ 0, JoinedIn (nearPart P a η ε (-a)) x y := by
  have hd : Continuous (overAt P a η Φ).uncurry := hV.continuous.comp ((continuous_const.mul
    ((contDiff_ledge.continuous.comp (contMDiff_part.continuous.comp continuous_fst)).sub
      continuous_snd)).prodMk continuous_fst)
  have hSc : ∀ {y : N} {f : ℝ → ℝ}, Continuous f → Continuous fun u => S (f u) y := fun hf =>
    hS.continuous.comp (hf.prodMk continuous_const)
  have hover : ∀ y ∈ P.edge, part P a y ≤ 1 → ∀ w, 0 < w →
      profile (ε / (16 * η)) w = ledge (part P a y) →
      4 * w * part P a y ≤ η * (ledge (part P a y) - w) →
      overAt P a η Φ y w ∈ nearPart P a η ε (-a) := fun y hy hy1 w hw hp hs => by
    obtain ⟨hn, hdist, -, hg, hkeep, -⟩ := over_spec hV ha hη hηρ h.pos hy hw hp.le
    refine ⟨hn, ?_, ?_⟩
    · rw [cutHeight_eq_zero_iff ha hη hn.2, hg, hdist, neg_neg, hp]
    · rw [nonneg_neg_mul_cutSign_iff ha hη hn.2, hg, hdist, neg_neg, hkeep hy1]
      exact hs
  obtain ⟨f, hf, hfspec⟩ := exists_ledge_inverse
  have hf0 : ∀ v ∈ Icc (-1 / 2 : ℝ) 0, f (ledge v) = v := fun v hv => by
    have hmem : ledge v ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨ledge_neg_half ▸ monotone_ledge hv.1, le_of_abs_le (abs_ledge_le v)⟩
    exact strictMonoOn_ledge.injOn
      (Icc_subset_Icc_left (by norm_num) (hfspec _ hmem).1)
      (Icc_subset_Icc_left (by norm_num) hv) (hfspec _ hmem).2
  -- over a point in the lower band the depth runs inwards to the inner root
  have hdown : ∀ y ∈ P.edge, part P a y ∈ Icc (-1 / 2 : ℝ) 0 → ∀ w, 0 < w →
      profile (ε / (16 * η)) w = ledge (part P a y) →
      ∃ z ∈ depthLevel P a η ε w₁ 0,
        JoinedIn (nearPart P a η ε (-a)) (overAt P a η Φ y w) z := fun y hy hys w hw hp => by
    have hI : w ∈ Icc w₁ w₂ := (h.le_iff hw).1 (hp.le.trans (le_of_abs_le (abs_ledge_le _)))
    let d : ℝ → ℝ := fun u => max w₁ (min w ((1 - u) * w + u * w₁))
    have hdI : ∀ u, d u ∈ Icc w₁ w₂ := fun u =>
      ⟨le_max_left _ _, max_le h.lt.le ((min_le_left _ _).trans hI.2)⟩
    have hdpos : ∀ u, 0 < d u := fun u => h.root_pos.trans_le (hdI u).1
    let T : ℝ → ℝ := fun u => f (profile (ε / (16 * η)) (d u))
    have hT : ∀ u, T u ∈ Icc (-1 / 2 : ℝ) 0 ∧ ledge (T u) = profile (ε / (16 * η)) (d u) :=
      fun u => hfspec _ ⟨(hdpos u).le.trans (lt_profile (by have := h.pos; positivity) _).le,
        (h.le_iff (hdpos u)).2 (hdI u)⟩
    let y' : ℝ → N := fun u => S (T u - part P a y) y
    have hy' : ∀ u, y' u ∈ P.edge ∧ part P a (y' u) = T u := fun u => by
      have := hS.spec y hy (abs_le.2 ⟨by linarith [hys.1], by linarith [hys.2]⟩)
        (T u - part P a y) (abs_le.2 ⟨by linarith [(hT u).1.1], by linarith [(hT u).1.2]⟩)
      exact ⟨this.1, this.2.trans (by ring)⟩
    have hdc : Continuous d := by fun_prop
    have hTc : Continuous T :=
      hf.comp (continuousOn_profile.comp_continuous hdc fun u => hdpos u)
    have hpath : Continuous fun u => overAt P a η Φ (y' u) (d u) :=
      hd.comp ((hSc (hTc.sub continuous_const)).prodMk hdc)
    have hmem : ∀ u, overAt P a η Φ (y' u) (d u) ∈ nearPart P a η ε (-a) := fun u => by
      obtain ⟨he, hpe⟩ := hy' u
      refine hover _ he (by linarith [hpe, (hT u).1.2]) _ (hdpos u) (by rw [hpe, (hT u).2]) ?_
      have h1 : part P a (y' u) ≤ 0 := hpe ▸ (hT u).1.2
      have h2 : d u < ledge (part P a (y' u)) := by
        rw [hpe, (hT u).2]; exact lt_profile (by have := h.pos; positivity) _
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hdpos u).le h1, mul_pos hη (sub_pos.2 h2)]
    have e0 : d 0 = w := by simp [d, hI.1]
    have e1 : d 1 = w₁ := by simp [d, hI.1]
    have eT0 : T 0 = part P a y := by simp only [T, e0, hp]; exact hf0 _ hys
    have eT1 : part P a (y' 1) = 0 := by
      rw [(hy' 1).2]
      simp only [T, e1, h.root₁]
      rw [← ledge_of_nonneg le_rfl]
      exact hf0 0 ⟨by norm_num, le_rfl⟩
    obtain ⟨hn, hdist, -, -, hkeep, -⟩ := over_spec hV ha hη hηρ h.pos (hy' 1).1 (hdpos 1)
      (by rw [eT1, ledge_of_nonneg le_rfl, e1, h.root₁])
    refine ⟨overAt P a η Φ (y' 1) (d 1), ⟨hn, by rw [hdist, e1],
      by rw [hkeep (by linarith [eT1]), eT1]⟩, JoinedIn.ofLine hpath.continuousOn ?_ rfl ?_⟩
    · simp only [y', eT0, sub_self, hS.zero, e0]
    · rintro _ ⟨u, -, rfl⟩
      exact hmem u
  obtain ⟨hn, hz, hs⟩ := hx
  have hu : dist P a η x < 0 := hn.2
  rw [cutHeight_eq_zero_iff ha hη hu] at hz
  rw [nonneg_neg_mul_cutSign_iff ha hη hu] at hs
  obtain ⟨hy, hg, hback, hkeep, -⟩ := foot_spec hV ha hη hηρ h.pos hn
  have hs0 : -1 / 2 < part P a x := (bounds_of_mem_nearSet ha hη h.pos hn).1
  rcases le_or_gt (part P a x) 0 with hle | hpos
  · have hpx := hkeep (by linarith)
    obtain ⟨z, hz', hj⟩ := hdown _ hy ⟨by linarith, by linarith⟩ _ (neg_pos.2 hu)
      (by rw [hg, hz])
    rw [hback] at hj
    exact ⟨z, hz', hj⟩
  · rw [ledge_of_nonneg hpos.le] at hz hs
    rcases (h.eq_iff (neg_pos.2 hu)).1 hz.symm with e | e
    · exact ⟨x, ⟨hn, by linarith, hpos.le⟩, JoinedIn.refl
        (depthLevel_subset_nearPart h ha hη ⟨hn, by linarith, hpos.le⟩)⟩
    rw [e] at hs hback
    have h2 := h.root_pos.trans h.lt
    have h1 : part P a x ≤ 1 := by nlinarith [h.outer]
    have hpx := hkeep h1
    set y := foot P Φ x
    let c : ℝ → ℝ := fun u => max 0 (min 1 u)
    have hy' : ∀ u, S (-(c u * part P a y)) y ∈ P.edge ∧
        part P a (S (-(c u * part P a y)) y) = (1 - c u) * part P a y ∧
        0 ≤ (1 - c u) * part P a y ∧ (1 - c u) * part P a y ≤ part P a y := fun u => by
      have hc1 : c u ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hc0 : 0 ≤ c u := le_max_left _ _
      have h5 : 0 ≤ (1 - c u) * part P a y := mul_nonneg (by linarith) (by linarith)
      have h6 : (1 - c u) * part P a y ≤ part P a y :=
        mul_le_of_le_one_left (by linarith) (by linarith)
      have := hS.spec y hy (abs_le.2 ⟨by linarith, by linarith⟩) (-(c u * part P a y))
        (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      exact ⟨this.1, this.2.trans (by ring), h5, h6⟩
    let γ : ℝ → N := fun u => overAt P a η Φ (S (-(c u * part P a y)) y) w₂
    have hγ : Continuous γ := by
      have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
      exact hd.comp ((hSc (hc.mul continuous_const).neg).prodMk continuous_const)
    have hγmem : ∀ u, γ u ∈ nearPart P a η ε (-a) := fun u => by
      obtain ⟨he, hpe, h5, h6⟩ := hy' u
      have hl : ledge (part P a (S (-(c u * part P a y)) y)) = 1 / 2 :=
        ledge_of_nonneg (hpe ▸ h5)
      refine hover _ he (by linarith [hpe]) _ h2 (by rw [hl, h.root₂]) ?_
      rw [hl, hpe]
      rw [← hpx] at hs
      nlinarith
    obtain ⟨he, hpe, -, -⟩ := hy' 1
    have hzero : part P a (S (-(c 1 * part P a y)) y) = 0 := by rw [hpe]; simp [c]
    obtain ⟨z, hz', hj⟩ := hdown _ he (by rw [hzero]; norm_num) w₂ h2
      (by rw [hzero, ledge_of_nonneg le_rfl, h.root₂])
    refine ⟨z, hz', (JoinedIn.ofLine (f := γ) hγ.continuousOn ?_ rfl ?_).trans hj⟩
    · show overAt P a η Φ (S (-(c 0 * part P a y)) y) w₂ = x
      rw [show c 0 = 0 by simp [c], zero_mul, neg_zero, hS.zero, hback]
    · rintro _ ⟨u, -, rfl⟩
      exact hγmem u

end FloerLinks.Detection.Collar

end
