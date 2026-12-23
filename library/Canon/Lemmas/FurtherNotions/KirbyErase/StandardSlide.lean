/-
An upright ribbon slides over an upright annulus: the standard position.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.Stand
import Canon.Lemmas.FurtherNotions.KirbyErase.Turn
import Canon.Lemmas.FurtherNotions.KirbySlide.LocalSlide
import Canon.Lemmas.FurtherNotions.KirbySteps.ChartIsotopy
import Canon.Lemmas.Skein.BallExistence

/-!
# The standard upright slide

A framed link contains an upright annulus over a circle of the plane and an upright ribbon over a
straight line below the circle.  By isotopies and slides the ribbon is moved across the circle.

## Main definitions

* `FurtherNotions.KirbyErase.walls`: the upright annulus and the upright ribbon.

## Main results

* `FurtherNotions.KirbyErase.exists_standardSlide`
-/

open Set Function Metric Complex Manifold Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

/-- The upright annulus over the circle of radius `3 / 2` and the upright ribbon over the graph of
`ℓ - 4`, both up to the heights `-ε` and `ε`. -/
def walls (ε : ℝ) (ℓ : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {p | |p.2| ≤ ε ∧ (‖p.1‖ = 3 / 2 ∨ p.1.im = -4 + ℓ p.1.re)}

/-- The graph of `ℓ - 4` and its neighbourhood are outside the disc of radius `3`, and it lies
between the heights `-4` and `4`. -/
structure IsAround (ℓ : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ℓ x
  le : ∀ x, ℓ x ≤ 8
  three_le : ∀ z : ℂ, |z.im + 4 - ℓ z.re| ≤ 3 / 4 → 3 ≤ ‖z‖

/-- The straight line at the height `-4` passes below the disc of radius `3`. -/
theorem isAround_zero : IsAround 0 := by
  refine ⟨fun _ => le_rfl, fun _ => by norm_num, fun z hz => ?_⟩
  have h1 := abs_le.1 hz
  have h2 := abs_le.1 (abs_im_le_norm z)
  simp only [Pi.zero_apply] at h1
  linarith [h1.2, h2.1]

/-- The lifted line passes above the disc of radius `3`. -/
theorem isAround_lift : IsAround lift := by
  refine ⟨lift_nonneg, lift_le, fun z hz => ?_⟩
  rcases le_or_gt |z.re| 3 with h | h
  · rw [lift_of_abs_le h] at hz
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 (abs_im_le_norm z)
    linarith [h1.1, h2.2]
  · exact h.le.trans (abs_re_le_norm z)

variable {ε ν r δ : ℝ} {ℓ : ℝ → ℝ} {p : ℂ × ℝ} {z : ℂ}

/-- The position across the graph has at least `2 * ε` times the norm of the vertical distance. -/
theorem norm_across_ge (hε : 0 < ε) : 2 * ε * |p.1.im + 4 - ℓ p.1.re| ≤ ‖across ε ℓ p‖ := by
  have h := abs_re_le_norm (across ε ℓ p)
  rwa [across, abs_mul, abs_of_pos (show 0 < 2 * ε by positivity)] at h

/-- The points of the upright annulus do not turn. -/
theorem turn_of_norm (hε : 0 < ε) (hr : ε < r) (hr' : r ≤ 3 / 2 * ε) (hℓ : IsAround ℓ)
    (hp : ‖p.1‖ = 3 / 2) (t : ℝ) : turn ε r ℓ t p = p := by
  refine turn_of_le hε hr (hr'.trans (le_trans ?_ (norm_across_ge hε)))
  have h1 : 3 / 4 < |p.1.im + 4 - ℓ p.1.re| := not_le.1 fun h => by
    linarith [hℓ.three_le _ h]
  nlinarith

/-- The turned walls in the disc of radius `7`. -/
theorem turn_mem_walls_iff (hε : 0 < ε) (hr : ε < r) (hr' : r ≤ 3 / 2 * ε) (hℓ : IsAround ℓ)
    (hp : |p.1.re| ≤ 7) : turn ε r ℓ (-1) p ∈ walls ε ℓ ↔
      (|p.2| ≤ ε ∧ ‖p.1‖ = 3 / 2) ∨ p.2 = 0 ∧ |p.1.im + 4 - ℓ p.1.re| ≤ 1 / 2 := by
  rw [← turn_neg_one_mem_iff hε hr hp, walls, mem_ofPred_eq, and_or_left]
  refine or_congr_left ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := turn_of_norm hε hr hr' hℓ h.2 1
    rw [turn_turn hε.ne', add_neg_cancel, turn_zero hε.ne'] at h1
    rwa [h1]
  · rwa [turn_of_norm hε hr hr' hℓ h.2]

/-- The turned walls are the image of a ring and a flat strip. -/
theorem mem_image_stand_iff (hε : 0 < ε) (hν : 0 < ν) (hν1 : ν ≤ 1) (hℓ : IsAround ℓ)
    (hp : ‖p.1‖ ≤ 7) : p ∈ stand ε ν '' ((closedBall 0 7 \ ball 0 1) ∩
        (ring 0 1 ∪ {z | |z.im + 4 - ℓ z.re| ≤ 1 / 2})) ↔
      (|p.2| ≤ ε ∧ ‖p.1‖ = 3 / 2) ∨ p.2 = 0 ∧ |p.1.im + 4 - ℓ p.1.re| ≤ 1 / 2 := by
  constructor
  · rintro ⟨z, ⟨⟨-, hz1⟩, hz | hz⟩, rfl⟩
    · rw [mem_ball_zero_iff, not_lt] at hz1
      have hz2 := mem_closedBall_zero_iff.1 hz.1
      norm_num at hz2
      refine Or.inl ⟨?_, ?_⟩
      · show |standHeight ε ν ‖z‖| ≤ ε
        rw [standHeight_of_le hν hz2, abs_le]
        constructor <;> nlinarith
      · rw [norm_stand_fst (norm_pos_iff.1 (by linarith)), standRadius_of_le hz2]
    · have h1 := hℓ.three_le z (by linarith [hz.out])
      rw [stand_of_three_le hν hν1 h1]
      exact Or.inr ⟨rfl, hz⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · set a := 3 / 2 + p.2 / (2 * ε) with ha
      have h3 : |p.2 / (2 * ε)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (show 0 < 2 * ε by positivity), div_le_iff₀ (by positivity)]
        linarith
      have h4 := abs_le.1 h3
      have h5 : ‖(a / (3 / 2)) • p.1‖ = a := by
        rw [norm_smul, h2, Real.norm_of_nonneg (by linarith), div_mul_cancel₀ _ (by norm_num)]
      have h6 : (a / (3 / 2)) • p.1 ∉ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, h5]
        linarith
      refine ⟨(a / (3 / 2)) • p.1, ⟨⟨?_, h6⟩, Or.inl ⟨?_, h6⟩⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, h5]
        linarith
      · rw [mem_closedBall_zero_iff, h5]
        linarith
      · rw [stand, h5, standRadius_of_le (by linarith), standHeight_of_le hν (by linarith),
          smul_smul, div_mul_div_cancel₀ (by linarith), div_self (by norm_num), one_smul, ha,
          add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]
    · have h3 := hℓ.three_le p.1 (by linarith)
      refine ⟨p.1, ⟨⟨mem_closedBall_zero_iff.2 hp, fun h4 => ?_⟩, Or.inr h2⟩, ?_⟩
      · linarith [mem_ball_zero_iff.1 h4]
      · rw [stand_of_three_le hν hν1 h3, ← h1]

/-- A family of turns is supported where the walls are. -/
theorem isSupportedFamily_turn_prod (hε : 0 < ε) (hr : ε < r) (hr' : r ≤ 3 / 2 * ε) (hrδ : r < δ)
    (hℓ : IsAround ℓ) (hℓc : ContDiff ℝ ∞ ℓ) {D : Set ℂ}
    (hD : closedBall 0 10 \ ball 0 (3 / 2) ⊆ D) :
    IsSupportedFamily (D ×ˢ Ioo (-δ) δ) (turn ε r ℓ) := by
  refine isSupportedFamily_turn hε hr hℓc fun p hp hpr => ⟨hD ?_, ?_⟩
  · have h1 : |p.1.im + 4 - ℓ p.1.re| ≤ 3 / 4 := by
      have h2 := (norm_across_ge (p := p) (ℓ := ℓ) hε).trans (hpr.trans hr')
      by_contra! h3
      nlinarith
    have h2 := hℓ.three_le _ h1
    refine ⟨mem_closedBall_zero_iff.2 ?_, fun h4 => by linarith [mem_ball_zero_iff.1 h4]⟩
    have h3 := hℓ.nonneg p.1.re
    have h4 := hℓ.le p.1.re
    have h5 := abs_le.1 h1
    have h6 := abs_le.1 hp
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [Complex.sq_norm, normSq_apply]
    nlinarith
  · exact abs_lt.1 ((abs_im_le_norm (across ε ℓ p)).trans_lt (hpr.trans_lt hrδ))

/-- Outside the disc of radius `7` the turned walls do not depend on the graph. -/
theorem turn_mem_walls_zero_iff (hε : 0 < ε) (hr : ε < r) (hr' : r ≤ 3 / 2 * ε)
    (hp : 7 ≤ ‖p.1‖) :
    turn ε r 0 (-1) p ∈ walls ε 0 ↔ turn ε r lift (-1) p ∈ walls ε lift := by
  rcases le_or_gt (9 / 2) |p.1.re| with h | h
  · have h1 : lift p.1.re = (0 : ℝ → ℝ) p.1.re := lift_of_le_abs h
    have h2 : turn ε r lift (-1) p = turn ε r 0 (-1) p := by
      simp only [turn, across, ofAcross, h1]
    have h3 : lift (turn ε r 0 (-1) p).1.re = (0 : ℝ → ℝ) (turn ε r 0 (-1) p).1.re := h1
    rw [h2, walls, walls, mem_ofPred_eq, mem_ofPred_eq, h3]
  · have h1 : 5 < |p.1.im| := by
      by_contra! h2
      have h3 : ‖p.1‖ ^ 2 < 7 ^ 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 h2, abs_lt.1 h]
      exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) h3).not_ge hp
    have h2 : ∀ ℓ : ℝ → ℝ, IsAround ℓ → 1 < |p.1.im + 4 - ℓ p.1.re| := fun ℓ hℓ => by
      have h3 := hℓ.nonneg p.1.re
      have h4 := hℓ.le p.1.re
      rcases lt_abs.1 h1 with h5 | h5
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith))
    have h3 : ∀ ℓ : ℝ → ℝ, IsAround ℓ → turn ε r ℓ (-1) p ∉ walls ε ℓ := fun ℓ hℓ => by
      have h4 := h2 ℓ hℓ
      rw [turn_of_le hε hr (hr'.trans (le_trans (by nlinarith) (norm_across_ge hε)))]
      rintro ⟨-, h5 | h5⟩
      · linarith
      · rw [h5] at h4
        norm_num at h4
    exact iff_of_false (h3 0 isAround_zero) (h3 lift isAround_lift)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {q : ℂ × ℝ → M} {D : Set ℂ}

/-- **The standard upright slide.**  A framed link is in a chart an upright annulus over a circle
and an upright ribbon over a straight line below the circle.  By isotopies and slides the ribbon is
moved across the circle, and nothing changes outside the chart. -/
theorem exists_standardSlide [BoundarylessManifold I M] (hD : IsOpen D)
    (hDA : closedBall 0 10 \ ball 0 (3 / 2) ⊆ D)
    (hq : ∀ p ∈ D ×ˢ Ioo (-δ) δ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) I ∞ q p)
    (hi : InjOn q (D ×ˢ Ioo (-δ) δ)) (hε : 0 < ε) (hεδ : ε < δ) {L : FramedLink I M}
    (hL : ∀ p ∈ D ×ˢ Ioo (-δ) δ, q p ∈ (L : Set M) ↔ p ∈ walls ε 0) :
    ∃ L' : FramedLink I M,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (∀ p ∈ D ×ˢ Ioo (-δ) δ, q p ∈ (L' : Set M) ↔ p ∈ walls ε lift) ∧
      ∀ x ∉ q '' (D ×ˢ Ioo (-δ) δ), x ∈ (L' : Set M) ↔ x ∈ (L : Set M) := by
  have := L.t2Space
  set O := D ×ˢ Ioo (-δ) δ with hO
  have hOo : IsOpen O := hD.prod isOpen_Ioo
  obtain ⟨r, hr, hr'⟩ : ∃ r, ε < r ∧ r < min δ (3 / 2 * ε) :=
    exists_between (lt_min hεδ (by linarith))
  have hrδ := hr'.trans_le (min_le_left _ _)
  have hr2 := (hr'.trans_le (min_le_right _ _)).le
  obtain ⟨ν, hν, hν'⟩ : ∃ ν, 0 < ν ∧ ν < min 1 ((δ - ε) / (2 * ε)) :=
    exists_between (lt_min one_pos (div_pos (by linarith) (by positivity)))
  have hν1 := hν'.trans_le (min_le_left _ _)
  have hνδ : ε * (1 + 2 * ν) < δ := by
    have h1 := (lt_div_iff₀ (by positivity)).1 (hν'.trans_le (min_le_right _ _))
    linarith
  -- the ribbon turns into the plane
  have hT₀ := isSupportedFamily_turn_prod hε hr hr2 hrδ isAround_zero contDiff_const hDA
  have hT := isSupportedFamily_turn_prod hε hr hr2 hrδ isAround_lift contDiff_lift hDA
  obtain ⟨L₁, h₁, hL₁, hL₁'⟩ := exists_isotopicB_of_isSupportedFamily hT₀ hOo hq hi L
  have hL₁p : ∀ p ∈ O, q p ∈ (L₁ : Set M) ↔ turn ε r 0 (-1) p ∈ walls ε 0 := fun p hp => by
    have h1 := hL₁ _ (hT₀.mapsTo (-1) hp)
    rw [turn_turn hε.ne', add_neg_cancel, turn_zero hε.ne'] at h1
    exact h1.trans (hL _ (hT₀.mapsTo (-1) hp))
  -- the plane disc with a hole
  set U : Set ℂ := {z | 1 - ν < ‖z‖} ∩ ball 0 10
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hU0 : ∀ z ∈ U, z ≠ 0 := fun z hz => norm_pos_iff.1 (by linarith [hz.1.out])
  have hUO : MapsTo (stand ε ν) U O := fun z hz => by
    have h1 := norm_stand_fst (ε := ε) (ν := ν) (hU0 z hz)
    refine ⟨hDA ⟨?_, ?_⟩, abs_lt.1 ((abs_standHeight_le hε hν hz.1.out.le).trans_lt hνδ)⟩
    · rw [mem_closedBall_zero_iff, h1]
      exact (standRadius_lt (by norm_num) (mem_ball_zero_iff.1 hz.2)).le
    · rw [mem_ball_zero_iff, h1, not_lt]
      exact three_halves_le_standRadius
  have hAU : closedBall 0 7 \ ball 0 1 ⊆ U := fun z hz => by
    have h1 := mem_closedBall_zero_iff.1 hz.1
    have h2 := hz.2
    rw [mem_ball_zero_iff, not_lt] at h2
    exact ⟨by show 1 - ν < ‖z‖; linarith, mem_ball_zero_iff.2 (by linarith)⟩
  have he : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (q ∘ stand ε ν) U := fun z hz =>
    ((hq _ (hUO hz)).contMDiffAt.comp z (contDiffAt_stand (hU0 z hz)).contMDiffAt).contMDiffWithinAt
  have hi' : InjOn (q ∘ stand ε ν) U := hi.comp ((injOn_stand hε hν).mono fun z hz => hU0 z hz) hUO
  have hd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) I (q ∘ stand ε ν) z) := fun z hz => by
    have h1 := hq _ (hUO hz)
    rw [mfderiv_comp z (h1.contMDiffAt.mdifferentiableAt (by simp))
      ((contDiffAt_stand (hU0 z hz)).differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv, ← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_fderiv_stand hε hν (hU0 z hz))
  set R : Set M := (L₁ : Set M) \ q '' (O ∩ {p | ‖p.1‖ < 7}) with hRdef
  have hR : IsClosed R := L₁.isClosed_coe.sdiff (isOpen_image_of_isLocalDiffeomorphAt
    (hOo.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
    fun p hp => hq p hp.1)
  have hnorm : ∀ z ∈ closedBall (0 : ℂ) 7 \ ball 0 1, ‖(stand ε ν z).1‖ ≤ 7 := fun z hz => by
    rw [norm_stand_fst (hU0 z (hAU hz))]
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h | h
    · exact (standRadius_lt (by norm_num) h).le
    · exact (standRadius_of_ge (by linarith)).trans_le h.le
  have hRe : Disjoint R ((q ∘ stand ε ν) '' (ball 0 7 \ ball 0 1)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨-, h1⟩ ⟨z, hz, rfl⟩
    have hzU := hAU ⟨ball_subset_closedBall hz.1, hz.2⟩
    refine h1 ⟨_, ⟨hUO hzU, ?_⟩, rfl⟩
    show ‖(stand ε ν z).1‖ < 7
    rw [norm_stand_fst (hU0 z hzU)]
    exact standRadius_lt (by norm_num) (mem_ball_zero_iff.1 hz.1)
  -- the part of the walls in the disc
  set S : (ℝ → ℝ) → Set ℂ := fun ℓ => (closedBall (0 : ℂ) 7 \ ball 0 1) ∩
    (ring 0 1 ∪ {z | |z.im + 4 - ℓ z.re| ≤ 1 / 2}) with hS
  have hSp : ∀ ℓ, IsAround ℓ → ∀ p ∈ O, ‖p.1‖ ≤ 7 →
      (q p ∈ (q ∘ stand ε ν) '' S ℓ ↔ turn ε r ℓ (-1) p ∈ walls ε ℓ) := fun ℓ hℓ p hp hp7 => by
    rw [turn_mem_walls_iff hε hr hr2 hℓ ((abs_re_le_norm _).trans hp7),
      ← mem_image_stand_iff hε hν hν1.le hℓ hp7, image_comp]
    refine ⟨?_, mem_image_of_mem q⟩
    rintro ⟨p', hp', h⟩
    have h1 : p' ∈ O := by
      obtain ⟨z, hz, rfl⟩ := hp'
      exact hUO (hAU hz.1)
    rwa [← hi h1 hp h]
  have hL₁e : (L₁ : Set M) = R ∪ (q ∘ stand ε ν) '' S 0 := by
    apply Subset.antisymm
    · intro x hx
      by_cases h : x ∈ q '' (O ∩ {p | ‖p.1‖ < 7})
      · obtain ⟨p, ⟨hp, hp7⟩, rfl⟩ := h
        exact Or.inr ((hSp 0 isAround_zero p hp hp7.out.le).2 ((hL₁p p hp).1 hx))
      · exact Or.inl ⟨hx, h⟩
    · rintro x (hx | ⟨z, hz, rfl⟩)
      · exact hx.1
      · have hz1 := hUO (hAU hz.1)
        exact (hL₁p _ hz1).2 ((hSp 0 isAround_zero _ hz1 (hnorm z hz.1)).1 ⟨z, hz, rfl⟩)
  obtain ⟨L₂, h₂, hL₂⟩ := exists_localSlide hU hAU he hi' hd hR hRe (L := L₁) (by
    rw [hL₁e]
    simp [hS])
  have hL₂e : (L₂ : Set M) = R ∪ (q ∘ stand ε ν) '' S lift := hL₂
  have hSO : ∀ ℓ, (q ∘ stand ε ν) '' S ℓ ⊆ q '' O := fun ℓ => by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem q (hUO (hAU hz.1))
  have hL₂p : ∀ p ∈ O, q p ∈ (L₂ : Set M) ↔ turn ε r lift (-1) p ∈ walls ε lift := fun p hp => by
    rw [hL₂e]
    rcases lt_or_ge ‖p.1‖ 7 with h | h
    · rw [← hSp lift isAround_lift p hp h.le]
      exact or_iff_right fun h1 => h1.2 ⟨p, ⟨hp, h⟩, rfl⟩
    · constructor
      · rintro (h1 | ⟨z, hz, hzp⟩)
        · exact (turn_mem_walls_zero_iff hε hr hr2 h).1 ((hL₁p p hp).1 h1.1)
        · have h2 : stand ε ν z = p := hi (hUO (hAU hz.1)) hp hzp
          exact (hSp lift isAround_lift p hp (h2 ▸ hnorm z hz.1)).1 ⟨z, hz, hzp⟩
      · refine fun h1 => Or.inl ⟨(hL₁p p hp).2 ((turn_mem_walls_zero_iff hε hr hr2 h).2 h1), ?_⟩
        rintro ⟨p', ⟨hp', hp7⟩, h2⟩
        rw [hi hp' hp h2] at hp7
        exact hp7.out.not_ge h
  -- the ribbon turns back
  obtain ⟨Θ', hΘ', hinv⟩ := hT.exists_inverse
  obtain ⟨L₃, h₃, hL₃, hL₃'⟩ := exists_isotopicB_of_isSupportedFamily hΘ' hOo hq hi L₂
  refine ⟨L₃, .trans _ _ _ (.rel _ _ (Or.inl h₁)) (.trans _ _ _ h₂ (.rel _ _ (Or.inl h₃))),
    fun p hp => ?_, fun x hx => ?_⟩
  · have h1 := hL₃ _ (hT.mapsTo 1 hp)
    rw [(hinv 1 p).1] at h1
    refine h1.trans ((hL₂p _ (hT.mapsTo 1 hp)).trans ?_)
    rw [turn_turn hε.ne', neg_add_cancel, turn_zero hε.ne']
  · refine (hL₃' x hx).trans (Iff.trans ?_ (hL₁' x hx))
    show x ∈ (L₂ : Set M) ↔ x ∈ (L₁ : Set M)
    rw [hL₂e]
    refine ⟨fun h => (h.resolve_right fun h1 => hx (hSO _ h1)).1, fun h => Or.inl ⟨h, ?_⟩⟩
    exact fun h1 => hx (image_mono inter_subset_left h1)

end FurtherNotions.KirbyErase

end
