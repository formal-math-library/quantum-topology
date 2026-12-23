/-
The strands that run through a standing 1-handle slide off it over the innermost one.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.ArchTangles
import Canon.Lemmas.FurtherNotions.KirbyErase.PageChart
import Canon.Lemmas.FurtherNotions.KirbyErase.PageCurves
import Canon.Lemmas.FurtherNotions.KirbyErase.UprightSlides

/-!
# Strands slide off a standing 1-handle

Above a standing 1-handle the innermost legs on its two feet are joined by a cap.  The other strands
that run through the handle slide over this cap and become cups above it.

## Main results

* `FurtherNotions.KirbyErase.exists_pageSlides`: the slides, in the coordinates of the page.
-/

open Set Function Manifold Metric Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

variable {n i j : ℕ} {b b' h₀ h₁ : ℝ} {z : ℂ}

/-- The least height of the cup `j` in the coordinates of the page. -/
def cupLevel (n j : ℕ) : ℝ :=
  21 / 4 + (j + 1) / (n + 1)

/-- The least height of a cup in the coordinates of the page is `5 / 4` more than its height in the
box. -/
theorem cupLevel_eq (n j : ℕ) : cupLevel n j = cupHeight n j + 5 / 4 := by
  rw [cupLevel, cupHeight]
  ring

/-- The cups with a larger number are higher, in the coordinates of the page. -/
theorem cupLevel_lt_cupLevel (h : i < j) : cupLevel n i < cupLevel n j := by
  rw [cupLevel_eq, cupLevel_eq]
  linarith [cupHeight_lt_cupHeight (n := n) h]

/-- The cups turn between the heights `21 / 4` and `25 / 4` in the coordinates of the page. -/
theorem cupLevel_mem (h : j < n) : cupLevel n j ∈ Ioo (21 / 4 : ℝ) (25 / 4) := by
  have := cupHeight_mem h
  rw [cupLevel_eq]
  constructor <;> linarith

/-- The norm of the coordinate is the sum of the squares of the distance and of the height times
`1 / 16`. -/
theorem norm_eq_add_sq (z : ℂ) :
    ‖z‖ = pageDistance z ^ 2 + (1 / 16 * pageHeight (1 / 16) z) ^ 2 := by
  rw [sq_pageDistance, sq_pageHeight (by norm_num)]
  ring

/-- Points below the height `33 / 4` and near the middle lie in the domain of the chart, if those
near the handle stay away from its middle. -/
theorem mem_pageDomain (hz : pageHeight (1 / 16) z < 3 / 2 → 5 / 64 ≤ ‖z‖)
    (hX : pageDistance z < 3 / 4) (hH : pageHeight (1 / 16) z < 33 / 4) : z ∈ pageDomain := by
  have h1 := norm_eq_add_sq z
  have h2 := pageHeight_nonneg (η := 1 / 16) (by norm_num) z
  have h3 := pageDistance_nonneg z
  obtain h | h := lt_or_ge (pageHeight (1 / 16) z) (3 / 2)
  · have := hz h
    exact Or.inl ⟨h, by nlinarith, hX⟩
  · refine Or.inr ⟨by linarith, hH, ?_⟩
    rw [abs_re (η := 1 / 16) (by norm_num)]
    nlinarith

/-- The legs at the distance `b` lie on the cup of half width `b` or below it. -/
theorem cupFun_nonneg_of_eq (hz : pageDistance z = b) : 0 ≤ cupFun b h₀ z := by
  rw [cupFun, hz, ← mul_sub]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (le_flare _))

/-- A cup lies above its least height. -/
theorem le_pageHeight_of_cupFun_eq_zero (hb : 0 < b) (hz : cupFun b h₀ z = 0) :
    h₀ ≤ pageHeight (1 / 16) z := by
  have h1 := mul_nonneg (sq_nonneg (pageDistance z)) (flare_pos (pageHeight (1 / 16) z - h₀)).le
  have h2 : 0 ≤ b ^ 2 * (pageHeight (1 / 16) z - h₀) := by
    rw [cupFun] at hz
    linarith
  linarith [nonneg_of_mul_nonneg_right h2 (by positivity)]

/-- Narrower cups that stand higher lie above. -/
theorem cupFun_pos (hb' : 0 < b') (hb : b' < b) (hh : h₀ < h₁) (hz : cupFun b h₀ z = 0) :
    0 < cupFun b' h₁ z := by
  have h1 := le_pageHeight_of_cupFun_eq_zero (hb'.trans hb) hz
  set X := pageDistance z
  set u := pageHeight (1 / 16) z - h₀ with hu
  have hz' : X ^ 2 * flare u = b ^ 2 * u := sub_eq_zero.1 hz
  have hw : pageHeight (1 / 16) z - h₁ = u - (h₁ - h₀) := by rw [hu]; ring
  have hu0 : 0 ≤ u := sub_nonneg.2 h1
  have hfu := flare_pos u
  rw [cupFun, hw, sub_pos]
  set w := u - (h₁ - h₀) with hw'
  have hwu : w < u := by rw [hw']; linarith
  have hfw := flare_pos w
  obtain hw0 | hw0 := lt_or_ge 0 w
  · have h2 := mul_flare_le hw0.le hwu.le
    have h3 : b ^ 2 * w * flare u ≤ X ^ 2 * flare w * flare u := by
      calc b ^ 2 * w * flare u = b ^ 2 * (w * flare u) := by ring
        _ ≤ b ^ 2 * (u * flare w) := by gcongr
        _ = X ^ 2 * flare w * flare u := by linear_combination -flare w * hz'
    have h4 : b' ^ 2 * w < b ^ 2 * w := by gcongr
    exact h4.trans_le (le_of_mul_le_mul_right h3 hfu)
  · obtain hw1 | hw1 := hw0.lt_or_eq
    · have h2 : b' ^ 2 * w < 0 := mul_neg_of_pos_of_neg (by positivity) hw1
      exact h2.trans_le (by positivity)
    · rw [hw1, mul_zero]
      have h2 : 0 < b ^ 2 * u := by
        have : 0 < b := hb'.trans hb
        have : 0 < u := by linarith
        positivity
      rw [← hz'] at h2
      exact mul_pos (pos_of_mul_pos_left h2 hfu.le) (flare_pos 0)

/-- The strands and the cups in their place, as graphs over the same line. -/
theorem exists_graphs (n : ℕ) : ∃ g : ℕ → ℝ → ℝ, ∀ j < n, ContDiff ℝ ∞ (g j) ∧
    ∀ z : ℂ, (z.im < g j z.re ↔ 0 < cupFun (half n j) (cupLevel n j) z) ∧
      (z.im = g j z.re ↔ cupFun (half n j) (cupLevel n j) z = 0) := by
  have h : ∀ j, ∃ g : ℝ → ℝ, j < n → ContDiff ℝ ∞ g ∧
      ∀ z : ℂ, (z.im < g z.re ↔ 0 < cupFun (half n j) (cupLevel n j) z) ∧
        (z.im = g z.re ↔ cupFun (half n j) (cupLevel n j) z = 0) := fun j => by
    by_cases hj : j < n
    · obtain ⟨g, hg⟩ := exists_cupFun (b := half n j) (h₀ := cupLevel n j)
        (by linarith [(half_mem hj.le).1]) (by linarith [(cupLevel_mem hj).1])
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose g hg using h
  exact ⟨g, hg⟩

variable {R : Region} {Z ε : ℝ}

/-- **The strands that run through a standing 1-handle slide off it** over the cap that joins the
innermost legs, and become cups. -/
theorem exists_pageSlides (h : IsPage R i Z (33 / 4)) (x₀ : R.Front) (hε : 0 < ε)
    {L : FramedLink (𝓡 3) R.Front}
    (hL : ∀ z ∈ pageDomain, ∀ y, pageChart R i Z (1 / 16) x₀ (z, y) ∈ L ↔
      |y| ≤ ε ∧ ((∃ j < n, pageDistance z = half n j) ∨ capFun (half n n) z = 0)) :
    ∃ L' : FramedLink (𝓡 3) R.Front,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (∀ z ∈ pageDomain, ∀ y, pageChart R i Z (1 / 16) x₀ (z, y) ∈ L' ↔
        |y| ≤ ε ∧ ((∃ j < n, cupFun (half n j) (cupLevel n j) z = 0) ∨
          capFun (half n n) z = 0)) ∧
      ∀ x, x ∉ pageChart R i Z (1 / 16) x₀ '' (pageDomain ×ˢ univ) → (x ∈ L' ↔ x ∈ L) := by
  have := L.isManifold
  have := L.t2Space
  have hη : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨ha, ha'⟩ := half_mem (le_refl n)
  have hUo : IsOpen pageDomain := (isOpen_nearDomain _).union (isOpen_farDomain _ _)
  -- the cap becomes a circle
  obtain ⟨O, hO⟩ : ∃ O : Set ℂ, O = pageDomain ∩ ((⋂ j ∈ Iio n, {z | pageDistance z < half n j}) ∩
      {z | pageHeight (1 / 16) z < 21 / 4}) := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hO]
    exact hUo.inter (((finite_Iio n).isOpen_biInter fun j _ =>
      isOpen_lt continuous_pageDistance continuous_const).inter
        (isOpen_lt (continuous_pageHeight _) continuous_const))
  obtain ⟨Θ, hΘ, hΘ1⟩ := exists_roundCap ha hOo fun z hz => by
    have h1 := norm_eq_add_sq z
    have h2 := pageHeight_nonneg hη z
    have h3 := pageDistance_nonneg z
    simp only [hO, mem_inter_iff, mem_iInter, mem_Iio, mem_ofPred_eq]
    obtain ⟨hz, hz'⟩ | ⟨hz, hz'⟩ := hz
    · obtain ⟨h4, h5⟩ := le_of_capFun_nonpos (by linarith) hz'
      exact ⟨mem_pageDomain (fun _ => hz) (by linarith) (by linarith),
        fun j hj => h4.trans_lt (half_lt_half hj), by linarith⟩
    · have h4 : pageDistance z < 5 / 16 := by nlinarith
      have h5 : pageHeight (1 / 16) z < 21 / 4 := by nlinarith
      refine ⟨mem_pageDomain (fun h6 => ?_) (by linarith) (by linarith),
        fun j hj => h4.trans (half_mem hj.le).1, h5⟩
      rw [capFun, flare_of_one_le (by linarith), div_self (by linarith)] at hz'
      nlinarith
  have hΘU : ∀ z, Θ 1 z ∈ pageDomain ↔ z ∈ pageDomain :=
    (hΘ.mono (hO.subset.trans inter_subset_left)).mem_iff 1
  have hiff : ∀ P : ℂ → Prop, (∀ z ∈ O, ¬ P z) → ∀ z, P (Θ 1 z) ↔ P z := fun P hP z => by
    by_cases hz : z ∈ O
    · exact iff_of_false (hP _ ((hΘ.mem_iff 1 z).2 hz)) (hP _ hz)
    · rw [hΘ.eq_of_notMem 1 hz]
  have hleg : ∀ z, (∃ j < n, pageDistance (Θ 1 z) = half n j) ↔
      ∃ j < n, pageDistance z = half n j := by
    refine hiff (fun z => ∃ j < n, pageDistance z = half n j) ?_
    rintro z hz ⟨j, hj, e⟩
    simp only [hO, mem_inter_iff, mem_iInter, mem_Iio, mem_ofPred_eq] at hz
    exact (hz.2.1 j hj).ne e
  have hcup : ∀ z, (∃ j < n, cupFun (half n j) (cupLevel n j) (Θ 1 z) = 0) ↔
      ∃ j < n, cupFun (half n j) (cupLevel n j) z = 0 := by
    refine hiff (fun z => ∃ j < n, cupFun (half n j) (cupLevel n j) z = 0) ?_
    rintro z hz ⟨j, hj, e⟩
    simp only [hO, mem_inter_iff, mem_iInter, mem_Iio, mem_ofPred_eq] at hz
    have h1 := le_pageHeight_of_cupFun_eq_zero (by linarith [(half_mem hj.le).1]) e
    linarith [(cupLevel_mem hj).1]
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  -- the chart in which the cap is a circle
  obtain ⟨q, hq⟩ : ∃ q : ℂ × ℝ → R.Front, q = fun p =>
      pageChart R i Z (1 / 16) x₀ (Θ 1 p.1, p.2) := ⟨_, rfl⟩
  have hqd : ∀ p ∈ pageDomain ×ˢ (univ : Set ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun p : ℂ × ℝ => (Θ 1 p.1, p.2)) p :=
      isLocalDiffeomorphAt_of_leftInverse rfl (g := fun p : ℂ × ℝ => (Θ' 1 p.1, p.2))
        (Filter.Eventually.of_forall fun y =>
          (((hΘ.contDiff 1).comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
        ((((hΘ'.contDiff 1).comp contDiff_fst).prodMk contDiff_snd).differentiable (by simp))
        (Filter.Eventually.of_forall fun y => Prod.ext (hinv 1 y.1).1 rfl)
    rw [hq]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) _ h1
      (h.isLocalDiffeomorphAt_pageChart hη x₀ ((hΘU p.1).2 hp.1))
  have hqi : InjOn q (pageDomain ×ˢ univ) := fun p hp p' hp' e => by
    rw [hq] at e
    have h1 := Prod.mk.inj (h.injOn_pageChart hη x₀ (x₁ := (Θ 1 p.1, p.2))
      (x₂ := (Θ 1 p'.1, p'.2)) ⟨(hΘU p.1).2 hp.1, mem_univ _⟩ ⟨(hΘU p'.1).2 hp'.1, mem_univ _⟩ e)
    exact Prod.ext ((hΘ.bijective 1).1 h1.1) h1.2
  have hsub : pageDomain ×ˢ Ioo (-(ε + 1)) (ε + 1) ⊆ pageDomain ×ˢ univ :=
    prod_mono_right (subset_univ _)
  obtain ⟨g, hg⟩ := exists_graphs n
  have hb : ∀ j < n, 5 / 16 < half n j := fun j hj => (half_mem hj.le).1
  have hb0 : ∀ j < n, 0 < half n j := fun j hj => by linarith [hb j hj]
  have hgle : ∀ j < n, ∀ z : ℂ, z.im ≤ g j z.re ↔ 0 ≤ cupFun (half n j) (cupLevel n j) z :=
    fun j hj z => by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ((hg j hj).2 z).1, ((hg j hj).2 z).2,
        eq_comm (a := (0 : ℝ))]
  have hre : ∀ x y : ℝ, (x + y * Complex.I : ℂ).re = x := fun x y => by simp
  have him : ∀ x y : ℝ, (x + y * Complex.I : ℂ).im = y := fun x y => by simp
  -- the points of the parabolas and of the cups
  have hf1 : ∀ j < n, ∀ x : ℝ, pageDistance (x + legGraph (half n j) x * Complex.I) = half n j :=
    fun j hj x => (eq_legGraph_iff (hb0 j hj)).1 (by rw [hre, him])
  have hg1 : ∀ j < n, ∀ x : ℝ,
      cupFun (half n j) (cupLevel n j) (x + g j x * Complex.I) = 0 :=
    fun j hj x => ((hg j hj).2 _).2.1 (by rw [hre, him])
  have hfg : ∀ j < n, ∀ x, legGraph (half n j) x ≤ g j x := fun j hj x => by
    have h1 := (hgle j hj _).2 (cupFun_nonneg_of_eq (hf1 j hj x))
    rwa [hre, him] at h1
  have hs : ∀ j < n, ∀ x, 2 * (1 / 16) * half n j * (cupLevel n j + 1) ≤ |x| →
      legGraph (half n j) x = g j x := fun j hj x hx => by
    have h1 := abs_re hη (x + legGraph (half n j) x * Complex.I)
    have h2 := hb0 j hj
    rw [hre, hf1 j hj x] at h1
    rw [h1] at hx
    have h3 := le_of_mul_le_mul_left hx (by positivity)
    have h4 := ((hg j hj).2 (x + legGraph (half n j) x * Complex.I)).2.2 (by
      rw [cupFun, hf1 j hj x, flare_of_one_le (by linarith), sub_self])
    rwa [hre, him] at h4
  have hfρ : ∀ j < n, ∀ x : ℝ, 5 / 64 < ‖(x + legGraph (half n j) x * Complex.I : ℂ)‖ :=
    fun j hj x => by
      rw [norm_eq_add_sq, hf1 j hj x]
      nlinarith [hb j hj, sq_nonneg (1 / 16 * pageHeight (1 / 16)
        (x + legGraph (half n j) x * Complex.I : ℂ))]
  have hgρ : ∀ j < n, ∀ x : ℝ, 5 / 64 < ‖(x + g j x * Complex.I : ℂ)‖ := fun j hj x => by
    have h1 := le_pageHeight_of_cupFun_eq_zero (hb0 j hj) (hg1 j hj x)
    have h2 := (cupLevel_mem hj).1
    rw [norm_eq_add_sq]
    nlinarith [sq_nonneg (pageDistance (x + g j x * Complex.I : ℂ))]
  have hf0 : ∀ j < n, legGraph (half n j) 0 < 0 := fun j hj => by
    have := pow_pos (hb0 j hj) 2
    simpa [legGraph] using this
  have hg0 : ∀ j < n, 0 < g j 0 := fun j hj => by
    have h1 := pow_pos (hb0 j hj) 2
    have h2 := (cupLevel_mem hj).1
    have h3 : 0 < half n j ^ 2 * cupLevel n j := mul_pos h1 (by linarith)
    exact ((hg j hj).2 0).1.2 (by simpa [cupFun, pageDistance, pageHeight] using h3)
  have hff : ∀ j < n, ∀ i < j, ∀ x, legGraph (half n i) x < legGraph (half n j) x :=
    fun j hj i hi x => by
      have h1 := half_lt_half (n := n) hi
      have h2 := (legGraph_le_iff (hb0 i (hi.trans hj))).2 ((hf1 j hj x).trans_le h1.le)
      have h3 := fun e => h1.ne
        ((hf1 j hj x).symm.trans ((eq_legGraph_iff (hb0 i (hi.trans hj))).1 e))
      rw [hre, him] at h2 h3
      exact h2.lt_of_ne fun e => h3 e.symm
  have hgg : ∀ j < n, ∀ i < j, ∀ x, g i x < g j x := fun j hj i hi x => by
    have h1 := ((hg j hj).2 _).1.2 (cupFun_pos (hb0 j hj) (half_lt_half hi)
      (cupLevel_lt_cupLevel hi) (hg1 i (hi.trans hj) x))
    rwa [hre, him] at h1
  have hUfg : ∀ j < n, ∀ z : ℂ, |z.re| ≤ 2 * (1 / 16) * half n j * (cupLevel n j + 1) →
      legGraph (half n j) z.re ≤ z.im → z.im ≤ g j z.re → 5 / 64 ≤ ‖z‖ → z ∈ pageDomain := by
    intro j hj z h1 h2 h3 h4
    have h5 := (legGraph_le_iff (hb0 j hj)).1 h2
    have h6 := (half_mem hj.le).2
    refine mem_pageDomain (fun _ => h4) (by linarith) (not_le.1 fun h7 => ?_)
    have h8 := (cupLevel_mem hj).2
    have h9 := (hgle j hj z).1 h3
    rw [cupFun, flare_of_one_le (by linarith), ← sub_mul] at h9
    have h10 := nonneg_of_mul_nonneg_left h9 (by linarith)
    have h11 : pageDistance z = half n j := h5.antisymm
      ((pow_le_pow_iff_left₀ (hb0 j hj).le (pageDistance_nonneg z) two_ne_zero).1 (by linarith))
    have h12 := hb0 j hj
    rw [abs_re hη, h11] at h1
    linarith [le_of_mul_le_mul_left h1 (by positivity)]
  have hL' : ∀ z ∈ pageDomain, ∀ y, |y| < ε + 1 → (q (z, y) ∈ (L : Set R.Front) ↔
      |y| ≤ ε ∧ (‖z‖ = 5 / 64 ∨ ∃ j < n, z.im = legGraph (half n j) z.re)) := by
    intro z hz y _
    rw [hq]
    refine (hL _ ((hΘU z).2 hz) y).trans (and_congr_right' ?_)
    rw [hleg, hΘ1, or_comm]
    exact or_congr_right (exists_congr fun j => and_congr_right fun hj =>
      (eq_legGraph_iff (hb0 j hj)).symm)
  obtain ⟨L', k1, k2, k3⟩ := exists_uprightSlides hUo
    (fun p hp => (hqd p (hsub hp)).contMDiffAt.contMDiffWithinAt) (hqi.mono hsub)
    (fun p hp => ((hqd p (hsub hp)).mfderivToContinuousLinearEquiv (by simp)).injective)
    hε (lt_add_one ε) (by norm_num) (fun j _ => contDiff_legGraph _) (fun j hj => (hg j hj).1)
    hfg hs hfρ hgρ hf0 hg0 hff hgg hUfg hL'
  refine ⟨L', k1, fun z hz y => ?_, fun x hx => k3 x ?_⟩
  · obtain ⟨w, rfl⟩ := (hΘ.bijective 1).2 z
    have hw := (hΘU w).1 hz
    by_cases hy : |y| < ε + 1
    · have h1 := k2 w hw y hy
      rw [hq] at h1
      refine h1.trans (and_congr_right' ?_)
      rw [hcup, hΘ1, or_comm]
      exact or_congr_left (exists_congr fun j => and_congr_right fun hj => ((hg j hj).2 w).2)
    · have h1 : pageChart R i Z (1 / 16) x₀ (Θ 1 w, y) ∈ L' ↔
          pageChart R i Z (1 / 16) x₀ (Θ 1 w, y) ∈ L := k3 _ fun ⟨p, hp, e⟩ => by
        obtain rfl := hqi (hsub hp) (x₂ := (w, y)) ⟨hw, mem_univ _⟩ (by rw [e, hq])
        exact hy (abs_lt.2 hp.2)
      rw [h1, hL _ hz]
      exact iff_of_false (fun h2 => hy (by linarith [h2.1])) fun h2 => hy (by linarith [h2.1])
  · rintro ⟨p, hp, rfl⟩
    rw [hq] at hx
    exact hx ⟨(Θ 1 p.1, p.2), ⟨(hΘU p.1).2 hp.1, mem_univ _⟩, rfl⟩

end FurtherNotions.KirbyErase

end
