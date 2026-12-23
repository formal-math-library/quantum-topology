/-
The disc of the columns over a core of the start.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CoreBands
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Finger

/-!
# The disc below a core

Over a core whose points are no feet the columns, up to the top of the finger, form a disc in the
part below.  Its rim is where the part below has its frontier: the bottom and the top of those
columns.  Only the disc and this core have to miss the feet; no regularity is used.

## Main results

* `FloerTheory.BorderedSides.exists_coreDisc`: the disc.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BorderedFloer Canon

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The point of the core at the parameter `t`, outside the disc of radius one half. -/
private def corePoint (Z : PointedMatchedCircle k) (p : Fin (4 * k)) (t : ℝ) : Z.Surface :=
  Z.sideMap p ((Real.log 2 * t : ℝ) : ℂ)

private theorem abs_log_two_mul {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |Real.log 2 * t| ≤ Real.log 2 := by
  rw [abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
  exact mul_le_of_le_one_right (Real.log_pos one_lt_two).le (abs_le.2 ht)

private theorem continuousOn_corePoint (p : Fin (4 * k)) :
    ContinuousOn (corePoint Z p) (Icc (-1) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((Z.isOpenEmbedding_sideEmb p).continuous.comp (Continuous.subtype_mk
    (f := fun t : Icc (-1 : ℝ) 1 => ((Real.log 2 * t.1 : ℝ) : ℂ)) (by fun_prop)
    fun t => PointedMatchedCircle.ofReal_mem_sideBox p (abs_log_two_mul t.2))).congr fun t => rfl

private theorem injOn_corePoint (p : Fin (4 * k)) : InjOn (corePoint Z p) (Icc (-1) 1) := by
  intro s hs t ht h
  have := congrArg Subtype.val ((Z.isOpenEmbedding_sideEmb p).injective
    (a₁ := ⟨_, PointedMatchedCircle.ofReal_mem_sideBox p (abs_log_two_mul hs)⟩)
    (a₂ := ⟨_, PointedMatchedCircle.ofReal_mem_sideBox p (abs_log_two_mul ht)⟩) h)
  exact mul_left_cancel₀ (Real.log_pos one_lt_two).ne' (Complex.ofReal_inj.1 this)

private theorem image_corePoint {i : Fin (2 * k)} {p : Fin (4 * k)} (hp : Z.matching p = i) :
    corePoint Z p '' Icc (-1) 1 = PointedMatchedCircle.Surface.handleCore Z i := by
  have hl := Real.log_pos one_lt_two
  rw [Z.handleCore_eq hp]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨_, PointedMatchedCircle.ofReal_mem_sideBox p (abs_log_two_mul ht)⟩,
      ⟨Complex.ofReal_im _, (congrArg abs (Complex.ofReal_re _)).trans_le (abs_log_two_mul ht)⟩,
      rfl⟩
  · rintro ⟨⟨w, hw⟩, ⟨him, hre⟩, rfl⟩
    refine ⟨w.re / Real.log 2, abs_le.1 ?_, ?_⟩
    · rw [abs_div, abs_of_pos hl]
      exact (div_le_one hl).2 hre
    · show Z.sideMap p _ = Z.sideMap p w
      congr 1
      rw [mul_div_cancel₀ _ hl.ne']
      exact Complex.ext (by simp) (by simpa using him.symm)

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

/-- Along a core the top of the finger vanishes exactly at the two ends. -/
private theorem fingerTop_corePoint (hc : 0 < c) (ψ : Z.Surface ≃ₜ M.carrier) (p : Fin (4 * k))
    (t : ℝ) :
    (|t| = 1 → fingerTop c ψ (ψ (corePoint Z p t)) = 0) ∧
      (|t| < 1 → 0 < fingerTop c ψ (ψ (corePoint Z p t))) := by
  obtain ⟨z, hz, he⟩ := Z.exists_planePoint_sideMap p ((Real.log 2 * t : ℝ) : ℂ)
  rw [Complex.ofReal_re, abs_mul, abs_of_pos (Real.log_pos one_lt_two)] at hz
  have hhalf : Real.exp (-(Real.log 2 * 1)) = 1 / 2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log two_pos, one_div]
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz, Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (Real.log_pos one_lt_two).le (abs_nonneg _))
  rw [corePoint, he, fingerTop_planePoint c ψ hz1]
  refine ⟨fun h => floorHeight_of_le_half hc (by rw [hz, h, hhalf]), fun h => ?_⟩
  have hlt : 1 / 2 < ‖z‖ := by
    rw [hz, ← hhalf, Real.exp_lt_exp, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left h (Real.log_pos one_lt_two)
  rw [floorHeight_of_half_lt hc hlt]
  exact (capHeight_mem hc hlt).1

/-- A continuous height over an interval, positive inside and zero at the ends, bounds a disc. -/
private theorem exists_lens {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1))
    (h0 : ∀ t : ℝ, |t| = 1 → g t = 0) (hpos : ∀ t : ℝ, |t| < 1 → 0 < g t) :
    ∃ h : closedBall (0 : ℂ) 1 → ℝ, Continuous h ∧
      (∀ z : closedBall (0 : ℂ) 1, h z ∈ Icc 0 (g (z : ℂ).re)) ∧
      Injective (fun z : closedBall (0 : ℂ) 1 => ((z : ℂ).re, h z)) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ h z = 0 ∨ h z = g (z : ℂ).re) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a, (a = 0 ∨ a = g t) →
        ∃ z : closedBall (0 : ℂ) 1, (z : ℂ).re = t ∧ h z = a := by
  set s : ℝ → ℝ := fun x => Real.sqrt (1 - x ^ 2) with hs
  set h : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    g (z : ℂ).re * ((1 + (z : ℂ).im / s (z : ℂ).re) / 2) with hh
  have hsum : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := fun z => by
    have h' := mem_closedBall_zero_iff.1 z.2
    have : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hI : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
  have hys : ∀ z : closedBall (0 : ℂ) 1, |(z : ℂ).im / s (z : ℂ).re| ≤ 1 := fun z => by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [hsum z])) (Real.sqrt_nonneg _)
  have hgnn : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ g t := fun t ht =>
    (abs_le.2 ht).lt_or_eq.elim (fun h => (hpos t h).le) fun h => (h0 t h).ge
  have hmem : ∀ z : closedBall (0 : ℂ) 1, h z ∈ Icc 0 (g (z : ℂ).re) := fun z => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hys z)
    have := hgnn _ (hI z)
    exact ⟨mul_nonneg this (by linarith), mul_le_of_le_one_right this (by linarith)⟩
  have hspos : ∀ {x : ℝ}, |x| < 1 → 0 < s x := fun {x} hx => by
    refine Real.sqrt_pos.2 ?_
    nlinarith [(sq_lt_one_iff_abs_lt_one x).2 hx]
  have hgre : Continuous fun z : closedBall (0 : ℂ) 1 => g (z : ℂ).re :=
    hg.comp_continuous (by fun_prop) hI
  refine ⟨h, continuous_iff_continuousAt.2 fun z => ?_, hmem, fun z w hzw => ?_, fun z => ?_,
    fun t ht a ha => ?_⟩
  · rcases (abs_le.2 (hI z)).lt_or_eq with hz | hz
    · have hsc : ContinuousAt (fun w : closedBall (0 : ℂ) 1 => s (w : ℂ).re) z := by fun_prop
      exact hgre.continuousAt.mul ((continuousAt_const.add
        ((Complex.continuous_im.comp continuous_subtype_val).continuousAt.div hsc
          (hspos hz).ne')).div_const _)
    · -- the height is squeezed at the two ends
      have hz0 : g (z : ℂ).re = 0 := h0 _ hz
      have : h z = 0 := by simp [hh, hz0]
      rw [ContinuousAt, this]
      refine squeeze_zero (fun w => (hmem w).1) (fun w => (hmem w).2) ?_
      rw [← hz0]
      exact hgre.continuousAt
  · obtain ⟨hre, he⟩ := Prod.mk.inj hzw
    refine Subtype.ext (Complex.ext hre ?_)
    rcases (abs_le.2 (hI z)).lt_or_eq with hz | hz
    · simp only [hh, ← hre] at he
      have h' := mul_left_cancel₀ (hpos _ hz).ne' he
      have hs0 := (hspos hz).ne'
      field_simp at h'
      linarith
    · have hz2 : (z : ℂ).re ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
      have hw2 : (w : ℂ).re ^ 2 = 1 := hre ▸ hz2
      have h1 : (z : ℂ).im = 0 := by nlinarith [hsum z]
      have h2 : (w : ℂ).im = 0 := by nlinarith [hsum w]
      rw [h1, h2]
  · have hn : ‖(z : ℂ)‖ = 1 ↔ (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply, sq, sq]
    rw [hn]
    rcases (abs_le.2 (hI z)).lt_or_eq with hz | hz
    · have hsq : s (z : ℂ).re ^ 2 = 1 - (z : ℂ).re ^ 2 :=
        Real.sq_sqrt (by nlinarith [(sq_lt_one_iff_abs_lt_one _).2 hz])
      have hs0 := hspos hz
      have h1 : h z = 0 ↔ (z : ℂ).im = -s (z : ℂ).re := by
        simp only [hh, mul_eq_zero, (hpos _ hz).ne', false_or]
        field_simp
        constructor <;> intro <;> linarith
      have h2 : h z = g (z : ℂ).re ↔ (z : ℂ).im = s (z : ℂ).re := by
        simp only [hh, mul_eq_left₀ (hpos _ hz).ne']
        field_simp
        constructor <;> intro <;> linarith
      rw [h1, h2, or_comm, ← sq_eq_sq_iff_eq_or_eq_neg]
      constructor <;> intro <;> linarith
    · refine iff_of_true ?_ (Or.inl ?_)
      · have hz2 : (z : ℂ).re ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
        nlinarith [hsum z]
      · simp [hh, h0 _ hz]
  · have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hb : ∀ σ : ℝ, |σ| = 1 →
        ((⟨t, σ * s t⟩ : ℂ)) ∈ closedBall (0 : ℂ) 1 := fun σ hσ => by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk]
      have : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      nlinarith [Real.mul_self_sqrt ht2]
    rcases (abs_le.2 ht).lt_or_eq with h' | h'
    · rcases ha with rfl | rfl
      · exact ⟨⟨_, hb (-1) (by simp)⟩, rfl, by simp [hh, (hspos h').ne']⟩
      · refine ⟨⟨_, hb 1 (by simp)⟩, rfl, ?_⟩
        simp [hh, (hspos h').ne']
    · refine ⟨⟨_, hb 1 (by simp)⟩, rfl, ?_⟩
      rcases ha with rfl | rfl <;> simp [hh, h0 t h']

variable [IsEmpty N.carrier]

/-- **The disc below a core.**  Over a core without feet the columns up to the top of the finger
form a disc in the part below which meets the frontier of that part exactly in its rim. -/
theorem exists_coreDisc (F : IsMiddleFlow W f v δ low high top c v' Θ)
    (ψ : Z.Surface ≃ₜ M.carrier)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ)
    (hcore : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 → ψ (Z.sideMap p s) ∉ columnFeet W f δ low Θ)
    (i : Fin (2 * k)) :
    ∃ D : closedBall (0 : ℂ) 1 → W.carrier, Topology.IsEmbedding D ∧
      range D ⊆ lowerPart W f δ c Θ ψ ∧
      (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
        column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
      D '' {z | ‖(z : ℂ)‖ = 1} =
        (fun x => column W f δ c Θ (fingerTop c ψ x) x) ''
            (ψ '' PointedMatchedCircle.Surface.handleCore Z i) ∪
          column W f δ c Θ 0 '' (ψ '' PointedMatchedCircle.Surface.handleCore Z i) := by
  have hc := F.middle_pos
  obtain ⟨p, hp⟩ : ∃ p, Z.matching p = i := by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 ((Z.card_fiber i).symm ▸ two_pos)
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  set x : ℝ → M.carrier := fun t => ψ (corePoint Z p t) with hx
  have hxc : ContinuousOn x (Icc (-1) 1) :=
    ψ.continuous.comp_continuousOn (continuousOn_corePoint p)
  have hfeet : ∀ t ∈ Icc (-1 : ℝ) 1, x t ∉ columnFeet W f δ low Θ := fun t ht =>
    hcore p _ (abs_log_two_mul ht)
  have hball : ∀ t ∈ Icc (-1 : ℝ) 1, x t ∉ fingerSet ψ (ball 0 (1 / 2)) := fun t ht ⟨z, hz, he⟩ =>
    Z.handleCore_notMem_ball ((image_corePoint hp).le ⟨t, ht, rfl⟩) ⟨z, hz, ψ.injective he⟩
  have hsmall : ball (0 : ℂ) (1 / 2) ⊆ closedBall 0 (5 / 8) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hd : ∀ {a : ℝ}, a ∈ Icc 0 c → ∀ {y}, (y ∈ fingerSet ψ (closedBall 0 (5 / 8)) ∨
      ∃ t ∈ Icc (-1 : ℝ) 1, x t = y) → (a, y) ∈ columnDomain W f δ low high Θ := by
    rintro a ha y (⟨z, hz, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact F.middle_mem_domain
        (hdisc z ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))) ha
    · exact F.middle_mem_domain (hfeet t ht) ha
  obtain ⟨h, hhc, hhmem, hhi, hhrim, hhex⟩ := exists_lens
    (g := fun t => fingerTop c ψ (x t)) ((continuous_fingerTop c ψ).comp_continuousOn hxc)
    (fun t => (fingerTop_corePoint hc ψ p t).1)
    (fun t => (fingerTop_corePoint hc ψ p t).2)
  have hre : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
  have hh0 : ∀ z, h z ∈ Icc 0 c := fun z =>
    ⟨(hhmem z).1, (hhmem z).2.trans (fingerTop_mem hc ψ _).2⟩
  have hdz : ∀ z : closedBall (0 : ℂ) 1, (h z, x (z : ℂ).re) ∈ columnDomain W f δ low high Θ :=
    fun z => hd (hh0 z) (.inr ⟨_, hre z, rfl⟩)
  -- a column over the disc or over the bottom meets the disc below the core only in itself
  have hself : ∀ {z : closedBall (0 : ℂ) 1} {a : ℝ} {y : M.carrier},
      (a, y) ∈ columnDomain W f δ low high Θ →
      column W f δ c Θ a y = column W f δ c Θ (h z) (x (z : ℂ).re) →
      a = h z ∧ y = x (z : ℂ).re := fun {z a y} hay he => by
    have := F.injOn_column hay (hdz z) he
    exact Prod.mk.injEq .. ▸ this
  set D : closedBall (0 : ℂ) 1 → W.carrier := fun z =>
    column W f δ c Θ (h z) (x (z : ℂ).re) with hD
  have hDc : Continuous D :=
    F.continuousOn_column.comp_continuous (hhc.prodMk (hxc.comp_continuous (by fun_prop) hre)) hdz
  have hDi : Injective D := fun z w hzw => by
    obtain ⟨h1, h2⟩ := hself (hdz z) hzw
    exact hhi (Prod.ext (injOn_corePoint p (hre z) (hre w) (ψ.injective h2)) h1)
  have hlow : ∀ z, D z ∈ lowerPart W f δ c Θ ψ := fun z => by
    refine ⟨(F.f_column (hdz z)).le.trans (hh0 z).2, ?_⟩
    rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, he⟩
    have hyd : y ∈ fingerSet ψ (closedBall 0 (5 / 8)) :=
      hy.elim (fun h => image_mono hsmall h) And.left
    obtain ⟨rfl, rfl⟩ := hself (hd ha (.inl hyd)) he
    rcases hy with hy | ⟨-, hlt⟩
    · exact hball _ (hre z) hy
    · exact (hhmem z).2.not_gt hlt
  have hiff : ∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
      column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [hhrim]
    constructor
    · rintro ((⟨hfc, -⟩ | ⟨y, ⟨w, ⟨hw, -⟩, rfl⟩, he⟩) | ⟨y, -, he⟩)
      · refine .inr (le_antisymm (hhmem z).2 ?_)
        rw [show h z = c from (F.f_column (hdz z)).symm.trans hfc]
        exact (fingerTop_mem hc ψ _).2
      · obtain ⟨h1, h2⟩ := hself (hd (fingerTop_mem hc ψ _) (.inl ⟨w, hw, rfl⟩)) he
        rw [h2] at h1
        exact .inr h1.symm
      · exact .inl (hself (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩) he).1.symm
    · rintro (h0 | htop)
      · refine .inr ⟨_, hball _ (hre z), ?_⟩
        show column W f δ c Θ 0 _ = column W f δ c Θ (h z) _
        rw [h0]
      refine .inl ?_
      obtain ⟨w, hw, hwx⟩ := exists_planePoint_eq (Z := Z) (corePoint Z p (z : ℂ).re)
      have hxw : x (z : ℂ).re = ψ (Z.planePoint w) := congrArg ψ hwx.symm
      rcases le_or_gt ‖w‖ (5 / 8) with hle | hgt
      · exact .inr ⟨_, ⟨w, ⟨mem_closedBall_zero_iff.2 hle,
          fun hb => hball _ (hre z) ⟨w, hb, hxw.symm⟩⟩, hxw.symm⟩,
          (congrArg (fun a => column W f δ c Θ a (x (z : ℂ).re)) htop).symm⟩
      have hhc' : h z = c := by
        rw [htop, hxw, fingerTop_planePoint c ψ hw, floorHeight_of_le hc.le hgt.le]
      refine .inl ⟨(F.f_column (hdz z)).trans hhc', ?_⟩
      rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
      rw [mem_ball_zero_iff] at hu
      obtain ⟨-, h2⟩ := hself (hd (right_mem_Icc.2 hc.le)
        (.inl ⟨u, mem_closedBall_zero_iff.2 hu.le, rfl⟩)) he
      have := Z.eq_of_planePoint_eq (hu.trans (by norm_num)) hw (ψ.injective (h2.trans hxw))
      rw [this] at hu
      linarith
  refine ⟨D, (hDc.isClosedEmbedding hDi).isEmbedding, range_subset_iff.2 hlow, hiff, ?_⟩
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hmem : x (z : ℂ).re ∈ ψ '' PointedMatchedCircle.Surface.handleCore Z i :=
      mem_image_of_mem ψ ((image_corePoint hp).le ⟨_, hre z, rfl⟩)
    rcases (hhrim z).1 hz with h0 | htop
    · exact .inr ⟨_, hmem, by simp only [hD, h0]⟩
    · exact .inl ⟨_, hmem, by simp only [hD, htop]⟩
  · intro hq
    obtain ⟨y, hy, a, ha, rfl⟩ : ∃ y ∈ PointedMatchedCircle.Surface.handleCore Z i, ∃ a,
        (a = 0 ∨ a = fingerTop c ψ (ψ y)) ∧ column W f δ c Θ a (ψ y) = q := by
      rcases hq with ⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exacts [⟨y, hy, _, .inr rfl, rfl⟩, ⟨y, hy, 0, .inl rfl, rfl⟩]
    obtain ⟨t, ht, rfl⟩ := (image_corePoint hp).ge hy
    obtain ⟨z, hzt, hza⟩ := hhex t ht a ha
    refine ⟨z, (hhrim z).2 ?_, by simp only [hD, hx, hzt, hza]⟩
    rw [hza, hzt]
    exact ha

end FloerTheory.BorderedSides
