/-
Small squares of the ends of a triangle, seen in the disc.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Chain
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEquicontinuity

/-!
# Small squares in the triangle

Points of boundedly many squares of sides tending to zero in the two strips that cover the three
ends of the triangle stay, along a subsequence, away from all but finitely many points of the
triangle, and far out in an end only the squares of the strip that shows it occur.  Maps that move
little on small squares of the two charts are equicontinuous off the vertices.

## Main results

* `FloerTheory.BorderedUniqueness.exists_subseq_avoids_disc`: the finitely many points.
* `FloerTheory.BorderedUniqueness.exists_time_avoids`: the squares seen far out in an end.
* `FloerTheory.BorderedUniqueness.equicontinuous_of_charts`: the equicontinuity.
-/

open Complex Set Metric Filter FloerAnalysis
open HeegaardFloer
open scoped Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A turned chart is injective on the strip. -/
theorem injOn_discChart {r : ℂ} (hr : r ≠ 0) :
    InjOn (fun p : ℝ × ℝ => discChart r (p.1 + p.2 * I)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  intro p hp q hq h
  have h' := congrArg stripInv (mul_left_cancel₀ hr h)
  rw [stripInv_stripMap (by rw [re_coord]; exact hp.1),
    stripInv_stripMap (by rw [re_coord]; exact hq.1)] at h'
  exact Prod.ext (by simpa using congrArg Complex.re h') (by simpa using congrArg Complex.im h')

/-- In a turned chart a point of the disc off its two ends is the point with its coordinates. -/
theorem discChart_coord {r : ℂ} (hr : ‖r‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (h : r⁻¹ * z ≠ -I)
    (h' : r⁻¹ * z ≠ I) :
    (stripInv (r⁻¹ * z)).re ∈ Icc (0 : ℝ) 1 ∧
      discChart r ((stripInv (r⁻¹ * z)).re + (stripInv (r⁻¹ * z)).im * I) = z := by
  have hn : ‖r⁻¹ * z‖ ≤ 1 := by rw [norm_mul, norm_inv, hr, inv_one, one_mul]; exact hz
  refine ⟨re_stripInv_mem hn h h', ?_⟩
  rw [discChart, re_add_im, stripMap_stripInv_of_ne hn h h', mul_inv_cancel_left₀]
  exact norm_ne_zero_iff.1 (hr ▸ one_ne_zero)

variable {ι : Type*} [Finite ι] {Bad : ℕ → Set ℂ} {Z₁ Z₂ : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} {ε₀ : ℝ}
  (hbad : ∀ n, ∀ z ∈ Bad n,
    (∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart 1 (q.1 + q.2 * I) ∧
        ε₀ ≤ dist q 0 ∧ ∃ a, dist q (Z₁ n a) ≤ δ n) ∨
      ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart (-I) (q.1 + q.2 * I) ∧
        q.2 ≤ -ε₀ ∧ ∃ a, dist q (Z₂ n a) ≤ δ n)

include hbad in
/-- **Finitely many points.**  Along a subsequence the squares stay away from all but finitely
many points of the triangle. -/
theorem exists_subseq_avoids_disc (hδ : Tendsto δ atTop (𝓝 0)) (hε₀ : 0 < ε₀) :
    ∃ (θ : ℕ → ℕ) (B : Set ℂ), StrictMono θ ∧ B.Finite ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ triangleVertices → z ∉ B →
        ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop, Disjoint (Bad (θ n)) U := by
  obtain ⟨θ, B, hθ, hB, hav⟩ :=
    exists_subseq_avoids (fun n => Sum.elim (Z₁ n) (Z₂ n)) hδ
  refine ⟨θ, (fun p : ℝ × ℝ => discChart 1 (p.1 + p.2 * I)) '' B ∪
    (fun p : ℝ × ℝ => discChart (-I) (p.1 + p.2 * I)) '' B, hθ, (hB.image _).union (hB.image _),
    fun z hz hv hzB => ?_⟩
  simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
  rw [mem_closedBall_zero_iff] at hz
  -- the coordinates near the point in a turned chart
  have key : ∀ r : ℂ, ‖r‖ = 1 → r⁻¹ * z ≠ -I → r⁻¹ * z ≠ I →
      z ∉ (fun p : ℝ × ℝ => discChart r (p.1 + p.2 * I)) '' B →
      ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        discChart r (q.1 + q.2 * I) ∈ U → ∀ i, δ (θ n) < dist q (Sum.elim (Z₁ (θ n)) (Z₂ (θ n)) i)
      := by
    intro r hr h h' hzr
    obtain ⟨hre, hzp⟩ := discChart_coord hr hz h h'
    set p : ℝ × ℝ := ((stripInv (r⁻¹ * z)).re, (stripInv (r⁻¹ * z)).im)
    obtain ⟨s, hs, hev⟩ := hav p fun hp => hzr ⟨p, hp, hzp⟩
    have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (hr ▸ one_ne_zero)
    have hn : ‖r⁻¹ * z‖ ≤ 1 := by rw [norm_mul, norm_inv, hr, inv_one, one_mul]; exact hz
    have hc : ContinuousWithinAt (fun y : ℂ => ((stripInv y).re, (stripInv y).im))
        (closedBall 0 1 \ {-I, I}) (r⁻¹ * z) :=
      (continuous_re.prodMk continuous_im).continuousAt.comp_continuousWithinAt
        (continuousOn_stripInv _ ⟨mem_closedBall_zero_iff.2 hn, by simp [h, h']⟩)
    obtain ⟨U₀, hU₀, hU₀s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hc.preimage_mem_nhdsWithin (closedBall_mem_nhds p hs))
    refine ⟨(r⁻¹ * ·) ⁻¹' U₀, (continuous_const.mul continuous_id).continuousAt hU₀,
      hev.mono fun n hn q hq hqU i => not_le.1 fun hle => ?_⟩
    have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by
      rw [re_coord]; exact Ioo_subset_Icc_self hq.1
    have heq : r⁻¹ * discChart r (q.1 + q.2 * I) = stripMap (q.1 + q.2 * I) :=
      inv_mul_cancel_left₀ hr0 _
    have hmem : stripMap (q.1 + q.2 * I) ∈ U₀ ∩ (closedBall 0 1 \ {-I, I}) := by
      refine ⟨heq ▸ hqU, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · simpa [discChart] using norm_discChart_le (r := 1) norm_one hre
      · simp [stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2), stripMap_ne_I hre]
    have hq' := hU₀s hmem
    simp only [mem_preimage, stripInv_stripMap hre, re_coord, im_coord] at hq'
    exact disjoint_left.1 (hn i) hq' (mem_closedBall.2 hle)
  obtain ⟨U₁, hU₁, hev₁⟩ := key 1 norm_one (by simpa using hv.1) (by simpa using hv.2.2)
    fun h => hzB (Or.inl h)
  obtain ⟨U₂, hU₂, hev₂⟩ : ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      q.2 ≤ -ε₀ → discChart (-I) (q.1 + q.2 * I) ∈ U →
        ∀ a, δ (θ n) < dist q (Z₂ (θ n) a) := by
    by_cases hone : z = 1
    · subst hone
      refine ⟨{y | 0 < y.re}, (isOpen_lt continuous_const continuous_re).mem_nhds (by simp),
        Eventually.of_forall fun n q hq hq2 hqU _ => ?_⟩
      have hneg := (im_stripMap_neg_iff (w := (q.1 : ℂ) + q.2 * I)
        (by rw [re_coord]; exact Ioo_subset_Icc_self hq.1)).2 (by rw [im_coord]; linarith)
      simp only [mem_ofPred_eq, discChart, mul_re, neg_re, neg_im, I_re, I_im] at hqU
      linarith
    · have h : (-I)⁻¹ * z = I * z := by rw [inv_neg, inv_I, neg_neg]
      obtain ⟨U, hU, hev⟩ := key (-I) (by simp)
        (by rw [h]; intro e; exact hv.2.1 (mul_left_cancel₀ I_ne_zero (e.trans (by ring))))
        (by rw [h]; intro e; exact hone (mul_left_cancel₀ I_ne_zero (e.trans (by ring))))
        fun h => hzB (Or.inr h)
      exact ⟨U, hU, hev.mono fun n hn q hq _ hqU a => hn q hq hqU (Sum.inr a)⟩
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, (hev₁.and hev₂).mono fun n hn =>
    disjoint_left.2 fun y hy hyU => ?_⟩
  rcases hbad _ y hy with ⟨q, hq, rfl, -, a, ha⟩ | ⟨q, hq, rfl, hq2, a, ha⟩
  · exact (hn.1 q hq hyU.1 (Sum.inl a)).not_ge ha
  · exact (hn.2 q hq hq2 hyU.2 a).not_ge ha

omit [Finite ι] in
include hbad in
/-- **Far out in an end.**  Beyond a time only the squares of the strip that shows an end occur
there. -/
theorem exists_time_avoids (hε₀ : 0 < ε₀) :
    ∃ b : ℝ, ∀ n, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (b ≤ |p.2| → discChart 1 (p.1 + p.2 * I) ∈ Bad n → ∃ a, dist p (Z₁ n a) ≤ δ n) ∧
      (b ≤ -p.2 → discChart (-I) (p.1 + p.2 * I) ∈ Bad n → ∃ a, dist p (Z₂ n a) ≤ δ n) := by
  have hone : stripMap 1 = 1 := by
    have he : Complex.exp (π * I * 1) = -1 := by rw [mul_one, exp_pi_mul_I]
    rw [stripMap, he, div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
    linear_combination I_mul_I
  have h1 : stripInv 1 = 1 := by simpa [hone] using stripInv_stripMap (w := 1) (by simp)
  have h0 : stripInv (-1) = 0 := by
    simpa [stripMap_zero_eq] using stripInv_stripMap (w := 0) (by simp)
  obtain ⟨η, hη, hnear⟩ : ∃ η > 0, ∀ y ∈ closedBall (0 : ℂ) 1 \ {-I, I},
      (dist y 1 < η → |(stripInv y).im| < ε₀) ∧ (dist y (-1) < η → ‖stripInv y‖ < ε₀) := by
    have hmem : ∀ y : ℂ, (y = 1 ∨ y = -1) → y ∈ closedBall (0 : ℂ) 1 \ {-I, I} := fun y hy => by
      rcases hy with rfl | rfl <;> constructor <;> simp [Complex.ext_iff]
    obtain ⟨η₁, hη₁, hA⟩ :=
      Metric.continuousWithinAt_iff.1 (continuousOn_stripInv _ (hmem 1 (Or.inl rfl))) ε₀ hε₀
    obtain ⟨η₂, hη₂, hB⟩ :=
      Metric.continuousWithinAt_iff.1 (continuousOn_stripInv _ (hmem (-1) (Or.inr rfl))) ε₀ hε₀
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := hA hy (h.trans_le (min_le_left _ _))
      rw [h1, dist_eq] at this
      exact (by simpa using (abs_im_le_norm (stripInv y - 1)).trans_lt this)
    · simpa [h0] using hB hy (h.trans_le (min_le_right _ _))
  obtain ⟨b, hb⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop Real.pi_pos)).eventually
      (gt_mem_nhds (half_pos hη))).exists_forall_of_atTop
  refine ⟨b, fun n p hp => ?_⟩
  have hw : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by
    rw [re_coord]; exact Ioo_subset_Icc_self hp.1
  set s := stripMap ((p.1 : ℂ) + p.2 * I) with hs
  have hs1 : ‖s‖ ≤ 1 := by simpa [discChart] using norm_discChart_le (r := 1) norm_one hw
  have hquot : ‖1 + I * s‖ = Real.exp (-(π * p.2)) * ‖1 - I * s‖ := by
    simpa [im_coord] using norm_quotient_stripMap hw
  have h2 : ‖1 - I * s‖ ≤ 2 ∧ ‖1 + I * s‖ ≤ 2 := by
    constructor
    · exact (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, norm_I, one_mul]; linarith)
    · exact (norm_add_le _ _).trans (by rw [norm_one, norm_mul, norm_I, one_mul]; linarith)
  have hup : b ≤ p.2 → ‖1 + I * s‖ < η := fun h => by
    have := hb _ h
    simp only [Function.comp_apply, id] at this
    rw [hquot]
    nlinarith [Real.exp_pos (-(π * p.2)), h2.1, norm_nonneg (1 - I * s)]
  have hdown : b ≤ -p.2 → ‖1 - I * s‖ < η := fun h => by
    have := hb _ h
    simp only [Function.comp_apply, id, mul_neg, neg_neg] at this
    have he : ‖1 - I * s‖ = Real.exp (π * p.2) * ‖1 + I * s‖ := by
      rw [hquot, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [he]
    nlinarith [Real.exp_pos (π * p.2), h2.2, norm_nonneg (1 + I * s)]
  have hq : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      stripMap ((q.1 : ℂ) + q.2 * I) ∈ closedBall (0 : ℂ) 1 \ {-I, I} ∧
        stripInv (stripMap ((q.1 : ℂ) + q.2 * I)) = q.1 + q.2 * I := fun q hq => by
    have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by
      rw [re_coord]; exact Ioo_subset_Icc_self hq.1
    refine ⟨⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, stripInv_stripMap hre⟩
    · simpa [discChart] using norm_discChart_le (r := 1) norm_one hre
    · simp [stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2), stripMap_ne_I hre]
  refine ⟨fun hbp hB => ?_, fun hbp hB => ?_⟩
  · rcases hbad n _ hB with ⟨q, hqS, heq, -, a, ha⟩ | ⟨q, hqS, heq, hq2, -⟩
    · rw [injOn_discChart one_ne_zero ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
        ⟨Ioo_subset_Icc_self hqS.1, mem_univ _⟩ heq]
      exact ⟨a, ha⟩
    · exfalso
      obtain ⟨hqm, hqi⟩ := hq q hqS
      have hst : stripMap ((q.1 : ℂ) + q.2 * I) = I * s := by
        simp only [discChart, one_mul] at heq
        rw [hs, heq, ← mul_assoc]
        simp
      have hcontra : |q.2| < ε₀ := by
        rcases abs_cases p.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hbp
        · have := (hnear _ hqm).2 (by
            rw [hst, dist_eq, sub_neg_eq_add, add_comm]; exact hup hbp)
          rw [hqi] at this
          simpa using (abs_im_le_norm _).trans_lt this
        · have := (hnear _ hqm).1 (by rw [hst, dist_eq, norm_sub_rev]; exact hdown hbp)
          simpa [hqi] using this
      linarith [(abs_lt.1 hcontra).1]
  · rcases hbad n _ hB with ⟨q, hqS, heq, hq0, -⟩ | ⟨q, hqS, heq, -, a, ha⟩
    · exfalso
      obtain ⟨hqm, hqi⟩ := hq q hqS
      have hst : stripMap ((q.1 : ℂ) + q.2 * I) = -I * s := by
        simp only [discChart, one_mul] at heq
        rw [hs, ← heq]
      have := (hnear _ hqm).2 (by
        rw [hst, dist_eq, show -I * s - -1 = 1 - I * s by ring]; exact hdown hbp)
      rw [hqi] at this
      refine hq0.not_gt (lt_of_le_of_lt ?_ this)
      rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero]
      refine max_le ?_ ?_
      · simpa using abs_re_le_norm ((q.1 : ℂ) + q.2 * I)
      · simpa using abs_im_le_norm ((q.1 : ℂ) + q.2 * I)
    · rw [injOn_discChart (neg_ne_zero.2 I_ne_zero) ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
        ⟨Ioo_subset_Icc_self hqS.1, mem_univ _⟩ heq]
      exact ⟨a, ha⟩

/-- **Equicontinuity.**  Maps of the disc that move little on small squares of the two charts of
the strip are equicontinuous off the vertices. -/
theorem equicontinuous_of_charts {X : Type*} [MetricSpace X] {κ : Type*}
    {u : κ → C(closedBall (0 : ℂ) 1, X)}
    (h : ∀ D : Set (ℝ × ℝ), D = upperDomain ∨ D = lowerDomain → ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D →
        ∀ z' ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z' z ≤ ρ →
          dist (cornerForm 1 (diskExtension (u k)) z')
            (cornerForm 1 (diskExtension (u k)) z) < ε) :
    Equicontinuous fun k (z : {z : closedBall (0 : ℂ) 1 //
      (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)}) => u k z.1 := by
  intro z₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hv := z₀.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv
  obtain ⟨p, hpS, hpD, hpz⟩ :=
    exists_mem_upper_or_lower (mem_closedBall_zero_iff.1 z₀.1.2) z₀.2
  obtain ⟨D, hD, hDo, hpD⟩ : ∃ D : Set (ℝ × ℝ),
      (D = upperDomain ∨ D = lowerDomain) ∧ IsOpen D ∧ p ∈ D := by
    rcases hpD with h | h
    exacts [⟨_, Or.inl rfl, isOpen_upperDomain, h⟩, ⟨_, Or.inr rfl, isOpen_lowerDomain, h⟩]
  obtain ⟨δ, hδ, hδD⟩ := nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hpD)
  obtain ⟨ρ, hρ, hmove⟩ := h D hD ε hε δ hδ
  set c : ℂ → ℝ × ℝ := fun y => ((stripInv y).re, (stripInv y).im)
  have hcp : c z₀.1 = p := by
    have h := congrArg stripInv hpz
    rw [discChart, one_mul, stripInv_stripMap (by simpa using hpS.1)] at h
    simp [c, ← h]
  have hcont : ContinuousWithinAt c (closedBall 0 1 \ {-I, I}) (z₀.1 : ℂ) :=
    (continuous_re.prodMk continuous_im).continuousAt.comp_continuousWithinAt
      (continuousOn_stripInv _ ⟨z₀.1.2, by simp [hv.1, hv.2.2]⟩)
  have hval : ∀ y : {z : closedBall (0 : ℂ) 1 // (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)},
      (y.1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ {-I, I} ∧ c y.1 ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        ∀ k, cornerForm 1 (diskExtension (u k)) (c y.1) = u k y.1 := fun y => by
    have hy := y.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
    obtain ⟨hre, hyc⟩ := discChart_coord (r := 1) norm_one (mem_closedBall_zero_iff.1 y.1.2)
      (by simpa using hy.1) (by simpa using hy.2.2)
    rw [inv_one, one_mul] at hre hyc
    refine ⟨⟨y.1.2, by simp [hy.1, hy.2.2]⟩, ⟨hre, mem_univ _⟩, fun k => ?_⟩
    simp only [cornerForm, c, hyc]
    rw [diskExtension, dif_pos y.1.2]
  have htend : Tendsto (fun y : {z : closedBall (0 : ℂ) 1 //
      (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)} => c y.1) (𝓝 z₀) (𝓝 p) :=
    hcp ▸ hcont.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_subtype_val.comp continuous_subtype_val).continuousAt,
        Eventually.of_forall fun y => (hval y).1⟩)
  filter_upwards [htend.eventually (closedBall_mem_nhds p hρ)] with y hy k
  rw [dist_comm, ← (hval y).2.2 k, ← (hval z₀).2.2 k, hcp]
  exact hmove k p hpS hδD _ (hval y).2.1 hy

end FloerTheory.BorderedUniqueness

end
