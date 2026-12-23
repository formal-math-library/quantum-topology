/-
The lift to the plane of a map of the disc to the torus with edges on a thin triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusSum
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# The lift of a map of the disc to the torus

A continuous map of the closed disc to the torus of two angles whose three edges are on the lower
circle, the thin one and the upper one lifts to the plane, with edges on the real line, the graph of
the height and the imaginary line.

## Main definitions

* `FurtherProofs.NeckTriangles.HasThinEdges`: the edges of a map of the disc to the plane.

## Main results

* `FurtherProofs.NeckTriangles.exists_angle_disc`: a lift of one angle.
* `FurtherProofs.NeckTriangles.exists_disc_lift`: the lift.
* `FurtherProofs.NeckTriangles.exists_edge_primitive`: a small primitive along the edges.
-/

open Set Metric Filter HeegaardFloer
open scoped Topology Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle

/-- The edges of a triangle in the plane are on the real line, the graph of `h` times the height and
the imaginary line. -/
structure HasThinEdges (h : ℝ) (F : ℂ → ℂ) : Prop where
  /-- The first edge is on the real line. -/
  im_eq_zero : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0
  /-- The second edge is on the graph. -/
  im_eq : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (F z).im = h * thinHeight (F z).re
  /-- The third edge is on the imaginary line. -/
  re_eq_zero : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (F z).re = 0

/-- Every point of the edges is on the imaginary line or in the band of half width `|h|` about the
real one. -/
theorem HasThinEdges.re_eq_zero_or {h : ℝ} {F : ℂ → ℂ} (hF : HasThinEdges h F) {z : ℂ}
    (hz : ‖z‖ = 1) : (F z).re = 0 ∨ |(F z).im| ≤ |h| := by
  rcases le_total 0 z.re with h1 | h1
  · rw [hF.im_eq_zero z hz h1, abs_zero]
    exact Or.inr (abs_nonneg h)
  · rcases le_total z.im 0 with h2 | h2
    · rw [hF.im_eq z hz h1 h2, abs_mul]
      exact Or.inr (mul_le_of_le_one_right (abs_nonneg h) (abs_thinHeight_le_one _))
    · exact Or.inl (hF.re_eq_zero z hz h1 h2)

/-- The arcs of the circle on one side of the imaginary line are connected. -/
theorem isPreconnected_circleArc {s : ℝ} (hs : s = 1 ∨ s = -1) (a b : ℝ) :
    IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ s * z.re ∧ z.im ∈ Icc a b} := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ s * z.re ∧ z.im ∈ Icc a b} =
      (fun y : ℝ => (⟨s * √(1 - y ^ 2), y⟩ : ℂ)) '' (Icc a b ∩ Icc (-1) 1) := by
    ext z
    constructor
    · rintro ⟨hn, hre, him⟩
      refine ⟨z.im, ⟨him, abs_le.1 (hn ▸ Complex.abs_im_le_norm z)⟩, Complex.ext ?_ rfl⟩
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      show s * √(1 - z.im ^ 2) = z.re
      rw [show 1 - z.im ^ 2 = (s * z.re) ^ 2 by linear_combination this - z.re ^ 2 * hss,
        Real.sqrt_sq hre, ← mul_assoc, hss, one_mul]
    · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
      refine ⟨?_, ?_, hy⟩
      · rw [Complex.norm_def, Complex.normSq_mk, mul_mul_mul_comm, hss, one_mul,
          Real.mul_self_sqrt (by nlinarith [hy1.1, hy1.2]), show 1 - y ^ 2 + y * y = 1 by ring,
          Real.sqrt_one]
      · show 0 ≤ s * (s * √(1 - y ^ 2))
        rw [← mul_assoc, hss, one_mul]
        exact Real.sqrt_nonneg _
  rw [h]
  refine (ordConnected_Icc.inter ordConnected_Icc).isPreconnected.image _
    (Continuous.continuousOn ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- A continuous angle of the constant one on a connected set that vanishes at a point vanishes. -/
theorem eq_zero_of_exp_eq_one_of_isPreconnected {g : ℂ → ℝ} {S : Set ℂ} (hS : IsPreconnected S)
    (hg : ContinuousOn g S) (h1 : ∀ z ∈ S, Circle.exp (g z) = 1) {a : ℂ} (ha : a ∈ S)
    (h0 : g a = 0) : ∀ z ∈ S, g z = 0 := fun z hz => by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  exact (Circle.isCoveringMap_exp.const_of_comp hg.domRestrict
    (fun u u' => by rw [domRestrict_apply, domRestrict_apply, h1 u u.2, h1 u' u'.2])
    ⟨z, hz⟩ ⟨a, ha⟩).trans h0

/-- A map of the closed disc to the circle that is one on a connected set has a continuous angle
that vanishes there. -/
theorem exists_angle_disc {f : ℂ → Circle} (hf : ContinuousOn f (closedBall 0 1)) {S : Set ℂ}
    (hS : IsPreconnected S) (hSs : S ⊆ closedBall 0 1) (hne : S.Nonempty) (h1 : ∀ z ∈ S, f z = 1) :
    ∃ θ : ℂ → ℝ, ContinuousOn θ (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Circle.exp (θ z) = f z) ∧ ∀ z ∈ S, θ z = 0 := by
  classical
  set T : Set ℂ := closedBall 0 1 with hT
  have hTc : Convex ℝ T := convex_closedBall 0 1
  obtain ⟨a, ha⟩ := hne
  have := hTc.contractibleSpace ⟨a, hSs ha⟩
  have : SimplyConnectedSpace T := inferInstance
  have : LocallyPathConnectedSpace T := hTc.locallyPathConnectedSpace
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (A := T) ⟨T.domRestrict f, hf.domRestrict⟩ ⟨a, hSs ha⟩ 0
    (by rw [Circle.exp_zero]; exact (h1 a ha).symm)
  have hG' : ∀ z (hz : z ∈ T), Circle.exp (G ⟨z, hz⟩) = f z := fun z hz => congrFun hG ⟨z, hz⟩
  set θ : ℂ → ℝ := fun z => if h : z ∈ T then G ⟨z, h⟩ else 0 with hθ
  have hθc : ContinuousOn θ T := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine G.continuous.congr fun z => ?_
    simp [hθ, Set.domRestrict_apply]
  have hθf : ∀ z ∈ T, Circle.exp (θ z) = f z := fun z hz => by simp only [hθ, dif_pos hz, hG' z hz]
  exact ⟨θ, hθc, hθf, eq_zero_of_exp_eq_one_of_isPreconnected hS (hθc.mono hSs)
    (fun z hz => (hθf z (hSs hz)).trans (h1 z hz)) ha (by
      simp only [hθ, dif_pos (hSs ha)]; exact hG0)⟩

/-- **The lift** of a map of the disc to the torus whose edges are on the three circles of a thin
triple. -/
theorem exists_disc_lift {h : ℝ} (hh : |h| ≤ 1) {q : ℂ → AngleTorus}
    (hq : ContinuousOn q (closedBall 0 1))
    (h0 : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → q z ∈ range torusLower)
    (h1 : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → q z ∈ range (thinLower h))
    (h2 : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → q z ∈ range torusUpper) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, AngleTorus.proj (F z) = q z) ∧ HasThinEdges h F := by
  have hb : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have him : ∀ z : ℂ, ‖z‖ = 1 → z.im ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 (hz ▸ Complex.abs_im_le_norm z)
  obtain ⟨θ, hθc, hθ, hθ0⟩ := exists_angle_disc (f := fun z => (q z).1)
    (AngleTorus.continuous_fst.comp_continuousOn hq) (isPreconnected_circleArc (Or.inr rfl) 0 1)
    (fun z hz => hb z hz.1) ⟨Complex.I, by simp⟩ (fun z hz => by
      obtain ⟨s, hs⟩ := h2 z hz.1 (by linarith [hz.2.1]) hz.2.2.1
      exact (congrArg Prod.fst hs).symm.trans rfl)
  obtain ⟨η, hηc, hη, hη0⟩ := exists_angle_disc (f := fun z => (q z).2)
    (AngleTorus.continuous_snd.comp_continuousOn hq) (isPreconnected_circleArc (Or.inl rfl) (-1) 1)
    (fun z hz => hb z hz.1) ⟨-Complex.I, by simp⟩ (fun z hz => by
      obtain ⟨s, hs⟩ := h0 z hz.1 (by linarith [hz.2.1])
      exact (congrArg Prod.snd hs).symm.trans rfl)
  refine ⟨fun z => (θ z : ℂ) + η z * Complex.I,
    (Complex.continuous_ofReal.comp_continuousOn hθc).add
      ((Complex.continuous_ofReal.comp_continuousOn hηc).mul continuousOn_const),
    fun z hz => ?_, fun z hz hre => ?_, fun z hz hre hi => ?_, fun z hz hre hi => ?_⟩
  · simp only [AngleTorus.proj, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, hθ z hz, hη z hz]
    rfl
  · simpa using hη0 z ⟨hz, by simpa using hre, him z hz⟩
  · set S : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ -1 * z.re ∧ z.im ∈ Icc (-1 : ℝ) 0}
    have hSb : S ⊆ closedBall 0 1 := fun w hw => hb w hw.1
    have hexp : ∀ w ∈ S, Circle.exp (η w) = Circle.exp (h * thinHeight (θ w)) := fun w hw => by
      obtain ⟨t, ht⟩ := h1 w hw.1 (by linarith [hw.2.1]) hw.2.2.2
      obtain rfl : Circle.exp (θ w) = t := (hθ w (hSb hw)).trans (congrArg Prod.fst ht).symm
      rw [hη w (hSb hw), ← ht, thinLower_exp]
      simp [AngleTorus.proj, AngleTorus.mk]
    have := eq_zero_of_exp_eq_one_of_isPreconnected (g := fun w => η w - h * thinHeight (θ w))
      (isPreconnected_circleArc (Or.inr rfl) (-1) 0) ((hηc.mono hSb).sub (continuousOn_const.mul
        (contDiff_thinHeight.continuous.comp_continuousOn (hθc.mono hSb))))
      (fun w hw => by rw [Circle.exp_sub, hexp w hw, div_self']) (a := -Complex.I) (by simp) ?_ z
      ⟨hz, by simpa using hre, (him z hz).1, hi⟩
    · simpa [sub_eq_zero] using this
    · have h3 : η (-Complex.I) = 0 := hη0 _ (by simp)
      have h4 := hexp (-Complex.I) (by simp [S])
      rw [h3, Circle.exp_zero] at h4
      rw [h3, zero_sub, neg_eq_zero]
      refine eq_zero_of_exp_eq_one h4.symm ?_
      rw [abs_mul]
      have := mul_le_one₀ hh (abs_nonneg _) (abs_thinHeight_le_one (θ (-Complex.I)))
      linarith [Real.two_le_pi]
  · simpa using hθ0 z ⟨hz, by simpa using hre, hi, (him z hz).2⟩

/-- The height has a periodic primitive, which is bounded. -/
theorem exists_primitive_thinHeight : ∃ P : ℝ → ℝ, (∀ x, HasDerivAt P (thinHeight x) x) ∧
    Function.Periodic P (2 * π) ∧ ∃ B, ∀ x, |P x| ≤ B := by
  have hc : Continuous thinHeight := contDiff_thinHeight.continuous
  have hP : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, thinHeight y) (thinHeight x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hanti : ∀ x, thinHeight (x + π) = -thinHeight x := fun x => by
    rw [thinHeight_eq, thinHeight_eq, Real.cos_add_pi, profile_neg]
  have hint : ∀ x, ∫ y in x..x + 2 * π, thinHeight y = 0 := fun x => by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable x (x + π))
      (hc.intervalIntegrable (x + π) (x + 2 * π)), show x + 2 * π = x + π + π by ring,
      ← intervalIntegral.integral_comp_add_right]
    simp only [hanti, intervalIntegral.integral_neg, add_neg_cancel]
  have hPper : Function.Periodic (fun x => ∫ y in (0 : ℝ)..x, thinHeight y) (2 * π) := fun x => by
    show ∫ y in (0 : ℝ)..x + 2 * π, thinHeight y = ∫ y in (0 : ℝ)..x, thinHeight y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x (x + 2 * π)), hint, add_zero]
  obtain ⟨B, hB⟩ := (hPper.isBounded_of_continuous Real.two_pi_pos.ne'
    (continuous_iff_continuousAt.2 fun x => (hP x).continuousAt)).exists_norm_le
  exact ⟨_, hP, hPper, B, fun x => hB _ (mem_range_self x)⟩

/-- **The primitive along the edges.**  In a turned chart of the disc the lift has along the edges
a primitive of the imaginary part times the differential of the real part that is bounded by a
constant times the height. -/
theorem exists_edge_primitive : ∃ B : ℝ, 0 ≤ B ∧ ∀ {h : ℝ} {F : ℂ → ℂ} {r : ℂ}, ‖r‖ = 1 →
    HasThinEdges h F → ∃ A : ℝ → ℝ → ℝ, (∀ a t : ℝ, a = 0 ∨ a = 1 →
      discChart r ((a : ℂ) + t * Complex.I) ∉ triangleVertices → ∀ x : ℝ,
      HasDerivAt (fun s => (cornerForm r F (a, s)).re) x t →
        HasDerivAt (A a) ((cornerForm r F (a, t)).im * x) t) ∧ ∀ a t, |A a t| ≤ |h| * B := by
  classical
  obtain ⟨P, hP, -, B, hB⟩ := exists_primitive_thinHeight
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨B, hB0, fun {h F r} hr ⟨h0, h1, h2⟩ => ⟨fun a t =>
    if (discChart r ((a : ℂ) + t * Complex.I)).re < 0 ∧
      (discChart r ((a : ℂ) + t * Complex.I)).im < 0 then h * P (cornerForm r F (a, t)).re else 0,
    fun a t ha hv x hx => ?_, fun a t => ?_⟩⟩
  · set κ : ℝ → ℂ := fun s => discChart r ((a : ℂ) + s * Complex.I) with hκ
    have ha1 : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
    have hn : ∀ s, ‖κ s‖ = 1 := fun s => by
      show ‖r * stripMap _‖ = 1
      rw [norm_mul, hr, one_mul]
      rcases ha with rfl | rfl
      exacts [norm_stripMap_of_re_eq_zero (by simp), norm_stripMap_of_re_eq_one (by simp)]
    have hκc : ContinuousAt κ t :=
      (contDiffAt_discChart_coord (r := r) (p := (a, t)) ha1).continuousAt.comp
        (f := fun s : ℝ => ((a, s) : ℝ × ℝ)) (Continuous.prodMk_right a).continuousAt
    have hre := Complex.continuous_re.continuousAt.comp hκc
    have him := Complex.continuous_im.continuousAt.comp hκc
    have hsq : (κ t).re * (κ t).re + (κ t).im * (κ t).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
    have hzero : (∀ᶠ s in 𝓝 t, ¬ ((κ s).re < 0 ∧ (κ s).im < 0)) → HasDerivAt (fun s : ℝ =>
        if (κ s).re < 0 ∧ (κ s).im < 0 then h * P (cornerForm r F (a, s)).re else 0) 0 t :=
      fun hev => (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun s hs => if_neg hs)
    rcases le_or_gt 0 (κ t).re with h3 | h3
    · have h4 : 0 < (κ t).re := h3.lt_of_ne fun h4 => by
        rw [← h4, mul_zero, zero_add, mul_self_eq_one_iff] at hsq
        rcases hsq with h5 | h5
        exacts [hv.2.2 (Complex.ext h4.symm h5),
          hv.1 (Complex.ext (by simpa using h4.symm) (by simpa using h5))]
      have h5 : (cornerForm r F (a, t)).im = 0 := h0 _ (hn t) h3
      rw [h5, zero_mul]
      exact hzero ((hre.eventually (lt_mem_nhds h4)).mono fun s hs h => lt_asymm hs h.1)
    · rcases lt_trichotomy (κ t).im 0 with h4 | h4 | h4
      · have hev : ∀ᶠ s in 𝓝 t, (κ s).re < 0 ∧ (κ s).im < 0 :=
          (hre.eventually (gt_mem_nhds h3)).and (him.eventually (gt_mem_nhds h4))
        have h5 : (cornerForm r F (a, t)).im = h * thinHeight (cornerForm r F (a, t)).re :=
          h1 _ (hn t) h3.le h4.le
        rw [h5, mul_assoc]
        exact (((hP _).comp t hx).const_mul h).congr_of_eventuallyEq
          (hev.mono fun s hs => if_pos hs)
      · refine absurd (Complex.ext ?_ (by simpa using h4)) hv.2.1
        rw [h4, mul_zero, add_zero, mul_self_eq_one_iff] at hsq
        rcases hsq with h5 | h5
        · linarith
        · simpa using h5
      · have hev : ∀ᶠ s in 𝓝 t, (cornerForm r F (a, s)).re = 0 :=
          ((hre.eventually (gt_mem_nhds h3)).and (him.eventually (lt_mem_nhds h4))).mono
            fun s hs => h2 _ (hn s) hs.1.le hs.2.le
        rw [hx.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev), mul_zero]
        exact hzero ((him.eventually (lt_mem_nhds h4)).mono fun s hs h => lt_asymm hs h.2)
  · dsimp only
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    · rw [abs_zero]
      positivity

end FurtherProofs.NeckTriangles

end
