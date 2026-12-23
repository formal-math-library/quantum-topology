/-
Tubes beside circles in a plane are saddles and their inverses.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.BandSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.PlaneLinks

/-!
# Tubes as saddles

A tube joins a point of a circle in a plane with a strand over it.  In a chart in which the circle
and the strand lie in one plane, the tube is a saddle followed by the inverse saddle.

## Main definition

* `FurtherProofs.SingularCube.tubeChart`: the chart.

## Main results

* `FurtherProofs.SingularCube.mem_tubeSurface_columnBand_iff`: the surface of a tube.
* `FurtherProofs.SingularCube.LinkGroups.exists_saddles_of_tube`: **the saddles**.
-/

open Set Filter Function Manifold
open Real (smoothTransition)
open FloerTheory.BorderedUniqueness.Lower (deriv_smoothTransition_eq_zero deriv_smoothTransition_pos)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### The height of the band -/

private theorem bandMap_mem_bandRegion {w : ℂ} (h : w.re ^ 2 < 2) (h' : w.im ^ 2 < 9) :
    bandMap w ∈ bandRegion := by
  have h1 := bandMap_re_sq w
  have h2 := mul_nonneg (sq_nonneg (2 * (bandMap w).re - 1)) (sq_nonneg w.im)
  refine Complex.mem_reProdIm.2 ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [bandMap_im]
  constructor <;> nlinarith

private theorem le_re_of_mem_bandRegion {w : ℂ} (h : bandMap w ∈ bandRegion) : -19 ≤ w.re := by
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := Complex.mem_reProdIm.1 h
  rw [bandMap_im] at h2 h3
  have h4 : 0 ≤ √(1 + w.im ^ 2) := Real.sqrt_nonneg _
  have h5 : √(1 + w.im ^ 2) < 5 := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
  rw [← bandMap_re w]
  nlinarith

/-- The height of the band over the plane of the circle and the strand. -/
private def bandHeight (w : ℂ) : ℝ :=
  ((bandMap w).re - smoothTransition (bandMap w).re) * smoothTransition (w.re + 20)

private theorem contDiff_bandHeight : ContDiff ℝ ∞ bandHeight :=
  have h : ContDiff ℝ ∞ fun w => (bandMap w).re := Complex.reCLM.contDiff.comp contDiff_bandMap
  (h.sub (smoothTransition.contDiff.comp h)).mul
    (smoothTransition.contDiff.comp (Complex.reCLM.contDiff.add contDiff_const))

private theorem bandHeight_eq_zero {w : ℂ} (h : bandSaddle 0 w = 0) : bandHeight w = 0 := by
  rcases le_or_gt (-20) w.re with h1 | h1
  · rw [bandSaddle_eq_bandEquation h1, bandEquation] at h
    have h2 : (bandMap w).re * ((bandMap w).re - 1) * (1 + (bandMap w).im ^ 2) = 0 := by
      linear_combination h / 4
    refine mul_eq_zero_of_left ?_ _
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by positivity)) with h3 | h3
    · simp [h3]
    · simp [sub_eq_zero.1 h3]
  · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos (by linarith))

/-! ### The chart -/

variable {Y : Type*} {l : ℂ × ℝ → Y} {L : Set Y}

/-- The chart of the column `l` in which a circle and the strand over it lie in one plane. -/
def tubeChart (l : ℂ × ℝ → Y) (p : ℂ × ℝ) : Y :=
  l (bandMap p.1, smoothTransition (bandMap p.1).re + p.2)

/-- The coordinates of the chart. -/
private def bandLift : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun p := (bandMap p.1, smoothTransition (bandMap p.1).re + p.2)
  invFun p := (bandMap.symm p.1, p.2 - smoothTransition p.1.re)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := ((contDiff_bandMap.comp contDiff_fst).prodMk ((smoothTransition.contDiff.comp
    (Complex.reCLM.contDiff.comp (contDiff_bandMap.comp contDiff_fst))).add contDiff_snd)).contMDiff
  contMDiff_invFun := ((bandMap.symm.contMDiff.contDiff.comp contDiff_fst).prodMk
    (contDiff_snd.sub (smoothTransition.contDiff.comp
      (Complex.reCLM.contDiff.comp contDiff_fst)))).contMDiff

theorem range_tubeChart (l : ℂ × ℝ → Y) : range (tubeChart l) = range l :=
  bandLift.surjective.range_comp l

theorem IsChartOff.tubeChart [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {U : Set Y} (hl : IsChartOff U l) : IsChartOff U (tubeChart l) :=
  hl.comp bandLift.isLocalDiffeomorph bandLift.injective

/-- **The surface of a tube** in this chart. -/
theorem mem_tubeSurface_columnBand_iff (hl : Injective l)
    (hL : ∀ p, tubeChart l p ∈ L ↔ bandSaddle 0 p.1 = 0 ∧ p.2 = 0) {t : ℝ} {p : ℂ × ℝ} :
    (t, tubeChart l p) ∈ tubeSurface (columnBand l) L ↔
      bandSaddle (smoothTransition (4 - t ^ 2)) p.1 = 0 ∧ p.2 = bandHeight p.1 := by
  have hz {z : ℂ} : columnBand l (z, 0) = tubeChart l p ↔
      z = bandMap p.1 ∧ p.2 = (bandMap p.1).re - smoothTransition (bandMap p.1).re := by
    rw [columnBand, tubeChart, hl.eq_iff, Prod.mk.injEq]
    refine and_congr_right ?_
    rintro rfl
    constructor <;> intro h <;> linarith
  have hh (h : bandMap p.1 ∈ bandRegion) :
      bandHeight p.1 = (bandMap p.1).re - smoothTransition (bandMap p.1).re := by
    rw [bandHeight, smoothTransition.one_of_one_le (x := p.1.re + 20)
      (by linarith [le_re_of_mem_bandRegion h]), mul_one]
  have he (h : bandMap p.1 ∈ bandRegion) (c : ℝ) :=
    bandSaddle_eq_bandEquation (c := c) (by linarith [le_re_of_mem_bandRegion h] : -20 ≤ p.1.re)
  constructor
  · rintro (⟨h1, h2⟩ | ⟨z, h1, h2, h3⟩)
    · obtain ⟨h3, h4⟩ := (hL p).1 h1
      refine ⟨?_, h4.trans (bandHeight_eq_zero h3).symm⟩
      rwa [bandSaddle_eq_bandSaddle_zero fun h5 => h2 ?_]
      have h6 := bandMap_mem_bandRegion h5.1 h5.2
      refine ⟨(bandMap p.1, 0), ⟨h6, rfl⟩, hz.2 ⟨rfl, ?_⟩⟩
      rw [← hh h6, bandHeight_eq_zero h3]
      exact h4
    · obtain ⟨rfl, h4⟩ := hz.1 h2
      exact ⟨(he h1 _).trans h3, h4.trans (hh h1).symm⟩
  · rintro ⟨h1, h2⟩
    by_cases h3 : bandMap p.1 ∈ bandRegion
    · exact .inr ⟨_, h3, hz.2 ⟨rfl, h2.trans (hh h3)⟩, (he h3 _).symm.trans h1⟩
    · rw [bandSaddle_eq_bandSaddle_zero fun h5 => h3 (bandMap_mem_bandRegion h5.1 h5.2)] at h1
      refine .inl ⟨(hL p).2 ⟨h1, h2.trans (bandHeight_eq_zero h1)⟩, ?_⟩
      rintro ⟨⟨z, n⟩, ⟨h4, rfl⟩, h5⟩
      exact h3 ((hz.1 h5).1 ▸ h4)

/-! ### The time -/

/-- The size of the band in a path from the surface of a tube to two saddles. -/
private def clock (s t : ℝ) : ℝ := (1 - s) * smoothTransition (4 - (t + -2) ^ 2) +
  s * (smoothTransition t - smoothTransition (t + -3))

private theorem contDiff_clock : ContDiff ℝ ∞ (uncurry clock) := by
  have hS := smoothTransition.contDiff (n := ⊤)
  unfold uncurry clock
  fun_prop

private theorem clock_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 ≤ clock s t :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (smoothTransition.nonneg _))
    (mul_nonneg hs.1 (sub_nonneg.2 (smoothTransition.monotone (by linarith))))

private theorem clock_eq_zero {s t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 4) : clock s t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · rw [clock, smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.zero_of_nonpos ht, smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [clock, smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
    ring

private theorem clock_sub (s t : ℝ) : clock s (4 - t) = clock s t := by
  have h1 := Real.smoothTransition_one_sub t
  have h2 := Real.smoothTransition_one_sub (t + -3)
  rw [clock, clock, show 4 - t + -3 = 1 - t by ring, show 4 - t = 1 - (t + -3) by ring, h1, h2,
    show 1 - (t + -3) + -2 = -(t + -2) by ring, neg_sq]
  ring

private theorem deriv_clock_ne_zero {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : clock s t = 1 / 2) :
    deriv (clock s) t ≠ 0 := by
  wlog h2 : t ≤ 2 generalizing t
  · have h3 := this (t := 4 - t) (by rwa [clock_sub]) (by linarith)
    rw [← neg_ne_zero, ← deriv_comp_const_sub] at h3
    simpa only [clock_sub] using h3
  have h0 : 0 < t := by
    by_contra h0
    norm_num [clock_eq_zero fun h3 => h0 h3.1] at h
  have h1 : t < 1 := by
    by_contra! h1
    rw [clock, smoothTransition.one_of_one_le (by nlinarith), smoothTransition.one_of_one_le h1,
      smoothTransition.zero_of_nonpos (by linarith)] at h
    norm_num at h
  have h3 : HasDerivAt (clock s) ((1 - s) * (deriv smoothTransition (4 - (t + -2) ^ 2) *
      (-(2 * (t + -2)))) + s * (deriv smoothTransition t - deriv smoothTransition (t + -3))) t := by
    have h2 := hasDerivAt_smoothTransition ((((hasDerivAt_id' t).add_const (-2)).pow 2).const_sub 4)
    have h3 := hasDerivAt_smoothTransition ((hasDerivAt_id' t).add_const (-3))
    have h4 := hasDerivAt_smoothTransition (hasDerivAt_id' t)
    refine ((h2.const_mul (1 - s)).add ((h4.sub h3).const_mul s)).congr_deriv ?_
    simp
  rw [h3.deriv, deriv_smoothTransition_eq_zero (s := t + -3) (.inl (by linarith)), sub_zero]
  rcases hs.1.eq_or_lt with rfl | h4
  · have h4 : deriv smoothTransition (4 - (t + -2) ^ 2) ≠ 0 := fun h4 => by
      rcases smoothTransition_eq_zero_or_one h4 with h5 | h5 <;> norm_num [clock, h5] at h
    have h5 : t + -2 ≠ 0 := by linarith
    simp [h4, h5]
  · have h5 := deriv_smoothTransition_pos h0 h1
    have h6 : 0 ≤ deriv smoothTransition (4 - (t + -2) ^ 2) * (-(2 * (t + -2))) :=
      mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)
    have h7 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    positivity

/-! ### The saddles -/

private theorem isChange_bandSaddle (hl : Injective (tubeChart l))
    (hL : ∀ p, tubeChart l p ∈ L ↔ bandSaddle 0 p.1 = 0 ∧ p.2 = 0) :
    IsChange (tubeChart l) (bandSaddle 0) (bandSaddle 1) L
      {y | (1, y) ∈ changeSurface (tubeChart l) (bandSaddle 0) (bandSaddle 1) L} where
  contDiff := contDiff_bandSaddle_const 0
  contDiff' := contDiff_bandSaddle_const 1
  fderiv_ne_zero := fderiv_bandSaddle_const_ne_zero le_rfl (by norm_num)
  fderiv_ne_zero' := fderiv_bandSaddle_const_ne_zero zero_le_one (by norm_num)
  eventuallyEq := by
    filter_upwards [(isCompact_Icc (a := (-2 : ℝ)) (b := 2)).reProdIm
      (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) |>.compl_mem_cocompact] with w hw
    refine bandSaddle_eq_bandSaddle_zero fun h => hw ?_
    exact Complex.mem_reProdIm.2 ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  mem_iff := hL
  mem_iff' p := by
    refine (mem_changeSurface_iff hl).trans ?_
    rw [smoothTransition.one, one_mul, add_sub_cancel]
  mem_iff_mem hy := (mem_changeSurface_iff_of_notMem hy).symm

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {U L₀ : Set Y}

/-- **The tube is a saddle and its inverse.** -/
theorem LinkGroups.exists_saddles_of_tube (T : LinkGroups U L₀) (hl : IsChartOff U l)
    (hL : ∀ p, tubeChart l p ∈ L ↔ bandSaddle 0 p.1 = 0 ∧ p.2 = 0) {θ : T.Group L →+ T.Group L}
    (hθ : T.IsMap (tubeSurface (columnBand l) L) (-3) 3 L L θ) :
    ∃ (L' : Set Y) (m : T.Group L →+ T.Group L') (m' : T.Group L' →+ T.Group L),
      T.IsGrowth (tubeChart l) L L' m ∧ T.IsGrowth (tubeChart l) L' L m' ∧
        (∀ p, tubeChart l p ∈ L' ↔ bandSaddle 1 p.1 = 0 ∧ p.2 = 0) ∧
          (∀ y ∉ range (tubeChart l), y ∈ L ↔ y ∈ L') ∧ ∃ s : ℤˣ, ∀ x, θ x = s • m' (m x) := by
  have hg := hl.tubeChart
  have hi := hg.injective
  have hc := isChange_bandSaddle hi hL
  set L' : Set Y := {y | (1, y) ∈ changeSurface (tubeChart l) (bandSaddle 0) (bandSaddle 1) L}
  have hle : bandSaddle 0 ≤ bandSaddle 1 := fun w => by
    have h1 := mul_nonneg (smoothTransition.nonneg (2 - w.re ^ 2))
      (smoothTransition.nonneg (9 - w.im ^ 2))
    simp only [bandSaddle]
    linarith
  have hs := T.isSurface hθ
  obtain ⟨m, hm⟩ := T.exists_isMap
    (hc.isSurface hg (.inl hle) hs.isSubmanifoldAt_left fun _ => hs.mem_left_iff)
  have hs' := T.isSurface hm
  obtain ⟨m', hm'⟩ := T.exists_isMap
    (hc.symm.isSurface hg (.inr hle) hs'.isSubmanifoldAt_right fun _ => hs'.mem_right_iff)
  refine ⟨L', m, m', ⟨_, _, hc, .inl hle, hm⟩, ⟨_, _, hc.symm, .inr hle, hm'⟩, hc.mem_iff',
    fun _ => hc.mem_iff_mem, ?_⟩
  -- the tube at other times
  have hD : IsSurface U L₀ {p | (1 * p.1 + -2, p.2) ∈ tubeSurface (columnBand l) L} (-1) 5 L L := by
    refine IsSurface.comp_time one_pos ?_
    norm_num
    exact hs
  obtain ⟨n, hn⟩ := T.exists_isMap hD
  obtain ⟨u, hu⟩ := T.exists_eq_of_time (τ := fun t => 1 * t + -2) (by fun_prop)
    (fun t => by simp) hn (by norm_num; exact hθ) fun t _ y => Iff.rfl
  -- the path
  have hb : (2 : ℝ) + -3 = -1 := by norm_num
  have hb' : (2 : ℝ) - -3 = 5 := by norm_num
  have hadd (c c' d : ℝ) (w : ℂ) : bandSaddle c w + d * (bandSaddle c' w - bandSaddle c w) =
      bandSaddle (c + d * (c' - c)) w := by
    simp only [bandSaddle]
    ring
  let K : Set (ℝ × ℂ) := Icc 0 4 ×ˢ (Icc (-2) 2 ×ℂ Icc (-3) 3)
  have hK (s : ℝ) (p : ℝ × ℂ) (hp : p ∉ K) :
      bandSaddle (clock s p.1) p.2 = bandSaddle 0 p.2 := by
    by_cases ht : p.1 ∈ Icc (0 : ℝ) 4
    · exact bandSaddle_eq_bandSaddle_zero fun h => hp ⟨ht, Complex.mem_reProdIm.2
        ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩⟩
    · rw [clock_eq_zero fun h => ht (Ioo_subset_Icc_self h)]
  obtain ⟨j, hj, hjD⟩ := exists_diffeomorph_of_graphs hg (by norm_num : (-1 : ℝ) < 5)
    (F := fun s p => bandSaddle (clock s p.1) p.2) (h := fun s w => (1 - s) * bandHeight w)
    ((contDiff_bandSaddle contDiff_id).comp ((contDiff_clock.comp (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)))
    (fun s hs p _ => fderiv_bandSaddle_ne_zero (contDiff_clock.comp (contDiff_prodMk_right s))
      (clock_nonneg hs _) (deriv_clock_ne_zero hs))
    ((contDiff_const.sub contDiff_fst).mul (contDiff_bandHeight.comp contDiff_snd))
    (K := K) (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc))
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _))
    (fun s _ p hp => by rw [hK s p hp, hK 0 p hp]) (fun s _ p hp h => by
      rw [hK 0 p hp] at h
      simp [bandHeight_eq_zero h])
    (D := {p | (1 * p.1 + -2, p.2) ∈ tubeSurface (columnBand l) L})
    (D' := joinSurface (changeSurface (tubeChart l) (bandSaddle 0) (bandSaddle 1) L)
      (changeSurface (tubeChart l) (bandSaddle 1) (bandSaddle 0) L') 2 (-3))
    (fun t _ q => (mem_tubeSurface_columnBand_iff hl.injective hL).trans (by simp [clock]))
    (fun t _ q => by
      rcases le_or_gt t 2 with ht | ht
      · rw [mem_joinSurface_of_le (p := (t, _)) ht, mem_changeSurface_iff hi, hadd, clock,
          smoothTransition.zero_of_nonpos (x := t + -3) (by linarith)]
        simp
      · rw [mem_joinSurface_of_lt (p := (t, _)) ht, mem_changeSurface_iff hi, hadd, clock,
          smoothTransition.one_of_one_le (x := t) (by linarith)]
        simp [sub_eq_add_neg]) fun t _ y hy => by
      have h1 : y ∉ range l := range_tubeChart l ▸ hy
      refine (show _ ↔ y ∈ L from ⟨fun h => h.elim And.left fun ⟨_, _, h, _⟩ => (h1 ⟨_, h⟩).elim,
        fun h => .inl ⟨h, fun ⟨_, _, h⟩ => h1 ⟨_, h⟩⟩⟩).trans ?_
      rcases le_or_gt t 2 with ht | ht
      · rw [mem_joinSurface_of_le (p := (t, y)) ht, mem_changeSurface_iff_of_notMem hy]
      · rw [mem_joinSurface_of_lt (p := (t, y)) ht, mem_changeSurface_iff_of_notMem hy,
          hc.mem_iff_mem hy]
  have hs'' := hD.of_diffeomorph ((T.isSurface hm).join_left (T.isSurface hm') hb).eventually_left
    (hb' ▸ ((T.isSurface hm).join_right (T.isSurface hm') hb).eventually_right) j hj hjD
  rw [← hb'] at hs''
  obtain ⟨n', hn', v, hv⟩ := T.exists_isMap_join hm hm' hb hs''
  rw [hb'] at hn'
  obtain ⟨v', hv'⟩ := T.exists_eq_of_diffeomorph j hn hn' hj hjD
  refine ⟨u * v' * v, fun x => ?_⟩
  rw [hu, mul_assoc, mul_smul, mul_smul, hv, hv', smul_smul v, Int.units_mul_self, one_smul,
    smul_smul v', Int.units_mul_self, one_smul]

end FurtherProofs.SingularCube
