/-
Paths on the edge of a side along which the sign of a cut persists.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutFactors
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Lines

/-!
# Paths on the edge

Let a side be cut along the sheet where a map to the circle is `1`.  On the edge of the side, along
the lines on which the sheet map turns, the old sign is constant.  So from a point where the new
sign is positive and the old one is not negative a path on the edge leads to the sheet along which
both persist, and the same holds for the opposite signs.

## Main results

* `FurtherProofs.PropertyP.IsReady.edge_value`: the map that turns outside the cut side, on the
  side.
* `FurtherProofs.PropertyP.IsReady.exists_edge_path`
-/

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {E ψ Φ : N → ℂ} {X Z : N → EuclideanSpace ℝ (Fin 3)} {d : ℝ}

/-- **The new map on the side.**  On the side the map that turns outside the cut side is `1` exactly
on the sheet, and its imaginary part is that of the sheet map corrected by that of the old map. -/
theorem IsReady.edge_value (R : IsReady h E ψ X Z d) (hΦ1 : ∀ x, ‖Φ x‖ = 1) {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) {k : ℕ} {G : N → ℂ}
    (hG : G = fun x => sheetTurn h E Φ d m δ x * edgePower h E d k x) {x : N} (hx : 0 ≤ h x) :
    (G x = 1 ↔ Φ x = 1) ∧
      ∃ r > 0, (G x).im = r * (raise δ (h x) * (Φ x).im + normSq (Φ x - 1) * (E x).im) := by
  have hc : 0 < m / 2 * raise δ (h x) := mul_pos (half_pos hm) (raise_pos hδ)
  have hn := normSq_cutRoot_pos (p := m * -(E x).im) hc (hΦ1 x)
  have h1 : G x = cutMap (m * -(E x).im) (m / 2 * raise δ (h x)) (Φ x) := by
    rw [hG]
    change sheetTurn h E Φ d m δ x * edgePower h E d k x = _
    rw [edgePower_of_nonneg R.pos (R.norm_map x) hx, mul_one,
      sheetTurn_eq R.pos (by linarith [R.pos])]
  refine ⟨⟨fun h2 => ?_, fun h2 => ?_⟩, 2 * m / normSq (cutRoot (m * -(E x).im)
    (m / 2 * raise δ (h x)) (Φ x)), div_pos (by linarith) hn, ?_⟩
  · have h3 := congrArg re (h1.symm.trans h2)
    rw [re_cutMap (hΦ1 x), one_re, div_eq_one_iff_eq hn.ne', normSq_cutRoot (hΦ1 x)] at h3
    exact sub_eq_zero.1 (normSq_eq_zero.1 (by linarith))
  · have h3 : cutRoot (m * -(E x).im) (m / 2 * raise δ (h x)) 1 = m * raise δ (h x) := by
      rw [cutRoot]
      push_cast
      ring
    have h4 : (m * raise δ (h x) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hm (raise_pos hδ)).ne'
    rw [h1, h2, cutMap, h3, ← mul_conj]
    simp only [map_mul, conj_ofReal, map_one, mul_one]
    rw [pow_two, div_self (mul_ne_zero h4 h4)]
  · rw [h1, im_cutMap (hΦ1 x)]
    ring

/-- The new sign persists when the angle of the sheet map falls to zero. -/
private theorem sign_persists {a e p y p₀ y₀ : ℝ} (ha : 0 < a) (h0 : p₀ ^ 2 + y₀ ^ 2 = 1)
    (h1 : p ^ 2 + y ^ 2 = 1) (hy : 0 < y) (hp : p₀ ≤ p)
    (h : (2 - 2 * p₀) * e < a * y₀) : (2 - 2 * p) * e < a * y := by
  have h2 : p < 1 := by nlinarith
  have h3 : 0 ≤ (1 - p) * (1 - p₀) * (p - p₀) := by
    have := sub_nonneg.2 h2.le
    have := sub_nonneg.2 hp
    have : 0 ≤ 1 - p₀ := by linarith
    positivity
  have h4 : y₀ * (1 - p) ≤ y * (1 - p₀) :=
    le_of_sq_le_sq (by linear_combination 2 * h3 + (1 - p) ^ 2 * h0 - (1 - p₀) ^ 2 * h1)
      (mul_nonneg hy.le (by linarith))
  refine lt_of_mul_lt_mul_left ?_ (by linarith : 0 ≤ 1 - p₀)
  nlinarith [mul_lt_mul_of_pos_right h (sub_pos.2 h2), mul_le_mul_of_nonneg_left h4 ha.le]

variable [T2Space N] [CompactSpace N]

/-- From a point of the edge where the sheet map is not real a short path, along which the sheet map
turns towards `1`, keeps the edge and the old map. -/
private theorem exists_short_path (R : IsReady h E ψ X Z d) {s : ℝ} {x : N} (hx : h x = 0)
    (hxψ : 0 < s * (ψ x).im) :
    ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, h y = 0 ∧ E y = E x ∧ (ψ x).re ≤ (ψ y).re ∧
      0 ≤ s * (ψ y).im) ∧ ∃ y ∈ C, (ψ x).re < (ψ y).re := by
  have hψ := R.contMDiff_sheet
  have hE := R.contMDiff_map
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := R.isCompactSide.contMDiff
  set Y : N → EuclideanSpace ℝ (Fin 3) := fun y => -s • Z y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N) :=
    contMDiff_const.smul_section R.contMDiff_across
  have hrY : ∀ (f : N → ℝ) y, rateAlong Y f y = -s * rateAlong Z f y := fun f y => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y
    exact D.map_smul (-s) (Z y)
  obtain ⟨Θ, -, h0, hcurve, -, -, -, -⟩ := Manifold.exists_contMDiff_flow (I := 𝓡 3) hY
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => absurd (mem_univ x) hx
  have hc : Continuous fun t => Θ t x := (hcurve x).continuous
  obtain ⟨η, hη, hU⟩ : ∃ η > 0, ∀ t ∈ Icc 0 η, |h (Θ t x)| < d ∧ 0 < s * (ψ (Θ t x)).im := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |h (Θ t x)| < d ∧ 0 < s * (ψ (Θ t x)).im :=
      ((hh.continuous.comp hc).abs.continuousAt.eventually_lt_const
        (by simpa [h0, hx] using R.pos)).and
      ((continuous_const.mul (continuous_im.comp (hψ.continuous.comp hc))).continuousAt
        |>.eventually_const_lt (by simpa [h0] using hxψ))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨η / 2, half_pos hη, fun t ht => h2 (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2])⟩
  have hne : ∀ t ∈ Icc 0 η, ψ (Θ t x) ≠ -1 := fun t ht h1 => by
    have := (hU t ht).2
    simp [h1] at this
  have hconst : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ t ∈ Icc 0 η, rateAlong Z f (Θ t x) = 0) → ∀ t ∈ Icc 0 η, f (Θ t x) = f x :=
      fun {f} hf h1 t ht => by
    have h2 := constant_of_has_deriv_right_zero (f := fun t => f (Θ t x))
      (hf.continuous.comp hc).continuousOn (fun r hr => by
        have := (hasDerivAt_of_isMIntegralCurve hf (hcurve x) r).hasDerivWithinAt (s := Ici r)
        rwa [hrY, h1 r ⟨hr.1, hr.2.le⟩, mul_zero] at this) t ht
    simpa only [h0] using h2
  have hrE : ∀ t ∈ Icc 0 η, complexRate Z E (Θ t x) = 0 := fun t ht => by
    rw [complexRate_eq (hE.mdifferentiableAt (by simp)) (Eventually.of_forall R.norm_map),
      (R.edge_across _ (hU t ht).1.le (hne t ht)).2]
    simp
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).re := reCLM.contDiff.contMDiff.comp hψ
  have hmono : StrictMonoOn (fun t => (ψ (Θ t x)).re) (Icc 0 η) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hre.continuous.comp hc).continuousOn fun t ht => by
      have ht' := interior_subset ht
      obtain ⟨h1, h2⟩ := hU t ht'
      have h3 : ∀ᶠ y in 𝓝 (Θ t x), ‖ψ y‖ = 1 := by
        filter_upwards [hh.continuous.abs.continuousAt.eventually_lt_const h1] with y hy
        exact R.norm_sheet y (abs_lt.1 hy).1.le
      have h4 := R.sheet_across _ (abs_lt.1 h1).1.le (hne t ht')
      rw [(hasDerivAt_of_isMIntegralCurve hre (hcurve x) t).deriv, hrY,
        (rateAlong_re_im (hψ.mdifferentiableAt (by simp))).1,
        complexRate_eq (hψ.mdifferentiableAt (by simp)) h3]
      simpa [mul_assoc, mul_comm, mul_left_comm] using mul_pos h4 h2
  have hl : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hr : η ∈ Icc 0 η := ⟨hη.le, le_rfl⟩
  refine ⟨(fun t => Θ t x) '' Icc 0 η, isPreconnected_Icc.image _ hc.continuousOn, ⟨0, hl, h0 x⟩,
    ?_, _, mem_image_of_mem _ hr, by simpa only [h0] using hmono hl hr hη⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(hconst hh (fun t ht => (R.edge_across _ (hU t ht).1.le (hne t ht)).1) t ht).trans hx,
    Complex.ext ?_ ?_, by simpa only [h0] using hmono.monotoneOn hl ht ht.1, (hU t ht).2.le⟩
  · exact hconst (f := fun y => (E y).re) (reCLM.contDiff.contMDiff.comp hE) (fun t ht => by
      rw [(rateAlong_re_im (hE.mdifferentiableAt (by simp))).1, hrE t ht, zero_re]) t ht
  · exact hconst (f := fun y => (E y).im) (imCLM.contDiff.contMDiff.comp hE) (fun t ht => by
      rw [(rateAlong_re_im (hE.mdifferentiableAt (by simp))).2, hrE t ht, zero_im]) t ht

/-- **Paths on the edge.**  From a point of the edge where the sign `s` of the cut is positive and
that of the side is not negative, a path on the edge leads to the sheet along which both persist. -/
theorem IsReady.exists_edge_path (R : IsReady h E ψ X Z d) (hΦ1 : ∀ x, ‖Φ x‖ = 1)
    (hΦψ : ∀ x, -d ≤ h x → Φ x = ψ x) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) {k : ℕ} {G : N → ℂ}
    (hG : G = fun x => sheetTurn h E Φ d m δ x * edgePower h E d k x) {s : ℝ} (hs : s ^ 2 = 1)
    {z : N} (hz : h z = 0) (hzE : s * (E z).im ≤ 0) (hzG : 0 < s * (G z).im) :
    ∃ S, IsPreconnected S ∧ z ∈ S ∧ (∃ w ∈ S, G w = 1) ∧
      ∀ y ∈ S, h y = 0 ∧ s * (E y).im ≤ 0 ∧ (G y = 1 ∨ 0 < s * (G y).im) := by
  have hd := R.pos
  have hψ := R.contMDiff_sheet.continuous
  have ha : 0 < raise δ 0 := raise_pos hδ
  have hcirc : ∀ y, h y = 0 → (ψ y).re ^ 2 + (s * (ψ y).im) ^ 2 = 1 := fun y hy => by
    have h1 := R.norm_sheet y (by linarith)
    have h2 : (ψ y).re * (ψ y).re + (ψ y).im * (ψ y).im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, h1, one_pow]
    rw [mul_pow, hs]
    linear_combination h2
  have hval : ∀ y, h y = 0 → (G y = 1 ↔ ψ y = 1) ∧ (0 < s * (G y).im ↔
      (2 - 2 * (ψ y).re) * -(s * (E y).im) < raise δ 0 * (s * (ψ y).im)) := fun y hy => by
    obtain ⟨h1, r, hr, h2⟩ := R.edge_value hΦ1 hm hδ hG hy.ge
    rw [normSq_sub_one (hΦ1 y), hΦψ y (by linarith), hy] at h2
    rw [hΦψ y (by linarith)] at h1
    have h3 : s * (G y).im = r * (raise δ 0 * (s * (ψ y).im) -
        (2 - 2 * (ψ y).re) * -(s * (E y).im)) := by
      rw [h2]
      ring
    rw [h3, mul_pos_iff_of_pos_left hr, sub_pos]
    exact ⟨h1, Iff.rfl⟩
  have hzG' := (hval z hz).2.1 hzG
  have hle : ∀ y, h y = 0 → (ψ y).re ≤ 1 := fun y hy => by nlinarith [hcirc y hy]
  have hzψ : 0 < s * (ψ z).im := by
    refine pos_of_mul_pos_right (lt_of_le_of_lt ?_ hzG') ha.le
    exact mul_nonneg (by linarith [hle z hz]) (by linarith)
  set K := {y | h y = 0 ∧ E y = E z ∧ (ψ z).re ≤ (ψ y).re ∧ 0 ≤ s * (ψ y).im}
  have hK : IsClosed K :=
    (isClosed_eq R.isCompactSide.contMDiff.continuous continuous_const).inter
      ((isClosed_eq R.contMDiff_map.continuous continuous_const).inter
      ((isClosed_le continuous_const (continuous_re.comp hψ)).inter
      (isClosed_le continuous_const (continuous_const.mul (continuous_im.comp hψ)))))
  have hzK : z ∈ K := ⟨hz, rfl, le_rfl, hzψ.le⟩
  set S := connectedComponentIn K z
  have hS : IsClosed S := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hzK))
      (closure_minimal (connectedComponentIn_subset K z) hK))
  obtain ⟨x, hxS, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨z, mem_connectedComponentIn hzK⟩
    (continuous_re.comp hψ).continuousOn
  have hone : ∀ y ∈ K, s * (ψ y).im = 0 → ψ y = 1 := fun y ⟨hy, _, h2, _⟩ h1 => by
    have h3 := hcirc y hy
    have h4 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one (ψ z).re).1
      (by linarith [hcirc z hz, pow_pos hzψ 2]))).1
    have h5 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [h1, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h3
    exact Complex.ext (h3.resolve_right (by linarith)) ((mul_eq_zero.1 h1).resolve_left h5)
  refine ⟨S, isPreconnected_connectedComponentIn, mem_connectedComponentIn hzK, ⟨x, hxS, ?_⟩,
    fun y hy => ?_⟩
  · have hxK := connectedComponentIn_subset K z hxS
    refine (hval x hxK.1).1.2 (hone x hxK (hxK.2.2.2.eq_of_not_lt fun h1 => ?_).symm)
    obtain ⟨C, hC, hxC, h2, y, hy, h3⟩ := exists_short_path R hxK.1 h1
    have h4 : C ⊆ K := fun y hy => ⟨(h2 y hy).1, (h2 y hy).2.1.trans hxK.2.1,
      hxK.2.2.1.trans (h2 y hy).2.2.1, (h2 y hy).2.2.2⟩
    have h5 := hC.subset_connectedComponentIn hxC h4
    rw [← connectedComponentIn_eq hxS] at h5
    exact (hmax (h5 hy)).not_gt h3
  · obtain ⟨h1, h2, h3, h4⟩ := connectedComponentIn_subset K z hy
    refine ⟨h1, by rwa [h2], ?_⟩
    rcases h4.eq_or_lt with h5 | h5
    · exact Or.inl ((hval y h1).1.2 (hone y ⟨h1, h2, h3, h4⟩ h5.symm))
    · refine Or.inr ((hval y h1).2.2 ?_)
      rw [h2]
      exact sign_persists ha (hcirc z hz) (hcirc y h1) h5 h3 hzG'

end FurtherProofs.PropertyP
