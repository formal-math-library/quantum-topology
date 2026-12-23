/-
A smooth disc bounded by a circle cut by a chord.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.DiscRim
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ChordDisc.Model

/-!
# A smooth disc bounded by a circle which crosses a surface

A chart on the tube about a circle and on a box about its upper half reads a function `D` as the
height under the chord at height `s`.  If a loop inside the circle and under the chord bounds a
singular disc where `D` is positive and off the circle, then the circle bounds a smooth disc
which is the plane of the chart near the circle and about and beyond the chord, and where `D` is
positive exactly under the chord.

## Main results

* `FloerAnalysis.MOV.exists_disc_chordRim`: the disc.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis.MOV
open ChordDisc

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {τ s : ℝ}

/-- Points of the plane on a ray are ray points. -/
private theorem rayPoint_eq_planePoint (κ : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (x : ℝ) :
    rayPoint κ (u, x) = planePoint (x • u) :=
  PiLp.ext fun i => by fin_cases i <;> simp [rayPoint, planePoint, hu]

/-- The height of the plane is smooth. -/
private theorem contDiff_modelHeight_plane (hτ : 0 < τ) (hτ1 : τ < 1) :
    ContDiff ℝ ∞ fun ζ : ℂ => modelHeight τ s (planePoint ζ) := by
  refine contDiff_iff_contDiffAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | h
  · have hev : (fun y : ℂ => modelHeight τ s (planePoint y)) =ᶠ[𝓝 0]
        fun y => chordHeight s (planePoint y 1) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt
        (continuousAt_const (y := (1 : ℝ) / 2)) (by simp)] with y hy
      rw [modelHeight, circleHeight_eq_one hτ, one_mul]
      rw [norm_tubeVec_planePoint]
      exact le_abs.2 (.inr (by linarith))
    exact ((contDiff_chordHeight s).comp contDiff_planePoint).contDiffAt.congr_of_eventuallyEq hev
  · refine (contDiffAt_modelHeight ?_).comp ζ contDiff_planePoint.contDiffAt
    have : planePoint ζ 0 ^ 2 + planePoint ζ 1 ^ 2 = ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [planePoint]
      ring
    rw [this, Real.sqrt_sq (norm_nonneg ζ)]
    exact norm_pos_iff.2 h

/-- The small positive levels of the height are regular. -/
private theorem fderiv_modelHeight_ne_zero (hτ : 0 < τ) (hτ8 : τ < 1 / 8) (hs : 0 < s)
    (hs4 : s ≤ 1 / 4) {p : E3} (hp : ‖tubeVec p‖ < τ) (h0 : 0 < modelHeight τ s p)
    (h4 : modelHeight τ s p < 1 / 4) : fderiv ℝ (modelHeight τ s) p ≠ 0 := by
  intro hzero
  have hax := axis_pos (hp.trans (by linarith))
  set a := √(p 0 ^ 2 + p 1 ^ 2)
  have ha : |1 - a| < τ := (Complex.abs_re_le_norm (tubeVec p)).trans_lt hp
  have ha' := abs_lt.1 ha
  obtain ⟨hA, hp1⟩ := (modelHeight_pos_iff hs).1 h0
  have hB : 0 < chordHeight s (p 1) := (chordHeight_pos_iff hs).2 hp1
  have key : ∀ {γ : ℝ → E3} {d : ℝ}, ContDiff ℝ ∞ γ → γ 0 = p →
      HasDerivAt (fun t => modelHeight τ s (γ t)) d 0 → d = 0 := fun {γ d} hγ hγ0 hd => by
    have h1 : HasFDerivAt (modelHeight τ s) (fderiv ℝ (modelHeight τ s) p) p :=
      ((contDiffAt_modelHeight hax).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hγ.differentiable (by simp) 0).hasDerivAt) hγ0.symm
    rw [hzero] at h2
    exact hd.unique h2
  have hlin : ∀ {f : ℝ → ℝ} {d : ℝ}, HasDerivAt f d 0 → saturate (f 0) < 1 / 2 →
      HasDerivAt (fun t => saturate (f t)) d 0 := fun {f d} hf h => by
    have h' : f 0 < 1 / 2 := not_le.1 fun h' =>
      absurd ((saturate_of_le le_rfl).symm.le.trans (saturate_monotone h')) (not_le.2 h)
    exact hf.congr_of_eventuallyEq ((hf.continuousAt.eventually_lt continuousAt_const h').mono
      fun t ht => saturate_of_le ht.le)
  by_cases hs1 : circleHeight τ p < 1 / 2
  · have hsq : ∀ {γ : ℝ → E3} {d : ℝ}, γ 0 = p →
        HasDerivAt (fun t => (1 - √(γ t 0 ^ 2 + γ t 1 ^ 2)) ^ 2 + γ t 2 ^ 2) d 0 →
        HasDerivAt (fun t => circleHeight τ (γ t)) (d / (τ / 2) ^ 2) 0 := fun {γ d} hγ0 hd => by
      have := hlin (hd.div_const ((τ / 2) ^ 2))
        (by rw [hγ0, ← norm_sq_tubeVec]; exact hs1)
      simpa only [circleHeight, norm_sq_tubeVec] using this
    by_cases h2 : p 2 = 0
    · have hne : 1 - a ≠ 0 := fun h => by
        rw [circleHeight, norm_sq_tubeVec, show √(p 0 ^ 2 + p 1 ^ 2) = a from rfl, h, h2] at hA
        simp [saturate_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at hA
      obtain ⟨i, hi2, hpi, hconst⟩ : ∃ i : Fin 3, i ≠ 2 ∧ p i ≠ 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), chordHeight s ((p + t • EuclideanSpace.single i (1 : ℝ)) 1) =
            chordHeight s (p 1) := by
        by_cases h00 : p 0 = 0
        · have hp1a : |p 1| = a := by
            simp [a, h00, Real.sqrt_sq_eq_abs]
          have hneg : p 1 < 0 := by
            by_contra hc
            rw [abs_of_nonneg (not_lt.1 hc)] at hp1a
            linarith
          refine ⟨1, by decide, hneg.ne, ?_⟩
          have hcont : ContinuousAt
              (fun t : ℝ => (p + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) 0 := by
            simpa using (by fun_prop : Continuous fun t : ℝ => p 1 + t).continuousAt
          filter_upwards [hcont.eventually_lt (continuousAt_const (y := s / 2))
            (by simp; linarith)] with t ht
          rw [chordHeight_eq_one hs ht.le, chordHeight_eq_one hs (by linarith)]
        · exact ⟨0, by decide, h00, Eventually.of_forall fun t => by simp⟩
      have hc : ∀ j, HasDerivAt (fun t : ℝ => (p + t • EuclideanSpace.single i (1 : ℝ)) j)
          (if j = i then 1 else 0) 0 := fun j => by
        by_cases hj : j = i
        · subst hj; simpa using (hasDerivAt_id (0 : ℝ)).const_add (p j)
        · simpa [hj] using hasDerivAt_const (0 : ℝ) (p j)
      have hsum := ((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)
      have hsqrt := hsum.sqrt (by simpa using (Real.sqrt_pos.1 hax).ne')
      have hd := ((hsqrt.const_sub 1).fun_pow 2).fun_add ((hc 2).fun_pow 2)
      have hγs : ContDiff ℝ ∞ fun t : ℝ => p + t • EuclideanSpace.single i (1 : ℝ) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have := key hγs (by simp)
        (((hsq (γ := fun t => p + t • EuclideanSpace.single i (1 : ℝ)) (by simp) hd).mul_const
          (chordHeight s (p 1))).congr_of_eventuallyEq
            (hconst.mono fun t ht => by simp only [modelHeight, ht]))
      have hor : i = 0 ∨ i = 1 := by
        fin_cases i <;> simp_all
      rcases hor with rfl | rfl <;>
        simp [h2, show √(p 0 ^ 2 + p 1 ^ 2) = a from rfl, hB.ne', hne, hpi, hax.ne', hτ.ne']
          at this
    · have hγs : ContDiff ℝ ∞ fun t : ℝ => p + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hd : HasDerivAt (fun t : ℝ => (1 - a) ^ 2 + (p 2 + t) ^ 2) (2 * p 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (p 2)).fun_pow 2).const_add ((1 - a) ^ 2)
      have h3 := hsq (γ := fun t => p + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp)
        (by simpa [a] using hd)
      have := key hγs (by simp) ((h3.mul_const (chordHeight s (p 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [modelHeight]))
      simp [h2, hB.ne', hτ.ne'] at this
  · have hB2 : chordHeight s (p 1) < 1 / 2 := by
      have := not_lt.1 hs1
      simp only [modelHeight] at h4
      nlinarith
    have hp2 : s / 2 < p 1 := not_le.1 fun h => by
      rw [chordHeight_eq_one hs h] at hB2; linarith
    have hp0 : p 0 ≠ 0 := fun h => by
      have : a = |p 1| := by simp [a, h, Real.sqrt_sq_eq_abs]
      rw [abs_of_pos (by linarith)] at this
      linarith
    set γ : ℝ → E3 := fun t =>
      !₂[p 0 * Real.cos t - p 1 * Real.sin t, p 0 * Real.sin t + p 1 * Real.cos t, p 2]
    have hγ : ContDiff ℝ ∞ γ := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [γ] <;> fun_prop
    have hγ0 : γ 0 = p := PiLp.ext fun i => by fin_cases i <;> simp [γ]
    have hrot : ∀ t, circleHeight τ (γ t) = circleHeight τ p := fun t => by
      have : (p 0 * Real.cos t - p 1 * Real.sin t) ^ 2 + (p 0 * Real.sin t + p 1 * Real.cos t) ^ 2
          = p 0 ^ 2 + p 1 ^ 2 := by
        linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq t
      simp [circleHeight, norm_sq_tubeVec, γ, this]
    have hd : HasDerivAt (fun t => 4 * (s - (p 0 * Real.sin t + p 1 * Real.cos t)) / s)
        (-4 * p 0 / s) 0 := by
      simpa using ((((Real.hasDerivAt_sin 0).const_mul (p 0)).fun_add
        ((Real.hasDerivAt_cos 0).const_mul (p 1))).const_sub s |>.const_mul 4).div_const s
    have := key hγ hγ0 (((hlin hd (by simpa [chordHeight] using hB2)).const_mul
      (circleHeight τ p)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp only [modelHeight, hrot]; simp [γ, chordHeight]))
    simp [hA.ne', hp0, hs.ne'] at this

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The saturated squared distance to the circle, read in the manifold. -/
private theorem exists_circleFunction {g : OpenPartialHomeomorph E3 M} (hτ : 0 < τ)
    (hτ8 : τ < 1 / 8) (hsub : chordDomain τ ⊆ g.source)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source)
    (hg' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target) :
    ∃ Φ₁ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Φ₁ ∧ (∀ x, 0 ≤ Φ₁ x) ∧
      (∀ p ∈ chordDomain τ, Φ₁ (g p) = circleHeight τ p) ∧
      (∀ x, Φ₁ x = 0 → ∃ z : ℂ, ‖z‖ = 1 ∧ g (planePoint z) = x) ∧
      ∀ x, (¬ ∃ p, ‖tubeVec p‖ < τ ∧ g p = x) → ∀ᶠ y in 𝓝 x, Φ₁ y = 1 := by
  classical
  set Φ₁ : M → ℝ := fun x =>
    if x ∈ g.target ∧ ‖tubeVec (g.symm x)‖ < τ then circleHeight τ (g.symm x) else 1
  have hsrc : ∀ {p}, ‖tubeVec p‖ < τ → p ∈ g.source := fun {p} hp => hsub (.inl hp)
  set K : Set M := g '' {p | ‖tubeVec p‖ ≤ τ / 2}
  have hK : IsClosed K := by
    refine (IsCompact.image_of_continuousOn ?_ (hg.continuousOn.mono fun p hp =>
      hsrc (lt_of_le_of_lt hp (by linarith)))).isClosed
    refine (isCompact_closedBall (0 : E3) 3).of_isClosed_subset
      (isClosed_le continuous_tubeVec.norm continuous_const) fun p (hp : ‖tubeVec p‖ ≤ _) => ?_
    have h1 := (Complex.abs_re_le_norm (tubeVec p)).trans hp
    have h2 := (Complex.abs_im_le_norm (tubeVec p)).trans hp
    simp only [tubeVec, abs_neg] at h1 h2
    rw [abs_le] at h1 h2
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sq_sqrt (show 0 ≤ p 0 ^ 2 + p 1 ^ 2 by positivity),
      Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)]
  have hout : ∀ x ∉ K, Φ₁ x = 1 := fun x hx => by
    by_cases hxt : x ∈ g.target ∧ ‖tubeVec (g.symm x)‖ < τ
    · simp only [Φ₁, if_pos hxt]
      exact circleHeight_eq_one hτ
        (not_lt.1 fun hlt => hx ⟨g.symm x, hlt.le, g.right_inv hxt.1⟩)
    · simp only [Φ₁, if_neg hxt]
  refine ⟨Φ₁, fun x => ?_, fun x => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ K
    · obtain ⟨p, hp, rfl⟩ := hx
      have hpτ : ‖tubeVec p‖ < τ := lt_of_le_of_lt hp (by linarith)
      have hev : ∀ᶠ y in 𝓝 (g p), y ∈ g.target ∧ ‖tubeVec (g.symm y)‖ < τ :=
        Filter.Eventually.and (g.open_target.mem_nhds (g.map_source (hsrc hpτ)))
          ((continuous_tubeVec.norm.continuousAt.comp
            (g.continuousAt_symm (g.map_source (hsrc hpτ)))).eventually_lt continuousAt_const
              (by simpa [g.left_inv (hsrc hpτ)] using hpτ))
      refine (((contDiffAt_circleHeight (τ := τ)
        (axis_pos (hpτ.trans (by linarith)))).contMDiffAt.comp_of_eq (hg'.contMDiffAt
          (g.open_target.mem_nhds (g.map_source (hsrc hpτ)))) (g.left_inv (hsrc hpτ))
            :)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      simp only [Φ₁, comp_apply, if_pos hy]
    · refine contMDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact hout y hy
  · by_cases hxt : x ∈ g.target ∧ ‖tubeVec (g.symm x)‖ < τ
    · simp only [Φ₁, if_pos hxt]; exact circleHeight_nonneg τ _
    · simp only [Φ₁, if_neg hxt]; exact zero_le_one
  · simp only [Φ₁, g.left_inv (hsub hp)]
    by_cases h : ‖tubeVec p‖ < τ
    · rw [if_pos ⟨g.map_source (hsub hp), h⟩]
    · rw [if_neg fun h' => h h'.2, circleHeight_eq_one hτ (by linarith [not_lt.1 h])]
  · by_cases hxt : x ∈ g.target ∧ ‖tubeVec (g.symm x)‖ < τ
    · simp only [Φ₁, if_pos hxt] at hx
      set p := g.symm x
      have h0 : tubeVec p = 0 := by
        by_contra h
        have : 0 < ‖tubeVec p‖ ^ 2 / (τ / 2) ^ 2 := by positivity
        exact (saturate_pos this).ne' hx
      refine ⟨⟨p 0, p 1⟩, ?_, ?_⟩
      · rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
        linarith [show 1 - √(p 0 ^ 2 + p 1 ^ 2) = 0 from congrArg Complex.re h0]
      · rw [show planePoint ⟨p 0, p 1⟩ = p from PiLp.ext fun i => by
          fin_cases i <;> simp [planePoint]
          linarith [show -p 2 = 0 from congrArg Complex.im h0]]
        exact g.right_inv hxt.1
    · simp [Φ₁, if_neg hxt] at hx
  · have hxK : x ∉ K := fun ⟨p, hp, hpx⟩ => hx ⟨p, lt_of_le_of_lt hp (by linarith), hpx⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact hout y hy

/-- The steps of the motion of the levels: one up to `e + a / 2` and none from `e + a` on. -/
private def levelStep (e a h : ℝ) : ℝ :=
  Real.smoothTransition ((e + a - h) / (a / 2))

/-- The radius moved out to the level. -/
private def movedRadius (τ s ε e a : ℝ) (ζ : ℂ) : ℝ :=
  ‖ζ‖ + levelStep e a (modelHeight τ s (planePoint ζ) - ε) *
    (1 + e - (modelHeight τ s (planePoint ζ) - ε) - ‖ζ‖)

/-- The radial motion of the region above a level onto the open disc. -/
private theorem levelMotion_spec {ε e a : ℝ} (hτ : 0 < τ) (hτ8 : τ < 1 / 8) (hs : 0 < s)
    (hε : 0 < ε) (hε8 : ε < 1 / 16) (he : e < ε / 2) (ha : 0 < a) (hae : a ≤ e)
    (haμ : a ≤ τ / 2 * ε) :
    ∃ R : ℂ → ℂ, InjOn R {ζ | ‖ζ‖ < 1 ∧ e < modelHeight τ s (planePoint ζ) - ε} ∧
      (∀ ζ, ‖ζ‖ < 1 → e < modelHeight τ s (planePoint ζ) - ε →
        ‖R ζ‖ < 1 ∧ ContDiffAt ℝ ∞ R ζ ∧ Injective (fderiv ℝ R ζ)) ∧
      ∀ ζ, ‖ζ‖ < 1 → e < modelHeight τ s (planePoint ζ) - ε →
        modelHeight τ s (planePoint ζ) - ε < e + a / 2 →
          R ζ = ((1 + e - (modelHeight τ s (planePoint ζ) - ε)) / ‖ζ‖) • ζ := by
  set H : ℂ → ℝ := fun ζ => modelHeight τ s (planePoint ζ) - ε
  set f := movedRadius τ s ε e a
  have hfdef : ∀ ζ, f ζ = ‖ζ‖ + levelStep e a (H ζ) * (1 + e - H ζ - ‖ζ‖) := fun ζ => rfl
  have hH : ContDiff ℝ ∞ H :=
    (contDiff_modelHeight_plane hτ (by linarith)).sub contDiff_const
  have hstep : ContDiff ℝ ∞ (levelStep e a) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hstep0 : ∀ h, e + a ≤ h → levelStep e a h = 0 := fun h hh =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hstep1 : ∀ h, h ≤ e + a / 2 → levelStep e a h = 1 := fun h hh =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hanti : Antitone (levelStep e a) := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hs0 : ∀ h, 0 ≤ levelStep e a h := fun h => Real.smoothTransition.nonneg _
  have hs1 : ∀ h, levelStep e a h ≤ 1 := fun h => Real.smoothTransition.le_one _
  -- the gap to the circle
  have hgap : ∀ ζ, ‖ζ‖ < 1 → e < H ζ → a < 1 - ‖ζ‖ := fun ζ hζ hh => by
    by_contra hle
    have hc : circleHeight τ (planePoint ζ) ≤ ε := by
      refine circleHeight_le ?_ (by linarith)
      rw [norm_tubeVec_planePoint, sq_abs, div_le_iff₀ (by positivity)]
      have h2 : (‖ζ‖ - 1) ^ 2 ≤ (τ / 2 * ε) ^ 2 :=
        sq_le_sq' (by linarith [not_lt.1 hle]) (by nlinarith)
      nlinarith [mul_pos hε (show (0 : ℝ) < (τ / 2) ^ 2 by positivity)]
    have h3 : modelHeight τ s (planePoint ζ) ≤ ε := (modelHeight_le _).trans hc
    simp only [H] at hh
    linarith
  have hpos : ∀ ζ, ‖ζ‖ < 1 → e < H ζ → 0 ≤ levelStep e a (H ζ) * (1 + e - H ζ - ‖ζ‖) :=
    fun ζ hζ hh => by
      rcases le_or_gt (e + a) (H ζ) with h | h
      · rw [hstep0 _ h, zero_mul]
      · exact mul_nonneg (hs0 _) (by linarith [hgap ζ hζ hh])
  have hf0 : ∀ ζ, ‖ζ‖ < 1 → e < H ζ → ‖ζ‖ ≤ f ζ ∧ f ζ < 1 := fun ζ hζ hh => by
    refine ⟨by rw [hfdef]; linarith [hpos ζ hζ hh], ?_⟩
    rw [hfdef]
    rcases (hs1 (H ζ)).lt_or_eq with h1 | h1
    · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hζ),
        mul_nonneg (hs0 (H ζ)) (sub_nonneg.2 hh.le)]
    · rw [h1]; linarith
  set R : ℂ → ℂ := fun ζ => (f ζ / ‖ζ‖) • ζ
  have hRn : ∀ ζ, ‖ζ‖ < 1 → e < H ζ → ‖R ζ‖ = f ζ := fun ζ hζ hh => by
    rcases eq_or_ne ζ 0 with rfl | h0
    · have h1 : H 0 = 1 - ε := by
        simp only [H, modelHeight]
        rw [circleHeight_eq_one hτ (by rw [norm_tubeVec_planePoint]; norm_num; linarith),
          chordHeight_eq_one hs (by simp [planePoint]; linarith), one_mul]
      simp [R, hfdef, hstep0 _ (show e + a ≤ H 0 by rw [h1]; linarith)]
    · have hn := norm_pos_iff.2 h0
      simp only [R, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (hn.trans_le (hf0 ζ hζ hh).1) hn), div_mul_cancel₀ _ hn.ne']
  -- monotone on rays
  have hmono : ∀ u : ℂ, ‖u‖ = 1 → ∀ x y : ℝ, 0 ≤ x → x < y → y < 1 → e < H (x • u) →
      e < H (y • u) → f (x • u) < f (y • u) := fun u hu x y hx hxy hy hhx hhy => by
    have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
    have hn : ∀ t, 0 ≤ t → ‖t • u‖ = t := fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg ht, hu, mul_one]
    have hval : ∀ t, modelHeight τ s (rayPoint 1 (u, t)) = H (t • u) + ε := fun t => by
      simp [H, rayPoint_eq_planePoint 1 hu]
    have hle : H (y • u) ≤ H (x • u) := by
      have := modelHeight_anti (κ := 1) hτ hs hu0 hx hxy.le hy.le (by rw [hval]; linarith)
      rw [hval, hval] at this
      linarith
    have hσ := hanti hle
    rw [hfdef, hfdef, hn x hx, hn y (hx.trans hxy.le)]
    set σx := levelStep e a (H (x • u))
    set σy := levelStep e a (H (y • u))
    have hd : σx * (1 + e - H (y • u) - y) ≤ σy * (1 + e - H (y • u) - y) := by
      rcases le_or_gt (e + a) (H (y • u)) with h | h
      · simp [σx, σy, hstep0 _ h, hstep0 _ (h.trans hle)]
      · refine mul_le_mul_of_nonneg_right hσ ?_
        have := hgap _ (by rw [hn y (hx.trans hxy.le)]; exact hy) hhy
        rw [hn y (hx.trans hxy.le)] at this
        linarith
    rcases lt_or_ge σx 1 with h1 | h1
    · nlinarith [hs0 (H (x • u))]
    · have hx1 : σx = 1 := le_antisymm (hs1 _) h1
      have hxlt : H (x • u) < e + a := by
        by_contra hc
        simp [σx, hstep0 _ (not_lt.1 hc)] at hx1
      have hlt := modelHeight_strictAnti (κ := 1) hτ hs hu0 hx hxy hy.le
        (by rw [hval]; linarith) (by rw [hval]; linarith)
      rw [hval, hval] at hlt
      rw [hx1] at hd ⊢
      linarith
  refine ⟨R, fun ζ hζ ξ hξ hR => ?_, fun ζ hζ hh => ⟨?_, ?_⟩, fun ζ hζ hh hlt => ?_⟩
  · have hn : f ζ = f ξ := by rw [← hRn ζ hζ.1 hζ.2, ← hRn ξ hξ.1 hξ.2, hR]
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · have : R ξ = 0 := by rw [← hR]; simp [R]
      have h1 : ‖R ξ‖ = 0 := by rw [this, norm_zero]
      rw [hRn ξ hξ.1 hξ.2] at h1
      exact (norm_eq_zero.1 (le_antisymm ((hf0 ξ hξ.1 hξ.2).1.trans h1.le) (norm_nonneg ξ))).symm
    have hξ0 : ξ ≠ 0 := fun h => by
      have h1 : ‖R ζ‖ = 0 := by rw [hR, h]; simp [R]
      rw [hRn ζ hζ.1 hζ.2] at h1
      exact hζ0 (norm_eq_zero.1 (le_antisymm ((hf0 ζ hζ.1 hζ.2).1.trans h1.le) (norm_nonneg ζ)))
    have hp := norm_pos_iff.2 hζ0
    have hq := norm_pos_iff.2 hξ0
    have hfp : 0 < f ξ := hq.trans_le (hf0 ξ hξ.1 hξ.2).1
    set u := ‖ζ‖⁻¹ • ζ
    have hu : u = ‖ξ‖⁻¹ • ξ := by
      have := congrArg (fun z : ℂ => (f ξ)⁻¹ • z) hR
      simp only [R, hn, smul_smul] at this
      rw [← mul_div_assoc, ← mul_div_assoc, inv_mul_cancel₀ hfp.ne', one_div, one_div] at this
      exact this
    have hu1 : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
    have e1 : ‖ζ‖ • u = ζ := by rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    have e2 : ‖ξ‖ • u = ξ := by rw [hu, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
    rcases lt_trichotomy ‖ζ‖ ‖ξ‖ with h | h | h
    · have := hmono u hu1 _ _ hp.le h hξ.1 (by rw [e1]; exact hζ.2) (by rw [e2]; exact hξ.2)
      rw [e1, e2, hn] at this
      exact absurd this (lt_irrefl _)
    · rw [← e1, ← e2, h]
    · have := hmono u hu1 _ _ hq.le h hζ.1 (by rw [e2]; exact hξ.2) (by rw [e1]; exact hζ.2)
      rw [e1, e2, hn] at this
      exact absurd this (lt_irrefl _)
  · rw [hRn ζ hζ hh]; exact (hf0 ζ hζ hh).2
  · rcases eq_or_ne ζ 0 with rfl | h0
    · have hev : R =ᶠ[𝓝 0] id := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt
          (continuousAt_const (y := min (s / 4) (1 / 4))) (by simp [hs])] with y hy'
        have hy : ‖y‖ < s / 4 := hy'.trans_le (min_le_left _ _)
        have hy2 : ‖y‖ < 1 / 4 := hy'.trans_le (min_le_right _ _)
        rcases eq_or_ne y 0 with rfl | hy0
        · simp [R]
        have h1 : H y = 1 - ε := by
          simp only [H, modelHeight]
          rw [circleHeight_eq_one hτ (by
              rw [norm_tubeVec_planePoint]; exact le_abs.2 (.inr (by linarith))),
            chordHeight_eq_one hs (by
              simp [planePoint]; linarith [(le_abs_self y.im).trans (Complex.abs_im_le_norm y)]),
            one_mul]
        simp [R, hfdef, hstep0 _ (show e + a ≤ H y by rw [h1]; linarith), hy0]
      exact ⟨contDiffAt_id.congr_of_eventuallyEq hev,
        by rw [hev.fderiv_eq, fderiv_id]; exact injective_id⟩
    have hn := norm_pos_iff.2 h0
    have hnd : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) ζ := contDiffAt_norm ℝ h0
    have hfC : ContDiffAt ℝ ∞ (fun y => f y / ‖y‖) ζ :=
      (hnd.add ((hstep.contDiffAt.comp ζ hH.contDiffAt).mul
        ((contDiffAt_const.sub hH.contDiffAt).sub hnd))).div hnd hn.ne'
    have hRC : ContDiffAt ℝ ∞ R ζ := hfC.smul contDiffAt_id
    refine ⟨hRC, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    have hRd := ((hfC.differentiableAt (by simp)).hasFDerivAt.fun_smul (hasFDerivAt_id ζ))
    rw [show fderiv ℝ R ζ = _ from hRd.fderiv] at hv
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, id_eq] at hv
    set F := f ζ / ‖ζ‖
    have hF : 0 < F := div_pos (hn.trans_le (hf0 ζ hζ hh).1) hn
    set u := ‖ζ‖⁻¹ • ζ
    have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hζu : ζ = ‖ζ‖ • u := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, v = c • u := by
      refine ⟨-(fderiv ℝ (fun y => f y / ‖y‖) ζ v / F) * ‖ζ‖, ?_⟩
      rw [mul_smul, ← hζu]
      refine smul_right_injective ℂ hF.ne' ?_
      show F • v = F • _
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ hF.ne', neg_smul]
      exact eq_neg_of_add_eq_zero_left hv
    -- the derivative along the ray
    have hd : ∃ d > (0 : ℝ), HasDerivAt (fun x : ℝ => R (x • u)) (d • u) ‖ζ‖ := by
      have hHd : HasDerivAt (fun x : ℝ => H (x • u)) (fderiv ℝ H ζ u) ‖ζ‖ :=
        (hH.differentiable (by simp) ζ).hasFDerivAt.comp_hasDerivAt_of_eq _
          (by simpa using (hasDerivAt_id ‖ζ‖).smul_const u) hζu
      set d₀ := fderiv ℝ H ζ u
      set σ' := deriv (levelStep e a) (H ζ)
      have hσd : HasDerivAt (levelStep e a) σ' (H ζ) :=
        (hstep.differentiable (by simp) _).hasDerivAt
      have hσ' : σ' ≤ 0 := hanti.deriv_nonpos
      have hfd := (hasDerivAt_id ‖ζ‖).fun_add ((hσd.comp_of_eq ‖ζ‖ hHd (by rw [← hζu])).fun_mul
        ((hHd.const_sub (1 + e)).fun_sub (hasDerivAt_id ‖ζ‖)))
      simp only [comp_apply, id_eq, ← hζu] at hfd
      refine ⟨_, ?_, ((hfd.smul_const u)).congr_of_eventuallyEq ?_⟩
      · rcases le_or_gt (e + a) (H ζ) with h | h
        · have hσ0 : σ' = 0 := by
            rcases h.eq_or_lt with h' | h'
            · have : IsLocalMin (levelStep e a) (H ζ) :=
                Eventually.of_forall fun x => by rw [hstep0 _ h]; exact hs0 x
              exact this.deriv_eq_zero
            · have hev : levelStep e a =ᶠ[𝓝 (H ζ)] fun _ => (0 : ℝ) :=
                eventually_of_mem (Ioi_mem_nhds h') fun x hx => hstep0 x (le_of_lt hx)
              simp only [σ', hev.deriv_eq, deriv_const]
          simp [hσ0, hstep0 _ h]
        · obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_neg (κ := 1) hτ hs
            (norm_pos_iff.1 (by rw [hu]; exact one_pos) : u ≠ 0) hn hζ
            (by rw [rayPoint_eq_planePoint 1 hu, ← hζu]; linarith)
            (by rw [rayPoint_eq_planePoint 1 hu, ← hζu]; simp only [H] at h; linarith)
          have hd0 : d₀ = d := by
            refine hHd.unique ((hder.sub_const ε).congr_of_eventuallyEq ?_)
            exact Eventually.of_forall fun x => by
              show H (x • u) = modelHeight τ s (rayPoint 1 (u, x)) - ε
              rw [rayPoint_eq_planePoint 1 hu]
          have hg1 := hgap ζ hζ hh
          have h2 : 0 ≤ σ' * d₀ * (1 + e - H ζ - ‖ζ‖) :=
            mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hσ' (hd0 ▸ hd.le)) (by linarith)
          rw [hd0] at h2 ⊢
          rcases (hs1 (H ζ)).lt_or_eq with h3 | h3
          · nlinarith [hs0 (H ζ)]
          · nlinarith
      · filter_upwards [lt_mem_nhds hn] with x hx
        have hnx : ‖x • u‖ = x := by rw [norm_smul, Real.norm_of_nonneg hx.le, hu, mul_one]
        simp only [R, hfdef, hnx, smul_smul]
        rw [div_mul_cancel₀ _ hx.ne']
    obtain ⟨d, hd, hdd⟩ := hd
    have h2 := hRd.comp_hasDerivAt_of_eq ‖ζ‖
      (by simpa using (hasDerivAt_id ‖ζ‖).smul_const u :
        HasDerivAt (fun x : ℝ => x • u) u ‖ζ‖) hζu
    have h3 := h2.unique hdd
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, id_eq] at h3
    rw [hc, map_smul, smul_assoc, ← smul_comm c, ← smul_add, h3, smul_smul] at hv
    rw [hc]
    rcases smul_eq_zero.1 hv with h | h
    · rw [(mul_eq_zero.1 h).resolve_right hd.ne', zero_smul]
    · rw [h, smul_zero]
  · have h1 : levelStep e a (H ζ) = 1 := hstep1 _ hlt.le
    show (f ζ / ‖ζ‖) • ζ = _
    rw [hfdef, h1]
    congr 2
    simp only [H]
    ring

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The singular disc whose rim is the level. -/
private theorem exists_levelRimDisc {g : OpenPartialHomeomorph E3 M} (hτ0 : 0 < τ)
    (hτ : τ < 1 / 8) (hs0 : 0 < s) (hsub : chordDomain τ ⊆ g.source)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source) {ε : ℝ} (κ : ℝ) (hε : 0 < ε)
    (hε8 : ε < 1 / 16) {T : OpenPartialHomeomorph (ℂ × ℝ) E3}
    (hTsrc : T.source = {q | ‖q.1‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ |q.2| < ε / 2})
    (hTroot : ∀ u : ℂ, ‖u‖ = 1 → ∀ l, |l| < ε / 2 → ∃ r, innerRadius τ s u < r ∧ r < 1 ∧
        T (u, l) = planePoint (r • u) ∧ modelHeight τ s (planePoint (r • u)) = ε + l ∧
        ∀ x, 0 ≤ x → x < 1 → modelHeight τ s (planePoint (x • u)) = ε + l → x = r)
    {h : M → ℝ} (hhg : ∀ p ∈ chordDomain τ, h (g p) = modelHeight τ s p - ε) {F : ℂ → M}
    (hF : ContinuousOn F (closedBall 0 1)) (hFm : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < h (F w))
    (hF1 : ∀ w : ℂ, ‖w‖ = 1 → F w = g (planePoint (innerRadius τ s w • w))) :
    ∃ F' : ℂ → M, ContinuousOn F' (closedBall 0 1) ∧ (∀ z, ‖z‖ < 1 → 0 < h (F' z)) ∧
      ∀ z, ‖z‖ = 1 → F' z = g (T (z, 0)) := by
  classical
  have hτ1 : τ < 1 := by linarith
  set rt : ℂ → ℝ := fun u => √((T (u, 0)) 0 ^ 2 + (T (u, 0)) 1 ^ 2)
  have hroot : ∀ u : ℂ, ‖u‖ = 1 → innerRadius τ s u < rt u ∧ rt u < 1 ∧
      T (u, 0) = planePoint (rt u • u) ∧ modelHeight τ s (planePoint (rt u • u)) = ε := by
    intro u hu
    obtain ⟨r, h1, h2, h3, h4, -⟩ := hTroot u hu 0 (by simpa using half_pos hε)
    have : rt u = r := by
      simp only [rt, h3]
      rw [show planePoint (r • u) 0 ^ 2 + planePoint (r • u) 1 ^ 2 = r ^ 2 by
        have : r ^ 2 * ‖u‖ ^ 2 = r ^ 2 := by rw [hu]; ring
        rw [← this, Complex.sq_norm, Complex.normSq_apply]
        simp [planePoint]; ring]
      exact Real.sqrt_sq ((innerRadius_pos hτ1 hs0 u).trans h1).le
    rw [this]
    exact ⟨h1, h2, h3, by simpa using h4⟩
  set rad : ℂ → ℝ := fun z =>
    (2 - 2 * ‖z‖) * innerRadius τ s (‖z‖⁻¹ • z) + (2 * ‖z‖ - 1) * rt (‖z‖⁻¹ • z)
  set band : ℂ → M := fun z => g (planePoint (rad z • (‖z‖⁻¹ • z)))
  set F' : ℂ → M := fun z => if ‖z‖ ≤ 1 / 2 then F ((2 : ℝ) • z) else band z
  have hunit : ∀ z : ℂ, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hrad : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      innerRadius τ s (‖z‖⁻¹ • z) ≤ rad z ∧ rad z ≤ rt (‖z‖⁻¹ • z) ∧
        (‖z‖ < 1 → rad z < rt (‖z‖⁻¹ • z)) := fun z h1 h2 => by
    have := (hroot _ (hunit z (norm_pos_iff.1 (by linarith)))).1
    simp only [rad]
    exact ⟨by nlinarith, by nlinarith, fun h3 => by nlinarith⟩
  have hmem : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      planePoint (rad z • (‖z‖⁻¹ • z)) ∈ chordDomain τ := fun z h1 h2 => by
    have hu := hunit z (norm_pos_iff.1 (by linarith))
    obtain ⟨ha, hb, -⟩ := hrad z h1 h2
    rw [← rayPoint_eq_planePoint κ hu]
    refine rayPoint_mem_chordDomain hτ0 hs0 (norm_pos_iff.1 (by rw [hu]; exact one_pos))
      (by rw [hu]; simpa using half_pos hτ0) (by rw [hu, inv_one, one_smul]; exact ha)
      ((innerRadius_pos hτ1 hs0 _).trans_le ha) ?_ hτ1
    linarith [(hroot _ hu).2.1]
  refine ⟨F', ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hA : IsClosed {z : ℂ | ‖z‖ ≤ 1 / 2} := isClosed_le continuous_norm continuous_const
    have hB : IsClosed {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hdir : ContinuousOn (fun z : ℂ => ‖z‖⁻¹ • z) {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (continuous_norm.continuousOn.inv₀ fun z hz => by linarith [hz.1]).smul continuousOn_id
    have hrt : ContinuousOn (fun z : ℂ => rt (‖z‖⁻¹ • z)) {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      have hT0 : ContinuousOn (fun z : ℂ => T (‖z‖⁻¹ • z, 0))
          {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
        refine T.continuousOn.comp (hdir.prodMk continuousOn_const) fun z hz => ?_
        rw [hTsrc]
        refine ⟨?_, by simpa using half_pos hε⟩
        rw [hunit z (norm_pos_iff.1 (by linarith [hz.1]))]
        norm_num
      exact Real.continuous_sqrt.comp_continuousOn
        ((((PiLp.continuous_apply 2 _ 0).comp_continuousOn hT0).pow 2).add
          (((PiLp.continuous_apply 2 _ 1).comp_continuousOn hT0).pow 2))
    have hband : ContinuousOn band {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      hg.continuousOn.comp (contDiff_planePoint.continuous.comp_continuousOn
        ((((continuousOn_const.sub (continuousOn_const.mul continuous_norm.continuousOn)).mul
          ((continuous_innerRadius hs0).comp_continuousOn hdir)).add
          (((continuousOn_const.mul continuous_norm.continuousOn).sub continuousOn_const).mul
            hrt)).smul hdir))
        fun z hz => hsub (hmem z hz.1 hz.2)
    refine ((ContinuousOn.union_of_isClosed ?_ ?_ hA hB)).mono fun z hz => ?_
    · refine ((hF.comp (continuous_const_smul (2 : ℝ)).continuousOn fun z hz => ?_)).congr
        fun z hz => if_pos hz
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
      linarith [show ‖z‖ ≤ 1 / 2 from hz]
    · refine hband.congr fun z hz => ?_
      by_cases h12 : ‖z‖ ≤ 1 / 2
      · have he : ‖z‖ = 1 / 2 := le_antisymm h12 hz.1
        simp only [F', if_pos h12]
        rw [hF1 _ (by rw [norm_smul, Real.norm_two, he]; norm_num)]
        have h2z : (2 : ℝ) • z = ‖z‖⁻¹ • z := by rw [he]; norm_num
        simp only [band, rad, h2z, he]
        norm_num
      · simp only [F', if_neg h12]
    · have hz' := mem_closedBall_zero_iff.1 hz
      rcases le_total ‖z‖ (1 / 2) with h | h
      exacts [.inl h, .inr ⟨h, hz'⟩]
  · by_cases h12 : ‖z‖ ≤ 1 / 2
    · simp only [F', if_pos h12]
      exact hFm _ (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]; linarith)
    · simp only [F', if_neg h12]
      push Not at h12
      have hu := hunit z (norm_pos_iff.1 (by linarith))
      obtain ⟨ha, -, hb⟩ := hrad z h12.le hz.le
      show 0 < h (g _)
      rw [hhg _ (hmem z h12.le hz.le)]
      obtain ⟨hr1, hr2, -, hr4⟩ := hroot _ hu
      have := modelHeight_strictAnti (κ := κ) hτ0 hs0
        (norm_pos_iff.1 (by rw [hu]; exact one_pos)) ((innerRadius_pos hτ1 hs0 _).le.trans ha)
        (hb hz) hr2.le (by rw [rayPoint_eq_planePoint κ hu, hr4]; exact hε)
        (by rw [rayPoint_eq_planePoint κ hu, hr4]; linarith)
      rw [rayPoint_eq_planePoint κ hu, rayPoint_eq_planePoint κ hu, hr4] at this
      linarith
  · obtain ⟨-, -, h3, -⟩ := hroot z hz
    simp only [F', if_neg (show ¬ ‖z‖ ≤ 1 / 2 by rw [hz]; norm_num), band, rad, hz, inv_one,
      one_smul, h3]
    norm_num

/-- **A smooth disc bounded by a circle cut by a chord.** -/
theorem exists_disc_chordRim {g : OpenPartialHomeomorph E3 M} (hτ0 : 0 < τ) (hτ : τ < 1 / 8)
    (hs0 : 0 < s) (hs : s ≤ 1 / 4) (hsub : chordDomain τ ⊆ g.source)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source)
    (hg' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target) {D : M → ℝ}
    (hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D)
    (hDg : ∀ p ∈ chordDomain τ, D (g p) = chordHeight s (p 1))
    (hDreg : ∀ x, 0 < D x → D x < 1 / 2 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) D x ≠ 0) {F : ℂ → M}
    (hF : ContinuousOn F (closedBall 0 1))
    (hF0 : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < D (F w) ∧
      ∀ z : ℂ, ‖z‖ = 1 → F w ≠ g (planePoint z))
    (hF1 : ∀ w : ℂ, ‖w‖ = 1 → F w = g (planePoint (innerRadius τ s w • w))) :
    ∃ (μ : ℝ) (Ψ : ℂ → M), 0 < μ ∧ μ < τ / 2 ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ Ψ (ball 0 (1 + μ)) ∧ InjOn Ψ (ball 0 (1 + μ)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + μ), Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Ψ z)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + μ), 1 - μ < ‖z‖ ∨ s - μ < z.im →
        planePoint z ∈ chordDomain τ ∧ Ψ z = g (planePoint z)) ∧
      ∀ z ∈ ball (0 : ℂ) (1 + μ), 0 < D (Ψ z) ↔ z.im < s := by
  classical
  have hτ1 : τ < 1 := by linarith
  obtain ⟨Φ₁, hΦ₁, hΦ₁0, hΦ₁g, hΦ₁z, hΦ₁out⟩ := exists_circleFunction hτ0 hτ hsub hg hg'
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) (((hΦ₁.mul hD).continuous.comp_continuousOn hF))
  set m := Φ₁ (F w₀) * D (F w₀)
  have hm : 0 < m := mul_pos ((hΦ₁0 _).lt_of_ne' fun h0 => by
    obtain ⟨z, hz, hzx⟩ := hΦ₁z _ h0
    exact (hF0 w₀ hw₀).2 z hz hzx.symm) (hF0 w₀ hw₀).1
  set ε := min (1 / 32) (m / 4)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε8 : ε < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
  have hεm : ε < m := (min_le_right _ _).trans_lt (by linarith)
  set κ := τ / 2 * (ε / 2)
  have hκ : 0 < κ := by positivity
  have hκτ : κ < τ / 2 := mul_lt_of_lt_one_right (by linarith) (by linarith)
  have hκε : κ ^ 2 / (τ / 2) ^ 2 < ε / 2 := by
    rw [show κ ^ 2 / (τ / 2) ^ 2 = (ε / 2) ^ 2 by simp only [κ]; field_simp]
    nlinarith
  obtain ⟨T, hTsrc, hT, hT', hTtgt, hTval, hTroot⟩ :=
    exists_levelCollar hτ0 hτ1 hs0 hε (by linarith) hκ hκτ hκε
  set h : M → ℝ := fun x => Φ₁ x * D x - ε
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := (hΦ₁.mul hD).sub contMDiff_const
  have hhg : ∀ p ∈ chordDomain τ, h (g p) = modelHeight τ s p - ε := fun p hp => by
    simp only [h, hΦ₁g p hp, hDg p hp, modelHeight]
  have hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx hzero => by
    have hxe : Φ₁ x * D x = ε := by simp only [h] at hx; linarith
    by_cases hp : ∃ p, ‖tubeVec p‖ < τ ∧ g p = x
    · obtain ⟨p, hp, rfl⟩ := hp
      have hpd : p ∈ chordDomain τ := .inl hp
      have hval : modelHeight τ s p = ε := by
        rw [← hxe, hΦ₁g p hpd, hDg p hpd]; rfl
      refine fderiv_modelHeight_ne_zero hτ0 hτ hs0 hs hp (by linarith) (by linarith) ?_
      have hev : (fun q => modelHeight τ s q - ε) =ᶠ[𝓝 p] h ∘ g := by
        filter_upwards [(isOpen_lt continuous_tubeVec.norm continuous_const).mem_nhds hp]
          with q hq
        exact (hhg q (.inl hq)).symm
      have h1 := mfderiv_comp p (hh.contMDiffAt.mdifferentiableAt (by simp))
        ((hg.contMDiffAt (g.open_source.mem_nhds (hsub hpd))).mdifferentiableAt (by simp))
      rw [← hev.mfderiv_eq, hzero, mfderiv_eq_fderiv, fderiv_sub_const] at h1
      exact h1.trans (ContinuousLinearMap.zero_comp _)
    · have hev := hΦ₁out x hp
      rw [hev.self_of_nhds, one_mul] at hxe
      refine hDreg x (by linarith) (by linarith) ?_
      have hev' : h =ᶠ[𝓝 x] fun y => D y - ε := hev.mono fun y hy => by simp [h, hy]
      rw [hev'.mfderiv_eq] at hzero
      have hDd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) D x := hD.contMDiffAt.mdifferentiableAt (by simp)
      rw [show (fun y => D y - ε) = D - fun _ => ε from rfl,
        mfderiv_sub hDd mdifferentiableAt_const, mfderiv_const] at hzero
      exact (sub_zero _).symm.trans hzero
  set β := T.trans g
  have hβsrc : β.source = {p | ‖p.1‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ |p.2| < ε / 2} := by
    rw [OpenPartialHomeomorph.trans_source, inter_eq_left.2
      (show T.source ⊆ T ⁻¹' g.source from fun q hq => hsub (hTtgt (T.map_source hq))), hTsrc]
  have hβh : ∀ q ∈ β.source, h (β q) = q.2 := fun q hq => by
    show h (g (T q)) = _
    rw [hhg _ (hTtgt (T.map_source hq.1)), hTval q hq.1]
    ring
  have hβ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ β β.source := fun q hq =>
    ((hg.contMDiffAt (g.open_source.mem_nhds hq.2)).comp q
      (hT.contDiffAt (T.open_source.mem_nhds hq.1)).contMDiffAt).contMDiffWithinAt
  have hβ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ β.symm β.target := fun x hx =>
    ((hT'.contDiffAt (T.open_target.mem_nhds hx.2)).contMDiffAt.comp x
      (hg'.contMDiffAt (g.open_target.mem_nhds hx.1))).contMDiffWithinAt
  have hFm : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < h (F w) := fun w hw => by
    have := isMinOn_iff.1 hmin w hw
    simp only [comp_apply, Pi.mul_apply] at this
    simp only [h]
    linarith
  obtain ⟨F', hF'c, hF'0, hF'1⟩ := exists_levelRimDisc hτ0 hτ hs0 hsub hg κ hε hε8 hTsrc
    hTroot hhg hF hFm hF1
  obtain ⟨e, ρ, Φ, he, heε, hρ, -, hΦ, hΦi, hΦd, hΦrim, hΦpos⟩ :=
    exists_disc_radialRim hh hreg (r := 1 / 2) (R := 3 / 2) (k := 1) (δ := ε / 2) (by norm_num)
      (by norm_num) (by norm_num) one_pos (half_pos hε) hβsrc hβh hβ hβ' hF'c hF'0 hF'1
  set a := min (min ρ e) (min (ε / 2 - e) (τ / 2 * ε))
  have ha : 0 < a := lt_min (lt_min hρ he) (lt_min (by linarith) (by positivity))
  have haρ : a ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hae : a ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have haε : a ≤ ε / 2 - e := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨R, hRinj, hRloc, hRrim⟩ :=
    levelMotion_spec hτ0 hτ hs0 hε hε8 heε ha hae ((min_le_right _ _).trans (min_le_right _ _))
  set H : ℂ → ℝ := fun ζ => modelHeight τ s (planePoint ζ) - ε
  have hHc : Continuous H :=
    ((contDiff_modelHeight_plane hτ0 hτ1).sub contDiff_const).continuous
  set Ψ : ℂ → M := fun ζ => if ‖ζ‖ < 1 ∧ e < H ζ then Φ (R ζ) else g (planePoint ζ)
  set μ := min (τ / 4) (min (τ / 2 * e) (s * e / 8))
  have hμ : 0 < μ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hμτ : μ ≤ τ / 4 := min_le_left _ _
  have hμe : μ ≤ τ / 2 * e := (min_le_right _ _).trans (min_le_left _ _)
  have hμs : μ ≤ s * e / 8 := (min_le_right _ _).trans (min_le_right _ _)
  -- near the circle the height is small
  have hnear : ∀ z : ℂ, |‖z‖ - 1| ≤ μ → H z ≤ 0 := fun z hz => by
    have h2 : circleHeight τ (planePoint z) ≤ ε := by
      refine circleHeight_le ?_ (by linarith)
      rw [norm_tubeVec_planePoint, sq_abs, div_le_iff₀ (by positivity)]
      have hz' := abs_le.1 hz
      nlinarith [sq_nonneg (τ / 2), mul_pos hε (show (0 : ℝ) < (τ / 2) ^ 2 by positivity)]
    simp only [H]
    linarith [(modelHeight_le (s := s) (planePoint z)).trans h2]
  -- the plane outside the region
  have hdom : ∀ z : ℂ, ‖z‖ < 1 + μ → ¬ (‖z‖ < 1 ∧ e < H z) → planePoint z ∈ chordDomain τ := by
    intro z hz hn
    rcases le_or_gt 1 ‖z‖ with h1 | h1
    · left
      show ‖tubeVec (planePoint z)‖ < τ
      rw [norm_tubeVec_planePoint, abs_lt]
      constructor <;> linarith
    · have hle : H z ≤ e := not_lt.1 fun h2 => hn ⟨h1, h2⟩
      have hz0 : z ≠ 0 := fun h0 => by
        subst h0
        simp only [H, modelHeight] at hle
        rw [circleHeight_eq_one hτ0 (by rw [norm_tubeVec_planePoint]; norm_num; linarith),
          chordHeight_eq_one hs0 (by simp [planePoint]; linarith), one_mul] at hle
        linarith
      have hn0 := norm_pos_iff.2 hz0
      have hu : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
      have hu0 := norm_pos_iff.1 (hu.symm ▸ one_pos : (0 : ℝ) < ‖‖z‖⁻¹ • z‖)
      have hzu : planePoint z = rayPoint κ (‖z‖⁻¹ • z, ‖z‖) := by
        rw [rayPoint_eq_planePoint κ hu, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      rw [hzu]
      refine rayPoint_mem_chordDomain hτ0 hs0 hu0 (by rw [hu]; simpa using half_pos hτ0) ?_ hn0
        (by linarith) hτ1
      by_contra hlt
      have := modelHeight_eq_one (κ := κ) hτ0 hs0 hu0 hn0.le (not_le.1 hlt).le
      simp only [H, hzu, this] at hle
      linarith
  -- agreement about the level
  have hagree : ∀ z : ℂ, ‖z‖ < 1 + μ → H z < e + a / 2 → Ψ z = g (planePoint z) :=
      fun z hz hlt => by
    by_cases hc : ‖z‖ < 1 ∧ e < H z
    · simp only [Ψ, if_pos hc]
      have hz0 : z ≠ 0 := fun h0 => by
        subst h0
        simp only [H, modelHeight] at hlt
        rw [circleHeight_eq_one hτ0 (by rw [norm_tubeVec_planePoint]; norm_num; linarith),
          chordHeight_eq_one hs0 (by simp [planePoint]; linarith), one_mul] at hlt
        linarith
      have hn0 := norm_pos_iff.2 hz0
      set f := 1 + e - H z
      have hf0 : 0 < f := by simp only [f]; linarith
      have hR : R z = (f / ‖z‖) • z := hRrim z hc.1 hc.2 hlt
      have hRn : ‖R z‖ = f := by
        rw [hR, norm_smul, Real.norm_of_nonneg (div_nonneg hf0.le hn0.le),
          div_mul_cancel₀ _ hn0.ne']
      have hu : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
      rw [hΦrim _ (by rw [hRn, abs_lt]; simp only [f]; constructor <;> linarith [hc.2]), hRn,
        show f⁻¹ • R z = ‖z‖⁻¹ • z by
          rw [hR, smul_smul, ← mul_div_assoc, inv_mul_cancel₀ hf0.ne', one_div],
        show e + 1 * (1 - f) = H z by simp only [f]; ring]
      obtain ⟨r, -, -, hr3, -, huniq⟩ := hTroot _ hu (H z)
        (abs_lt.2 ⟨by linarith [hc.2], by linarith⟩)
      show g (T _) = _
      rw [hr3, ← huniq ‖z‖ hn0.le hc.1 (by
        rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]; simp [H]), smul_smul,
        mul_inv_cancel₀ hn0.ne', one_smul]
    · simp only [Ψ, if_neg hc]
  have hout : ∀ z : ℂ, ‖z‖ < 1 + μ → ¬ (‖z‖ < 1 ∧ e < H z) → H z ≤ e := fun z hz hn => by
    rcases le_or_gt 1 ‖z‖ with h1 | h1
    · linarith [hnear z (abs_le.2 ⟨by linarith, by linarith⟩)]
    · exact not_lt.1 fun h2 => hn ⟨h1, h2⟩
  have hflat : ∀ z : ℂ, ‖z‖ < 1 + μ → 1 - μ < ‖z‖ ∨ s - μ < z.im → ¬ (‖z‖ < 1 ∧ e < H z) := by
    rintro z hz (h1 | h1) ⟨h2, h3⟩
    · linarith [hnear z (abs_le.2 ⟨by linarith, by linarith⟩)]
    · have hle : modelHeight τ s (planePoint z) ≤ e := by
        have hc : chordHeight s ((planePoint z) 1) ≤ e := by
          refine le_trans (saturate_monotone ?_) (saturate_of_le (show e ≤ 1 / 2 by linarith)).le
          rw [div_le_iff₀ hs0]
          simp [planePoint]
          nlinarith
        have h4 := circleHeight_nonneg τ (planePoint z)
        have h5 : circleHeight τ (planePoint z) ≤ 1 := saturate_le_one _
        simp only [modelHeight]
        nlinarith
      simp only [H] at h3
      linarith
  have hlocal : ∀ z ∈ ball (0 : ℂ) (1 + μ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ Ψ z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Ψ z) := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    by_cases hc : ‖z‖ < 1 ∧ e < H z
    · obtain ⟨hR1, hR2, hR3⟩ := hRloc z hc.1 hc.2
      have hmem : R z ∈ ball (0 : ℂ) (1 + ρ) := mem_ball_zero_iff.2 (by linarith)
      have hev : Ψ =ᶠ[𝓝 z] Φ ∘ R := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hc.1,
          continuousAt_const.eventually_lt hHc.continuousAt hc.2] with y hy1 hy2
        exact if_pos ⟨hy1, hy2⟩
      have hΦat := hΦ.contMDiffAt (isOpen_ball.mem_nhds hmem)
      refine ⟨(hΦat.comp z hR2.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp z (hΦat.mdifferentiableAt (by simp))
        (hR2.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      intro v w hvw
      exact hR3 (hΦd _ hmem hvw)
    · have hlt : H z < e + a / 2 := (hout z hz' hc).trans_lt (by linarith)
      have hev : Ψ =ᶠ[𝓝 z] fun y => g (planePoint y) := by
        filter_upwards [hHc.continuousAt.eventually_lt continuousAt_const hlt,
          isOpen_ball.mem_nhds hz] with y hy1 hy2
        exact hagree y (mem_ball_zero_iff.1 hy2) hy1
      have hsrc := hsub (hdom z hz' hc)
      have hsm : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y => g (planePoint y)) z :=
        (hg.contMDiffAt (g.open_source.mem_nhds hsrc)).comp z
          contDiff_planePoint.contMDiff.contMDiffAt
      refine ⟨hsm.congr_of_eventuallyEq hev, ?_⟩
      set L : M → ℂ := fun x => ⟨(g.symm x) 0, (g.symm x) 1⟩
      have hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (g (planePoint z)) := by
        have h2 : ContDiff ℝ ∞ fun q : E3 => (⟨q 0, q 1⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.contDiff.comp
            ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.prodMk
              (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff)
        exact h2.contMDiff.contMDiffAt.comp _
          (hg'.contMDiffAt (g.open_target.mem_nhds (g.map_source hsrc)))
      rw [hev.mfderiv_eq]
      have h1 := mfderiv_comp z (hL.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
      have hid : L ∘ (fun y => g (planePoint y)) =ᶠ[𝓝 z] id := by
        filter_upwards [contDiff_planePoint.continuous.continuousAt.preimage_mem_nhds
          (g.open_source.mem_nhds hsrc)] with y hy
        show L (g (planePoint y)) = y
        simp only [L, g.left_inv hy]
        apply Complex.ext <;> simp [planePoint]
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      exact Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) L (g (planePoint z)))
        (fun v w hvw => (DFunLike.congr_fun h1 v).trans
          (hvw.trans (DFunLike.congr_fun h1 w).symm))
  have hΦh : ∀ z : ℂ, ‖z‖ < 1 → e < H z → e < h (Φ (R z)) := fun z h1 h2 =>
    hΦpos _ (hRloc z h1 h2).1
  refine ⟨μ, Ψ, hμ, by linarith, fun z hz => (hlocal z hz).1.contMDiffWithinAt,
    fun x hx y hy hxy => ?_, fun z hz => (hlocal z hz).2, fun z hz hcase => ?_, fun z hz => ?_⟩
  · have hx' := mem_ball_zero_iff.1 hx
    have hy' := mem_ball_zero_iff.1 hy
    by_cases hxc : ‖x‖ < 1 ∧ e < H x <;> by_cases hyc : ‖y‖ < 1 ∧ e < H y
    · simp only [Ψ, if_pos hxc, if_pos hyc] at hxy
      exact hRinj hxc hyc (hΦi (mem_ball_zero_iff.2 (by linarith [(hRloc x hxc.1 hxc.2).1]))
        (mem_ball_zero_iff.2 (by linarith [(hRloc y hyc.1 hyc.2).1])) hxy)
    · simp only [Ψ, if_pos hxc, if_neg hyc] at hxy
      have := hΦh x hxc.1 hxc.2
      rw [hxy, hhg _ (hdom y hy' hyc)] at this
      exact absurd (hout y hy' hyc) (not_le.2 this)
    · simp only [Ψ, if_neg hxc, if_pos hyc] at hxy
      have := hΦh y hyc.1 hyc.2
      rw [← hxy, hhg _ (hdom x hx' hxc)] at this
      exact absurd (hout x hx' hxc) (not_le.2 this)
    · simp only [Ψ, if_neg hxc, if_neg hyc] at hxy
      have h1 := g.injOn (hsub (hdom x hx' hxc)) (hsub (hdom y hy' hyc)) hxy
      exact Complex.ext (by simpa [planePoint] using congrArg (fun q : E3 => q 0) h1)
        (by simpa [planePoint] using congrArg (fun q : E3 => q 1) h1)
  · have hn := hflat z (mem_ball_zero_iff.1 hz) hcase
    exact ⟨hdom z (mem_ball_zero_iff.1 hz) hn, if_neg hn⟩
  · by_cases hc : ‖z‖ < 1 ∧ e < H z
    · simp only [Ψ, if_pos hc]
      refine iff_of_true ?_ ?_
      · have h1 := hΦh z hc.1 hc.2
        simp only [h] at h1
        exact pos_of_mul_pos_right (by linarith) (hΦ₁0 _)
      · have h1 : 0 < modelHeight τ s (planePoint z) := by
          have := hc.2; simp only [H] at this; linarith
        simpa [planePoint] using ((modelHeight_pos_iff hs0).1 h1).2
    · simp only [Ψ, if_neg hc]
      rw [hDg _ (hdom z (mem_ball_zero_iff.1 hz) hc), chordHeight_pos_iff hs0]
      simp [planePoint]

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
