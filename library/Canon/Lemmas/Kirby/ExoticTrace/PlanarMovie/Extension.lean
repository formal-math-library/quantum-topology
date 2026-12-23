/-
The height of a planar surface continued to the periodic strip.
-/
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Parameters
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Canon.Lemmas.Knot.Concordance.SlabMap

/-!
# The strip height of a planar surface

Strip cuts of a planar surface turn its height into a height function of the periodic strip which
is the height over the part of the surface with heights between `t₀` and `T`, has no other
critical point below it, and above it one maximum for each hole.  So the surface between these
heights is the image of one slab map.

## Main definitions

* `Kirby.ExoticTrace.StripCuts.stripHeight`, `Kirby.ExoticTrace.StripCuts.slabMap`.

## Main results

* `Kirby.ExoticTrace.StripCuts.isAnnulusHeight`, `Kirby.ExoticTrace.StripCuts.isMorseHeight`,
  `Kirby.ExoticTrace.StripCuts.isSlabMap`.
* `Kirby.ExoticTrace.StripCuts.critical_cases`,
  `Kirby.ExoticTrace.StripCuts.exists_centres`: the critical points.
-/

open Set Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace Kirby.ExoticTrace.StripCuts

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ}
  {T : ℝ} (D : StripCuts c r h T)

/-- The weight of the second coordinate: `1` below `u₀` and above `u₄`, `0` between `u₁` and
`u₃`. -/
def cutoff (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u - D.u₀) / (D.u₁ - D.u₀)) +
    Real.smoothTransition ((u - D.u₃) / (D.u₄ - D.u₃))

/-- The continued height on the strip. -/
def stripHeight (p : ℝ × ℝ) : ℝ :=
  D.G (discPolar D.p₀ D.A D.B p) +
    D.cutoff p.2 * (p.2 - D.G (discPolar D.p₀ D.A D.B p))

/-- The slab map of the surface. -/
def slabMap (f : ℂ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (f (discPolar D.p₀ D.A D.B p), D.stripHeight p)

theorem contDiff_cutoff : ContDiff ℝ ∞ D.cutoff :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).add
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem cutoff_of_lt_three {u : ℝ} (hu : u ≤ D.u₃) :
    D.cutoff u = 1 - Real.smoothTransition ((u - D.u₀) / (D.u₁ - D.u₀)) := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 hu) (sub_nonneg.2 D.lt_four.le)), add_zero]

theorem cutoff_of_one_lt {u : ℝ} (hu : D.u₁ ≤ u) :
    D.cutoff u = Real.smoothTransition ((u - D.u₃) / (D.u₄ - D.u₃)) := by
  rw [cutoff, Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 D.lt_one)).2
    (sub_le_sub_right hu _)), sub_self, zero_add]

theorem cutoff_mem (u : ℝ) : 0 ≤ D.cutoff u ∧ D.cutoff u ≤ 1 := by
  rcases le_total u D.u₃ with hu | hu
  · rw [D.cutoff_of_lt_three hu]
    constructor <;>
      linarith [Real.smoothTransition.le_one ((u - D.u₀) / (D.u₁ - D.u₀)),
        Real.smoothTransition.nonneg ((u - D.u₀) / (D.u₁ - D.u₀))]
  · rw [D.cutoff_of_one_lt ((D.lt_two.trans D.lt_three).le.trans hu)]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_eq_one {u : ℝ} (hu : u ≤ D.u₀ ∨ D.u₄ ≤ u) : D.cutoff u = 1 := by
  rcases hu with hu | hu
  · rw [D.cutoff_of_lt_three (by linarith [D.lt_one, D.lt_two, D.lt_three]),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu)
        (sub_nonneg.2 D.lt_one.le)), sub_zero]
  · rw [D.cutoff_of_one_lt (by linarith [D.lt_four, D.lt_two, D.lt_three]),
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 D.lt_four)).2
        (sub_le_sub_right hu _))]

theorem cutoff_eq_zero {u : ℝ} (h1 : D.u₁ ≤ u) (h3 : u ≤ D.u₃) : D.cutoff u = 0 := by
  rw [D.cutoff_of_one_lt h1, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h3) (sub_nonneg.2 D.lt_four.le))]

theorem deriv_cutoff_nonpos {u : ℝ} (hu : u < D.u₃) : deriv D.cutoff u ≤ 0 := by
  have he : D.cutoff =ᶠ[𝓝 u] fun v => 1 - Real.smoothTransition ((v - D.u₀) / (D.u₁ - D.u₀)) := by
    filter_upwards [gt_mem_nhds hu] with v hv using D.cutoff_of_lt_three hv.le
  have hd := D.lt_one
  rw [he.deriv_eq, deriv_const_sub, neg_nonpos]
  exact Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone (by gcongr)

theorem deriv_cutoff_nonneg {u : ℝ} (hu : D.u₁ < u) : 0 ≤ deriv D.cutoff u := by
  have he : D.cutoff =ᶠ[𝓝 u] fun v => Real.smoothTransition ((v - D.u₃) / (D.u₄ - D.u₃)) := by
    filter_upwards [lt_mem_nhds hu] with v hv using D.cutoff_of_one_lt hv.le
  have hd := D.lt_four
  rw [he.deriv_eq]
  exact Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone (by gcongr)

theorem contDiff_stripHeight : ContDiff ℝ ∞ D.stripHeight :=
  (D.contDiff_filling.comp contDiff_discPolar).add
    ((D.contDiff_cutoff.comp contDiff_snd).mul
      (contDiff_snd.sub (D.contDiff_filling.comp contDiff_discPolar)))

/-- The derivative of the strip height along the second coordinate. -/
theorem fderiv_stripHeight_snd (p : ℝ × ℝ) :
    fderiv ℝ D.stripHeight p (0, 1) =
      (1 - D.cutoff p.2) * (D.B * fderiv ℝ D.G (discPolar D.p₀ D.A D.B p)
          (discPolar D.p₀ D.A D.B p - D.p₀)) + D.cutoff p.2 +
        deriv D.cutoff p.2 * (p.2 - D.G (discPolar D.p₀ D.A D.B p)) := by
  have hG : HasFDerivAt (fun q => D.G (discPolar D.p₀ D.A D.B q))
      (fderiv ℝ (fun q => D.G (discPolar D.p₀ D.A D.B q)) p) p :=
    ((D.contDiff_filling.comp contDiff_discPolar).differentiable (by simp) p).hasFDerivAt
  have hc : HasFDerivAt (fun q : ℝ × ℝ => D.cutoff q.2)
      (deriv D.cutoff p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (D.contDiff_cutoff.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have hs : HasFDerivAt D.stripHeight _ p := hG.add (hc.mul (hasFDerivAt_snd.sub hG))
  rw [hs.fderiv, ← fderiv_comp_discPolar_snd (D.contDiff_filling.differentiable (by simp) _)]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd',
    mul_one]
  ring

/-- Below `u₁` the strip height is below `t₀`; there and up to `u₂` it increases with the second
coordinate. -/
theorem stripHeight_lt {p : ℝ × ℝ} (hp : p.2 ≤ D.u₁) : D.stripHeight p < D.t₀ := by
  obtain ⟨h1, h2⟩ := D.below p hp
  have hG := (D.filling_eq _ (D.bottom p (hp.trans_lt D.lt_two)).2.1).eq_of_nhds
  obtain ⟨hc0, hc1⟩ := D.cutoff_mem p.2
  rw [stripHeight, hG]
  nlinarith

theorem stripHeight_eventuallyEq_bottom {p : ℝ × ℝ} (hp : p.2 < D.u₂) :
    (fun q => D.G (discPolar D.p₀ D.A D.B q)) =ᶠ[𝓝 p] fun q => h (discPolar D.p₀ D.A D.B q) :=
  contDiff_discPolar.continuous.continuousAt.eventually (D.filling_eq _ (D.bottom p hp).2.1)

theorem fderiv_stripHeight_pos_of_lt {p : ℝ × ℝ} (hp : p.2 < D.u₂) :
    0 < fderiv ℝ D.stripHeight p (0, 1) := by
  obtain ⟨-, hfar, hr⟩ := D.bottom p hp
  rw [D.fderiv_stripHeight_snd, (D.filling_eq _ hfar).fderiv_eq, (D.filling_eq _ hfar).eq_of_nhds]
  obtain ⟨hc0, hc1⟩ := D.cutoff_mem p.2
  have hBr := mul_pos D.speed_pos hr
  rcases le_or_gt p.2 D.u₁ with h1 | h1
  · have hd := mul_nonneg_of_nonpos_of_nonpos (D.deriv_cutoff_nonpos (hp.trans D.lt_three))
      (show p.2 - h (discPolar D.p₀ D.A D.B p) ≤ 0 by linarith [(D.below p h1).1])
    rcases hc1.eq_or_lt with he | he
    · rw [he]
      linarith
    · linarith [mul_pos (sub_pos.2 he) hBr]
  · have hz : D.cutoff p.2 = 0 := D.cutoff_eq_zero h1.le (hp.trans D.lt_three).le
    have hd : deriv D.cutoff p.2 = 0 := by
      have he : D.cutoff =ᶠ[𝓝 p.2] fun _ => 0 := by
        filter_upwards [lt_mem_nhds h1, gt_mem_nhds (hp.trans D.lt_three)] with v hv hv' using
          D.cutoff_eq_zero hv.le hv'.le
      rw [he.deriv_eq, deriv_const]
    rw [hz, hd]
    linarith

/-- From `u₃` on the strip height is above `T` and increases with the second coordinate. -/
theorem stripHeight_top (hP : IsPlanarEmbedding c r f h) {p : ℝ × ℝ} (hp : D.u₃ ≤ p.2) :
    T < D.stripHeight p ∧ (p.2 < 1 → D.stripHeight p < 1) ∧
      0 < fderiv ℝ D.stripHeight p (0, 1) := by
  obtain ⟨hc0, hc1⟩ := D.cutoff_mem p.2
  have hpT : T < p.2 := by linarith [D.half_lt, D.level_lt_half]
  rcases le_or_gt D.u₄ p.2 with h4 | h4
  · rcases h4.eq_or_lt with h4 | h4
    · -- at `u₄` the weight is one and has derivative zero
      have hc : D.cutoff p.2 = 1 := D.cutoff_eq_one (Or.inr h4.le)
      obtain ⟨hmem, hfar, hT, -⟩ := D.collar p hp (by rw [← h4]; exact D.four_lt.le)
      rw [D.fderiv_stripHeight_snd, stripHeight, (D.filling_eq _ hfar).eq_of_nhds, hc]
      refine ⟨by linarith, fun h1 => by linarith, ?_⟩
      have hd : 0 ≤ deriv D.cutoff p.2 :=
        D.deriv_cutoff_nonneg (by linarith [D.lt_two, D.lt_three, D.lt_four])
      linarith [mul_nonneg hd (show 0 ≤ p.2 - h (discPolar D.p₀ D.A D.B p) by
        linarith [hP.le_half hmem, D.half_lt])]
    · have he : D.stripHeight =ᶠ[𝓝 p] Prod.snd := by
        filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h4)] with q hq
        rw [stripHeight, D.cutoff_eq_one (Or.inr hq.le)]
        ring
      rw [he.eq_of_nhds, he.fderiv_eq, fderiv_snd]
      exact ⟨hpT, id, one_pos⟩
  · have hAB : D.A + D.B * p.2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left h4.le D.speed_pos.le
      linarith [D.four_lt]
    obtain ⟨hmem, hfar, hT, hr⟩ := D.collar p hp hAB
    have hle := hP.le_half hmem
    rw [D.fderiv_stripHeight_snd, (D.filling_eq _ hfar).fderiv_eq, stripHeight,
      (D.filling_eq _ hfar).eq_of_nhds]
    have hgap : 0 ≤ p.2 - h (discPolar D.p₀ D.A D.B p) := by linarith [D.half_lt]
    refine ⟨?_, fun h1 => ?_, ?_⟩
    · linarith [mul_nonneg hc0 hgap]
    · linarith [mul_le_mul_of_nonneg_right hc1 hgap]
    · have hd := mul_nonneg (D.deriv_cutoff_nonneg (u := p.2) (by
          linarith [D.lt_two, D.lt_three])) (show 0 ≤ p.2 - h (discPolar D.p₀ D.A D.B p) by
            linarith [D.half_lt])
      have hBr := mul_pos D.speed_pos hr
      rcases hc1.eq_or_lt with he | he
      · rw [he]
        linarith
      · linarith [mul_pos (sub_pos.2 he) hBr]

/-- Between `u₁` and `u₃` the point lies in a widened hole or in the holed disc away from them. -/
theorem middle_cases {p : ℝ × ℝ} (h1 : D.u₁ < p.2) (h3 : p.2 < D.u₃) :
    D.stripHeight =ᶠ[𝓝 p] (fun q => D.G (discPolar D.p₀ D.A D.B q)) ∧
      ((∃ j, discPolar D.p₀ D.A D.B p ∈ closedBall (c j) (r j + D.η)) ∨
        (discPolar D.p₀ D.A D.B p ∈ roundHoledDisc c r ∧
          ∀ j, r j + D.η < ‖discPolar D.p₀ D.A D.B p - c j‖)) := by
  constructor
  · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h1),
      continuous_snd.continuousAt.eventually (gt_mem_nhds h3)] with q hq hq'
    rw [stripHeight, D.cutoff_eq_zero hq.le hq'.le, zero_mul, add_zero]
  · by_cases hh : ∃ j, discPolar D.p₀ D.A D.B p ∈ closedBall (c j) (r j + D.η)
    · exact Or.inl hh
    · simp only [not_exists, mem_closedBall_iff_norm, not_le] at hh
      refine Or.inr ⟨mem_roundHoledDisc_iff.2 ⟨?_, fun j => ?_⟩, hh⟩
      · refine ((norm_discPolar_lt_one_iff D.norm_lt p).2 ?_).le
        have := mul_lt_mul_of_pos_left (h3.trans D.lt_four) D.speed_pos
        linarith [D.four_lt]
      · linarith [hh j, D.eta_pos]

/-- A point with strip height between `t₀` and `T` is a point of the surface with this height. -/
theorem eq_of_mem_Icc (hP : IsPlanarEmbedding c r f h) {p : ℝ × ℝ}
    (hp : D.stripHeight p ∈ Icc D.t₀ T) :
    discPolar D.p₀ D.A D.B p ∈ roundHoledDisc c r ∧
      h (discPolar D.p₀ D.A D.B p) = D.stripHeight p ∧
      D.stripHeight =ᶠ[𝓝 p] fun q => h (discPolar D.p₀ D.A D.B q) := by
  have h1 : D.u₁ < p.2 := not_le.1 fun hle => absurd hp.1 (D.stripHeight_lt hle).not_ge
  have h3 : p.2 < D.u₃ := not_le.1 fun hle => absurd hp.2 (D.stripHeight_top hP hle).1.not_ge
  obtain ⟨he, ⟨j, hj⟩ | ⟨hmem, hfar⟩⟩ := D.middle_cases h1 h3
  · rw [he.eq_of_nhds] at hp
    exact absurd hp.2 (D.filling_mem j _ hj).1.not_ge
  · have he' := he.trans (contDiff_discPolar.continuous.continuousAt.eventually
      (D.filling_eq _ hfar))
    exact ⟨hmem, he'.eq_of_nhds.symm, he'⟩

/-- A point of the surface with height between `t₀` and `T` has this strip height. -/
theorem stripHeight_eq {p : ℝ × ℝ} (hmem : discPolar D.p₀ D.A D.B p ∈ roundHoledDisc c r)
    (hh : h (discPolar D.p₀ D.A D.B p) ∈ Icc D.t₀ T) :
    D.stripHeight p = h (discPolar D.p₀ D.A D.B p) := by
  have h1 : D.u₁ < p.2 := not_le.1 fun hle => absurd hh.1 (D.below p hle).2.not_ge
  have hAB : D.A + D.B * p.2 ≤ 0 := by
    by_contra hlt
    have h1 : ¬ ‖discPolar D.p₀ D.A D.B p‖ < 1 := fun h' =>
      hlt ((norm_discPolar_lt_one_iff D.norm_lt p).1 h').le
    have h2 : ‖discPolar D.p₀ D.A D.B p‖ = 1 :=
      le_antisymm (mem_roundHoledDisc_iff.1 hmem).1 (not_lt.1 h1)
    have h3 : Real.exp (D.A + D.B * p.2) = 1 := by
      refine eq_one_of_norm_add_smul_eq (v := Complex.exp (p.1 * Complex.I) - D.p₀) D.norm_lt
        (Real.exp_pos _) ?_ h2
      rw [add_sub_cancel, Complex.norm_exp_ofReal_mul_I]
    exact hlt ((Real.exp_eq_one_iff _).1 h3).le
  have h3 : p.2 < D.u₃ := not_le.1 fun hle => absurd hh.2 (D.collar p hle hAB).2.2.1.not_ge
  obtain ⟨he, ⟨j, hj⟩ | ⟨-, hfar⟩⟩ := D.middle_cases h1 h3
  · exact absurd hh.2 (D.collar_mem j _ hj ((mem_roundHoledDisc_iff.1 hmem).2 j)).2.not_ge
  · rw [he.eq_of_nhds, (D.filling_eq _ hfar).eq_of_nhds]

/-- The points of the surface with strip height at least `T` have height at least `T`. -/
theorem le_apply_of_le_stripHeight {p : ℝ × ℝ}
    (hmem : discPolar D.p₀ D.A D.B p ∈ roundHoledDisc c r) (hp : T ≤ D.stripHeight p) :
    T ≤ h (discPolar D.p₀ D.A D.B p) := by
  by_contra hlt
  rcases le_or_gt D.t₀ (h (discPolar D.p₀ D.A D.B p)) with h1 | h1
  · rw [D.stripHeight_eq hmem ⟨h1, (not_le.1 hlt).le⟩] at hp
    exact hlt hp
  · have h2 : p.2 < D.u₂ := not_le.1 fun hle => (D.above p hle hmem).not_gt h1
    have h3 : D.stripHeight p < T := by
      rcases le_or_gt p.2 D.u₁ with h4 | h4
      · exact (D.stripHeight_lt h4).trans D.level_lt
      · obtain ⟨hb, hb'⟩ := D.middle_cases h4 (h2.trans D.lt_three)
        rw [hb.eq_of_nhds, (D.filling_eq _ (D.bottom p h2).2.1).eq_of_nhds]
        linarith [D.level_lt]
    linarith

theorem stripHeight_add_deck (p : ℝ × ℝ) (k : ℤ) :
    D.stripHeight (p + Knot.deck k) = D.stripHeight p := by
  simp only [stripHeight, discPolar_add_deck, Prod.snd_add, Knot.deck_snd, add_zero]

/-- **The strip height is a height function of the periodic strip.** -/
theorem isAnnulusHeight (hP : IsPlanarEmbedding c r f h) :
    Knot.IsAnnulusHeight D.stripHeight := by
  refine ⟨D.contDiff_stripHeight, fun t u => ?_, ⟨D.u₀, D.zero_lt, fun t u hu => ?_⟩,
    ⟨1 - D.u₄, sub_pos.2 D.four_lt_one, fun t u hu => ?_⟩, fun t u h0 h1 => ?_⟩
  · have e : ((t + 2 * Real.pi, u) : ℝ × ℝ) = (t, u) + Knot.deck 1 := by
      ext <;> simp [Knot.deck_fst, Knot.deck_snd]
    rw [e, D.stripHeight_add_deck]
  · simp [stripHeight, D.cutoff_eq_one (Or.inl hu.le)]
  · simp [stripHeight, D.cutoff_eq_one (Or.inr (show D.u₄ ≤ u by linarith))]
  · rcases le_or_gt u D.u₁ with h' | h'
    · refine ⟨?_, (D.stripHeight_lt (p := (t, u)) h').trans (by
        linarith [D.level_lt, D.level_lt_half])⟩
      obtain ⟨hb, -⟩ := D.below (t, u) h'
      obtain ⟨hc0, hc1⟩ := D.cutoff_mem u
      have hG := (D.filling_eq _ (D.bottom (t, u) (h'.trans_lt D.lt_two)).2.1).eq_of_nhds
      simp only [stripHeight, hG]
      nlinarith [D.zero_lt, D.lt_one]
    rcases le_or_gt D.u₃ u with h3 | h3
    · obtain ⟨hT, hlt, -⟩ := D.stripHeight_top hP (p := (t, u)) h3
      exact ⟨by linarith [D.level_pos, D.level_lt], hlt h1⟩
    obtain ⟨he, hcase⟩ := D.middle_cases (p := (t, u)) h' h3
    rw [he.eq_of_nhds]
    rcases hcase with ⟨j, hj⟩ | ⟨hmem, hfar⟩
    · obtain ⟨hb, hb'⟩ := D.filling_mem j _ hj
      exact ⟨by linarith [D.level_pos, D.level_lt], hb'⟩
    · rw [(D.filling_eq _ hfar).eq_of_nhds]
      exact ⟨hP.height_pos _ hmem, by linarith [hP.le_half hmem]⟩

/-- **The slab map.**  Over the heights between `t₀` and `T` the surface is the image of a slab
map. -/
theorem isSlabMap (hP : IsPlanarEmbedding c r f h) :
    Knot.IsSlabMap (D.slabMap f) (Icc D.t₀ T) := by
  refine ⟨(hP.contDiff_map.comp contDiff_discPolar).prodMk D.contDiff_stripHeight,
    fun p k => by simp only [slabMap, discPolar_add_deck, D.stripHeight_add_deck],
    D.isAnnulusHeight hP, fun {p q} hp hpq => ?_, fun p hp => ?_⟩
  · have h1 : f (discPolar D.p₀ D.A D.B p) = f (discPolar D.p₀ D.A D.B q) := congrArg Prod.fst hpq
    have h2 : D.stripHeight p = D.stripHeight q := congrArg Prod.snd hpq
    obtain ⟨hpP, hhp, -⟩ := D.eq_of_mem_Icc hP hp
    obtain ⟨hqP, hhq, -⟩ := D.eq_of_mem_Icc hP (show D.stripHeight q ∈ Icc D.t₀ T from h2 ▸ hp)
    exact exists_eq_add_deck_of_discPolar_eq D.norm_lt D.speed_pos
      (hP.injOn hpP hqP (Prod.ext h1 (show
        h (discPolar D.p₀ D.A D.B p) = h (discPolar D.p₀ D.A D.B q) by rw [hhp, hhq, h2])))
  · obtain ⟨hpP, -, he⟩ := D.eq_of_mem_Icc hP hp
    have he' : D.slabMap f =ᶠ[𝓝 p] fun q => (fun z => (f z, h z)) (discPolar D.p₀ D.A D.B q) := by
      filter_upwards [he] with q hq
      simp only [slabMap, hq]
    have hd : HasFDerivAt (fun q => (fun z => (f z, h z)) (discPolar D.p₀ D.A D.B q)) _ p :=
      (((hP.contDiff_map.prodMk hP.contDiff_height).differentiable (by simp) _).hasFDerivAt).comp p
        (contDiff_discPolar.differentiable (by simp) p).hasFDerivAt
    rw [(hd.congr_of_eventuallyEq he').fderiv]
    exact (hP.injective_fderiv _ hpP).comp (injective_fderiv_discPolar D.norm_lt D.speed_pos p)

/-- **The critical points of the strip height**: those of the height between `t₀` and `T`, and
the centres of the holes above `T`. -/
theorem critical_cases (hP : IsPlanarEmbedding c r f h) {p : ℝ × ℝ}
    (hp : fderiv ℝ D.stripHeight p = 0) :
    (D.stripHeight p ∈ Ioo D.t₀ T ∧ discPolar D.p₀ D.A D.B p ∈ roundHoledDisc c r ∧
        fderiv ℝ h (discPolar D.p₀ D.A D.B p) = 0) ∨
      ∃ j, discPolar D.p₀ D.A D.B p = c j ∧ T < D.stripHeight p := by
  have h1 : D.u₂ ≤ p.2 := not_lt.1 fun hlt =>
    (D.fderiv_stripHeight_pos_of_lt hlt).ne' (by rw [hp]; rfl)
  have h3 : p.2 < D.u₃ := not_le.1 fun hle =>
    (D.stripHeight_top hP hle).2.2.ne' (by rw [hp]; rfl)
  obtain ⟨he, hcase⟩ := D.middle_cases (D.lt_two.trans_le h1) h3
  rw [he.fderiv_eq] at hp
  rw [fderiv_comp_discPolar_eq_zero_iff D.norm_lt D.speed_pos
    (D.contDiff_filling.differentiable (by simp) _)] at hp
  rw [he.eq_of_nhds]
  rcases hcase with ⟨j, hj⟩ | ⟨hmem, hfar⟩
  · refine Or.inr ⟨j, ?_, (D.filling_mem j _ hj).1⟩
    by_contra hne
    simpa [hp] using D.filling_radial j _ hj hne
  · rw [(D.filling_eq _ hfar).fderiv_eq] at hp
    rcases D.critical _ hmem hp with hp₀ | hI
    · exact absurd hp₀ (discPolar_ne D.norm_lt p)
    · exact Or.inl ⟨by rwa [(D.filling_eq _ hfar).eq_of_nhds], hmem, hp⟩

theorem centre_ne (j : Fin m) (hr : 0 < r j) : c j ≠ D.p₀ := by
  intro he
  let u : ℝ := min (D.u₂ - 1) ((Real.log (r j / 2) - D.A) / D.B)
  have hu : u < D.u₂ := (min_le_left _ _).trans_lt (by linarith)
  have hfar := (D.bottom (0, u) hu).2.1 j
  have he' : Real.exp (D.A + D.B * u) ≤ r j / 2 := by
    rw [← Real.exp_log (half_pos hr), Real.exp_le_exp]
    have h1 : u ≤ (Real.log (r j / 2) - D.A) / D.B := min_le_right _ _
    rw [le_div_iff₀ D.speed_pos] at h1
    linarith
  have h1 : ‖discPolar D.p₀ D.A D.B (0, u) - c j‖ ≤ 2 * Real.exp (D.A + D.B * u) := by
    rw [he]
    simp only [discPolar, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 := norm_sub_le (Complex.exp ((0 : ℝ) * Complex.I)) D.p₀
    rw [Complex.norm_exp_ofReal_mul_I] at h2
    nlinarith [Real.exp_pos (D.A + D.B * u), D.norm_lt]
  linarith [D.eta_pos]

/-- The strip height at the centre of a hole is the filling. -/
theorem stripHeight_eq_of_centre {p : ℝ × ℝ} {j : Fin m} (hr : 0 < r j)
    (hp : discPolar D.p₀ D.A D.B p = c j) :
    D.stripHeight =ᶠ[𝓝 p] fun q => D.G (discPolar D.p₀ D.A D.B q) := by
  have hcj : discPolar D.p₀ D.A D.B p ∈ closedBall (c j) (r j + D.η) := by
    rw [hp]
    exact mem_closedBall_self (by linarith [D.eta_pos])
  have hfar : ¬ r j + D.η < ‖discPolar D.p₀ D.A D.B p - c j‖ := by
    rw [hp, sub_self, norm_zero]
    linarith [D.eta_pos]
  have h1 : D.u₂ ≤ p.2 := not_lt.1 fun hlt => hfar ((D.bottom p hlt).2.1 j)
  have hAB : D.A + D.B * p.2 < 0 :=
    (norm_discPolar_lt_one_iff D.norm_lt p).1 (mem_ball_zero_iff.1 (D.hole_subset j hcj))
  have h3 : p.2 < D.u₃ := not_le.1 fun hle => hfar ((D.collar p hle hAB.le).2.1 j)
  exact (D.middle_cases (D.lt_two.trans_le h1) h3).1

/-- **The maxima.**  Points over the centres of the holes: maxima above `T` with different
values, and every critical point above `T` is a deck translate of one of them. -/
theorem exists_centres (hP : IsPlanarEmbedding c r f h) :
    ∃ q : Fin m → ℝ × ℝ,
      (∀ j, Knot.IsMaxAt D.stripHeight (q j) ∧ T < D.stripHeight (q j)) ∧
      Function.Injective (fun j => D.stripHeight (q j)) ∧
      ∀ p, fderiv ℝ D.stripHeight p = 0 → T < D.stripHeight p →
        ∃ j k, p = q j + Knot.deck k := by
  choose q hq using fun j => exists_discPolar_eq (A := D.A) D.norm_lt D.speed_pos
    (D.centre_ne j (hP.holed.pos j))
  have he := fun j => D.stripHeight_eq_of_centre (hP.holed.pos j) (hq j)
  refine ⟨q, fun j => ⟨⟨?_, fun v hv => ?_⟩, ?_⟩, fun i j hij => ?_, fun p hp hT => ?_⟩
  · rw [(he j).fderiv_eq, fderiv_comp_discPolar_eq_zero_iff D.norm_lt D.speed_pos
      (D.contDiff_filling.differentiable (by simp) _), hq]
    exact (D.filling_centre j).1
  · have h2 : (2 : ℕ∞) ≤ ⊤ := le_top
    rw [(he j).fderiv.fderiv_eq]
    have := SecondDerivative.fderiv_fderiv_comp (p := q j)
      ((contDiff_discPolar (p₀ := D.p₀) (A := D.A) (B := D.B)).of_le
        (WithTop.coe_le_coe.2 h2)).contDiffAt
      (D.contDiff_filling.of_le (WithTop.coe_le_coe.2 h2)).contDiffAt
      (by rw [hq]; exact (D.filling_centre j).1) v v
    rw [Function.comp_def] at this
    rw [this, hq]
    exact (D.filling_centre j).2 _ fun h0 =>
      hv (injective_fderiv_discPolar D.norm_lt D.speed_pos _ (h0.trans (map_zero _).symm))
  · rw [(he j).eq_of_nhds]
    exact (D.filling_mem j _ (by
      rw [hq]; exact mem_closedBall_self (by linarith [D.eta_pos, hP.holed.pos j]))).1
  · simp only [(he i).eq_of_nhds, (he j).eq_of_nhds, hq] at hij
    exact D.filling_injective hij
  · rcases D.critical_cases hP hp with ⟨hI, -⟩ | ⟨j, hj, -⟩
    · exact absurd hT hI.2.not_gt
    · obtain ⟨k, hk⟩ := exists_eq_add_deck_of_discPolar_eq D.norm_lt D.speed_pos
        (hj.trans (hq j).symm)
      exact ⟨j, k, hk⟩

/-- **The strip height is Morse with distinct critical values.** -/
theorem isMorseHeight (hM : IsPlanarMorse c r f h) : Knot.IsMorseHeight D.stripHeight := by
  have hP := hM.toIsPlanarEmbedding
  refine ⟨fun p hp => ?_, fun p q hp hq hpq => ?_⟩
  · rcases D.critical_cases hP hp with ⟨hI, hmem, h0⟩ | ⟨j, hj, -⟩
    · rw [(D.eq_of_mem_Icc hP (Ioo_subset_Icc_self hI)).2.2.fderiv.fderiv_eq]
      exact injective_fderiv_fderiv_comp_discPolar D.norm_lt D.speed_pos hM.contDiff_height h0
        (hM.nondegenerate _ hmem h0)
    · rw [(D.stripHeight_eq_of_centre (hP.holed.pos j) hj).fderiv.fderiv_eq]
      refine injective_fderiv_fderiv_comp_discPolar D.norm_lt D.speed_pos D.contDiff_filling
        (by rw [hj]; exact (D.filling_centre j).1) ?_
      rw [hj]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra hne
      have := (D.filling_centre j).2 v hne
      rw [hv] at this
      simp at this
  · refine exists_eq_add_deck_of_discPolar_eq (A := D.A) D.norm_lt D.speed_pos (p := q) (q := p) ?_
    rcases D.critical_cases hP hp with ⟨hI, hmem, h0⟩ | ⟨j, hj, hjT⟩ <;>
      rcases D.critical_cases hP hq with ⟨hI', hmem', h0'⟩ | ⟨j', hj', hjT'⟩
    · refine hM.injOn_critical _ hmem' _ hmem h0' h0 ?_
      rw [(D.eq_of_mem_Icc hP (Ioo_subset_Icc_self hI)).2.1,
        (D.eq_of_mem_Icc hP (Ioo_subset_Icc_self hI')).2.1, hpq]
    · linarith [hI.2]
    · linarith [hI'.2]
    · rw [(D.stripHeight_eq_of_centre (hP.holed.pos j) hj).eq_of_nhds,
        (D.stripHeight_eq_of_centre (hP.holed.pos j') hj').eq_of_nhds, hj, hj'] at hpq
      rw [hj, hj', D.filling_injective hpq]

end Kirby.ExoticTrace.StripCuts
