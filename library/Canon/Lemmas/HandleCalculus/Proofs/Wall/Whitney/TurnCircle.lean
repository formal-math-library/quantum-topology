/-
Circles turned once over each arc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Turn
import Canon.Lemmas.Topology.CircleDegree

/-!
# Circles which cross the middles of the arcs once

A circle inside the disc, close to the two arcs over the middle of the model, meets the box of the
lower turn in one crossing of the middle: the factor by which the turn turns its normal plane has
degree one along it, and degree minus one along the circle seen with the sheets exchanged.

## Main definitions

* `HandleCalculus.Wall.turnBand`: the band about the middle of the lower arc.
* `HandleCalculus.Wall.swapPlane`: the exchange of the sheets on the plane of the disc.
* `HandleCalculus.Wall.IsTurnCircle`: a circle inside the disc, in a band over the middle.
* `HandleCalculus.Wall.turnRoom`: where the pushed tubes are kept.
* `HandleCalculus.Wall.middleTurn`: the factor of the turn along a circle.

## Main results

* `HandleCalculus.Wall.exists_turnBand_subset`: boxes and bands inside a neighbourhood of the arcs.
* `HandleCalculus.Wall.IsPushed.exists_turnCircle`: the circle of a pushed tube.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The band about the middle of the lower arc, on the plane of the disc. -/
def turnBand (η : ℝ) : Set ℂ :=
  {x | |x.re| ≤ 1 / 2 ∧ 0 ≤ x.im ∧ x.im < η}

/-- The exchange of the sheets on the plane of the disc. -/
def swapPlane (x : ℂ) : ℂ :=
  ⟨x.re, 1 - x.re ^ 2 - x.im⟩

/-- The exchange of the sheets keeps the plane of the disc. -/
theorem sheetSwap_mk_zero (x : ℂ) : sheetSwap (x, 0) = (swapPlane x, 0) :=
  rfl

/-- The exchange on the plane is continuous. -/
theorem continuous_swapPlane : Continuous swapPlane :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (((continuous_const (y := (1 : ℝ))).sub
      (Complex.continuous_re.pow 2)).sub Complex.continuous_im))

/-- A smaller box. -/
theorem turnBox_mono {η η' : ℝ} (h : η ≤ η') : turnBox η ⊆ turnBox η' := fun _ hz =>
  ⟨hz.1, hz.2.trans_le h⟩

/-- **Room for the turns**: thin boxes and bands about the middles of the arcs lie in every
neighbourhood of the arcs. -/
theorem exists_turnBand_subset {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (he : whitneyEdge ×ˢ {0} ⊆ N) :
    ∃ η, 0 < η ∧ η ≤ 1 / 4 ∧ turnBox η ⊆ N ∧ sheetSwap '' turnBox η ⊆ N ∧
      turnBand η ×ˢ {0} ⊆ N ∧ (swapPlane '' turnBand η) ×ˢ {0} ⊆ N := by
  obtain ⟨η, hη, hη4, hb, hb'⟩ := exists_turnBox_subset hN he
  obtain ⟨δ, hδ, hδN⟩ :=
    (isCompact_whitneyEdge.prod isCompact_singleton).exists_thickening_subset_open hN he
  have hle := min_le_left η δ
  refine ⟨min η δ, lt_min hη hδ, hle.trans hη4, (turnBox_mono hle).trans hb,
    (image_mono (turnBox_mono hle)).trans hb', ?_, ?_⟩
  all_goals
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    refine hδN (mem_thickening_iff.2 ?_)
  · obtain ⟨hs, h0, h1⟩ := hx
    refine ⟨(⟨x.re, 0⟩, 0), ⟨⟨⟨le_rfl, show (0 : ℝ) ≤ 1 - x.re ^ 2 by nlinarith [abs_le.1 hs]⟩,
      Or.inl rfl⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    refine max_lt ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_) hδ
    simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, sub_zero, zero_add,
      abs_of_nonneg h0]
    exact h1.trans_le (min_le_right _ _)
  · obtain ⟨x, ⟨hs, h0, h1⟩, rfl⟩ := hx
    refine ⟨(⟨x.re, 1 - x.re ^ 2⟩, 0), ⟨⟨⟨show (0 : ℝ) ≤ 1 - x.re ^ 2 by nlinarith [abs_le.1 hs],
      le_rfl⟩, Or.inr rfl⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    refine max_lt ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_) hδ
    simp only [swapPlane, Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add,
      sub_sub_cancel_left, abs_neg, abs_of_nonneg h0]
    exact h1.trans_le (min_le_right _ _)

/-- A circle inside the disc which over the middle is within `η` of one of the arcs. -/
structure IsTurnCircle (η : ℝ) (z : C(Circle, ℂ)) : Prop where
  le_quarter : η ≤ 1 / 4
  pos : ∀ θ, 0 < (z θ).im
  lt_parabola : ∀ θ, (z θ).im < 1 - (z θ).re ^ 2
  near : ∀ θ, |(z θ).re| ≤ 1 / 2 → (z θ).im < η ∨ 1 - (z θ).re ^ 2 - (z θ).im < η

variable {η : ℝ} {z : C(Circle, ℂ)}

/-- The circle seen with the sheets exchanged. -/
def swapCircle (z : C(Circle, ℂ)) : C(Circle, ℂ) :=
  ⟨fun θ => swapPlane (z θ), continuous_swapPlane.comp z.continuous⟩

/-- The circle seen with the sheets exchanged is one too. -/
theorem IsTurnCircle.swap (h : IsTurnCircle η z) : IsTurnCircle η (swapCircle z) :=
  ⟨h.le_quarter, fun θ => by
    have := h.lt_parabola θ
    show 0 < 1 - (z θ).re ^ 2 - (z θ).im
    linarith, fun θ => by
    have := h.pos θ
    show 1 - (z θ).re ^ 2 - (z θ).im < 1 - (z θ).re ^ 2
    linarith, fun θ hθ => by
    rcases h.near θ hθ with h' | h'
    · exact Or.inr (by
        show 1 - (z θ).re ^ 2 - (1 - (z θ).re ^ 2 - (z θ).im) < η
        linarith)
    · exact Or.inl h'⟩

/-- Over the middle the circle is near one arc only. -/
theorem IsTurnCircle.im_lt_iff (h : IsTurnCircle η z) {θ : Circle} (hθ : |(z θ).re| ≤ 1 / 2) :
    ((z θ).im < η ↔ (z θ).im ≤ 1 / 2) ∧ (z θ).im ≠ 1 / 2 := by
  have h4 := h.le_quarter
  have hsq : (z θ).re ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hθ]
  rcases h.near θ hθ with hn | hn
  · exact ⟨iff_of_true hn (by linarith), by linarith⟩
  · exact ⟨iff_of_false (by linarith) (by linarith), by linarith⟩

open Classical in
/-- The factor of the turn along a circle. -/
def middleTurn (z : C(Circle, ℂ)) (θ : Circle) : Circle :=
  if (z θ).im ≤ 1 / 2 then Circle.exp (turnPhase (z θ).re) else 1

/-- The factor is continuous. -/
theorem IsTurnCircle.continuous_middleTurn (h : IsTurnCircle η z) :
    Continuous (middleTurn z) := by
  refine continuous_if_le (Complex.continuous_im.comp z.continuous) continuous_const
    (Circle.exp.continuous.comp (contDiff_turnPhase.continuous.comp
      (Complex.continuous_re.comp z.continuous))).continuousOn continuousOn_const fun θ hθ => ?_
  exact exp_turnPhase (le_of_lt (lt_of_not_ge fun h' =>
    (h.im_lt_iff (h'.trans (by norm_num))).2 hθ))

/-- **The factor is that of the turn.** -/
theorem IsTurnCircle.turnMultiplier_eq (h : IsTurnCircle η z) (θ : Circle) :
    turnMultiplier η (z θ, 0) = middleTurn z θ := by
  have hg : turnGauge (z θ, (0 : ℂ)) = (z θ).im := by
    rw [turnGauge, normalPart_apply]
    simp only [Complex.zero_im, Complex.zero_re, abs_zero]
    rw [max_eq_left (norm_nonneg _), ← Complex.ofReal_def, Complex.norm_real,
      Real.norm_of_nonneg (h.pos θ).le]
  rw [turnMultiplier, hg, middleTurn]
  by_cases hs : |(z θ).re| ≤ 1 / 2
  · exact if_congr (h.im_lt_iff hs).1 rfl rfl
  · have h1 := exp_turnPhase (show 1 / 4 ≤ |(z θ).re| by linarith [lt_of_not_ge hs])
    simp only [h1, ite_self]

/-- The degree of a map with a lift over one period. -/
theorem degree_eq_of_liftOn {c : C(Circle, Circle)} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Icc (-Real.pi) Real.pi))
    (he : ∀ t ∈ Icc (-Real.pi) Real.pi, Circle.exp (L t) = c (Circle.exp t)) {d : ℤ}
    (hd : L Real.pi = L (-Real.pi) + d * (2 * Real.pi)) : Circle.degree c = d := by
  obtain ⟨F, hF⟩ := Circle.exists_lift c
  have hpi := Real.pi_pos
  have : Nonempty ↥(Icc (-Real.pi) Real.pi) := ⟨⟨0, by constructor <;> linarith⟩⟩
  have : PreconnectedSpace ↥(Icc (-Real.pi) Real.pi) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
    (A := ↥(Icc (-Real.pi) Real.pi)) (F := fun t => F t.1) (G := fun t => L t.1)
    (F.continuous.comp continuous_subtype_val) hL.domRestrict fun t => by rw [hF, he _ t.2]
  refine Circle.degree_eq_of_lift F.continuous hF (t := -Real.pi) ?_
  have h1 := hm ⟨Real.pi, by constructor <;> linarith⟩
  have h2 := hm ⟨-Real.pi, by constructor <;> linarith⟩
  simp only at h1 h2
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, h1, h2, hd]
  ring

/-- Where the pushed tubes are kept: over the middle within `η` of one of the arcs. -/
def turnRoom (η : ℝ) : Set (ℂ × ℂ) :=
  {x | |x.1.re| ≤ 1 / 2 → x.1.im < η ∨ 1 - x.1.re ^ 2 - x.1.im < η}

/-- The room is open. -/
theorem isOpen_turnRoom (η : ℝ) : IsOpen (turnRoom η) := by
  have h : (turnRoom η)ᶜ = {x : ℂ × ℂ | |x.1.re| ≤ 1 / 2} ∩
      ({x | η ≤ x.1.im} ∩ {x | η ≤ 1 - x.1.re ^ 2 - x.1.im}) := by
    ext x
    simp [turnRoom, not_or]
  rw [← isClosed_compl_iff, h]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))

/-- The arcs are in the room. -/
theorem edge_subset_turnRoom (hη : 0 < η) : whitneyEdge ×ˢ {0} ⊆ turnRoom η :=
  fun x hx _ => hx.1.2.imp (fun h => by linarith) fun h => by linarith

/-- **The circle of a pushed tube** kept in the room crosses the middle of each arc once. -/
theorem IsPushed.exists_turnCircle {ρ : Circle → ℝ} {r : ℝ} {τ : ℂ ≃ₗᵢ[ℝ] ℂ} {N : Set (ℂ × ℂ)}
    (hP : IsPushed ρ r τ N) (hη : η ≤ 1 / 4) (hN : N ⊆ turnRoom η) :
    ∃ z : C(Circle, ℂ), (∀ θ, pushedTube ρ r τ ((0, θ) : CircleModel) = (z θ, 0)) ∧
      IsTurnCircle η z ∧ 1 / 2 < (z 1).re ∧
      (∀ hc : Continuous (middleTurn z), Circle.degree ⟨_, hc⟩ = 1) ∧
      ∀ hc : Continuous (middleTurn (swapCircle z)), Circle.degree ⟨_, hc⟩ = -1 := by
  let z : C(Circle, ℂ) := ⟨fun θ => radialPoint θ (ρ θ), by
    have := hP.contMDiff.continuous
    unfold radialPoint
    fun_prop⟩
  have hρ : ∀ θ, 0 ≤ ρ θ := fun θ => (hP.pos.trans (hP.radius_lt θ)).le
  have hz0 : ∀ θ, pushedTube ρ r τ ((0, θ) : CircleModel) = (z θ, 0) := fun θ => by
    simp only [pushedTube, squash_zero, PiLp.zero_apply, add_zero]
    exact Prod.ext rfl ((congrArg τ (show (⟨0, 0⟩ : ℂ) = 0 from rfl)).trans (map_zero τ))
  have hz : IsTurnCircle η z := ⟨hη, fun θ => (hP.mem_interior θ _ (hρ θ) le_rfl).1,
    fun θ => (hP.mem_interior θ _ (hρ θ) le_rfl).2, fun θ h => hN (show ((z θ, 0) : ℂ × ℂ) ∈ N from
      hz0 θ ▸ (hP.range_subset (mem_range_self _)).1) h⟩
  have hre : ∀ t : ℝ, (z (Circle.exp t)).re = ρ (Circle.exp t) * Real.cos t ∧
      (z (Circle.exp t)).im = 1 / 2 + ρ (Circle.exp t) * Real.sin t := fun t => by
    constructor <;>
      simp [z, radialPoint, whitneyCentre, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  -- at the height of the centre the circle is off the middle
  have hside : ∀ t : ℝ, Real.sin t = 0 → 1 / 2 < |(z (Circle.exp t)).re| := fun t ht =>
    lt_of_not_ge fun h => (hz.im_lt_iff h).2 (by rw [(hre t).2, ht, mul_zero, add_zero])
  have hphase : ∀ s : ℝ, (1 / 2 < s → turnPhase s = 2 * Real.pi) ∧
      (s < -(1 / 2) → turnPhase s = 0) := fun s =>
    ⟨fun h => by rw [turnPhase, Real.smoothTransition.one_of_one_le (by linarith), mul_one],
      fun h => by rw [turnPhase, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]⟩
  have hend : turnPhase (z (Circle.exp Real.pi)).re = 0 := by
    refine (hphase _).2 ?_
    have h := hside Real.pi Real.sin_pi
    rw [(hre _).1, Real.cos_pi] at h ⊢
    rw [abs_of_nonpos (by linarith [hρ (Circle.exp Real.pi)])] at h
    linarith
  have hend' : turnPhase (z (Circle.exp (-Real.pi))).re = 0 := by
    rw [show Circle.exp (-Real.pi) = Circle.exp Real.pi from
      Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩]
    exact hend
  have hone : 1 / 2 < (z 1).re := by
    have h := hside 0 Real.sin_zero
    have h1 := (hre 0).1
    rw [Circle.exp_zero] at h h1
    rw [Real.cos_zero, mul_one] at h1
    rwa [h1, abs_of_nonneg (hρ 1), ← h1] at h
  have hzero : turnPhase (z (Circle.exp 0)).re = 2 * Real.pi := by
    rw [Circle.exp_zero]
    exact (hphase _).1 hone
  have hcont : Continuous fun t : ℝ => turnPhase (z (Circle.exp t)).re :=
    contDiff_turnPhase.continuous.comp (Complex.continuous_re.comp
      (z.continuous.comp Circle.exp.continuous))
  have hlow : ∀ t ∈ Icc (-Real.pi) 0, (z (Circle.exp t)).im ≤ 1 / 2 := fun t ht => by
    rw [(hre t).2]
    nlinarith [hρ (Circle.exp t), Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1]
  have hhigh : ∀ t ∈ Icc 0 Real.pi, 1 / 2 ≤ (z (Circle.exp t)).im := fun t ht => by
    rw [(hre t).2]
    nlinarith [hρ (Circle.exp t), Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2]
  have hup : ∀ t ∈ Icc 0 Real.pi, middleTurn z (Circle.exp t) = 1 ∧
      middleTurn (swapCircle z) (Circle.exp t) =
        Circle.exp (turnPhase (z (Circle.exp t)).re) := fun t ht => by
    set θ := Circle.exp t
    by_cases hs : |(z θ).re| ≤ 1 / 2
    · obtain ⟨h1, h2⟩ := hz.im_lt_iff hs
      have hgt : 1 / 2 < (z θ).im := lt_of_le_of_ne (hhigh t ht) h2.symm
      refine ⟨if_neg hgt.not_ge, ?_⟩
      rw [middleTurn, if_pos]
      · rfl
      · show 1 - (z θ).re ^ 2 - (z θ).im ≤ 1 / 2
        nlinarith
    · have h1 := exp_turnPhase (show 1 / 4 ≤ |(z θ).re| by linarith [lt_of_not_ge hs])
      refine ⟨by rw [middleTurn, h1, ite_self], ?_⟩
      rw [middleTurn, show (swapCircle z θ).re = (z θ).re from rfl, h1, ite_self]
  have hdown : ∀ t ∈ Icc (-Real.pi) 0,
      middleTurn z (Circle.exp t) = Circle.exp (turnPhase (z (Circle.exp t)).re) ∧
      middleTurn (swapCircle z) (Circle.exp t) = 1 := fun t ht => by
    set θ := Circle.exp t
    refine ⟨if_pos (hlow t ht), ?_⟩
    by_cases hs : |(z θ).re| ≤ 1 / 2
    · have h1 := (hz.im_lt_iff hs).1.2 (hlow t ht)
      have h2 : ¬ (1 - (z θ).re ^ 2 - (z θ).im ≤ 1 / 2) := by
        nlinarith [abs_le.1 hs]
      exact if_neg h2
    · have h1 := exp_turnPhase (show 1 / 4 ≤ |(z θ).re| by linarith [lt_of_not_ge hs])
      rw [middleTurn, show (swapCircle z θ).re = (z θ).re from rfl, h1, ite_self]
  have hpi := Real.pi_pos
  refine ⟨z, hz0, hz, hone, fun hc => degree_eq_of_liftOn
    (L := fun t => turnPhase (z (Circle.exp (min t 0))).re)
    (hcont.comp (continuous_id.min continuous_const)).continuousOn (fun t ht => ?_) ?_,
    fun hc => degree_eq_of_liftOn (L := fun t => turnPhase (z (Circle.exp (max t 0))).re)
    (hcont.comp (continuous_id.max continuous_const)).continuousOn (fun t ht => ?_) ?_⟩
  · rcases le_total t 0 with h | h
    · rw [min_eq_left h]
      exact (hdown t ⟨ht.1, h⟩).1.symm
    · rw [min_eq_right h, hzero, Circle.exp_two_pi]
      exact (hup t ⟨h, ht.2⟩).1.symm
  · rw [min_eq_right hpi.le, min_eq_left (neg_nonpos.2 hpi.le), hzero, hend']
    simp
  · rcases le_total t 0 with h | h
    · rw [max_eq_right h, hzero, Circle.exp_two_pi]
      exact (hdown t ⟨ht.1, h⟩).2.symm
    · rw [max_eq_left h]
      exact (hup t ⟨h, ht.2⟩).2.symm
  · rw [max_eq_left hpi.le, max_eq_right (neg_nonpos.2 hpi.le), hzero, hend]
    simp

end HandleCalculus.Wall
