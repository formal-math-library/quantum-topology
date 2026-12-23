import Canon.Lemmas.BordismPresentation.GenusZero.AxialIsotopy
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.ModelMap

/-!
# A full turn of a hole of the standard pair of pants as a word

The standard pair of pants has a symmetry `ρ` of order three, which permutes its circles and carries
the standard tripod to itself leg by leg, and the half twist, which exchanges its two holes.  The
half twist after `ρ` keeps the right hole and exchanges the two other circles.  Done twice, it is a
full turn of the right hole, up to an isotopy that fixes the circles.

For the proof the half twist is deformed through homeomorphisms to the point reflection in the
origin, each circle being turned on the way.  The word then becomes a homeomorphism which commutes
with conjugation and keeps the upper half plane, and such a homeomorphism is isotopic to the
identity.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isotopic_word`: the isotopy, for a given axial symmetry.
* `FurtherTheorems.MaximalMarkings.exists_tripodRotation_word`: a symmetry of order three which turns
  the standard tripod and for which it holds.
-/

open Set Metric Surface Surface.Planar BordismPresentation.GenusZero
open FurtherNotions.LegoGraph (IsModelMap)
open scoped ComplexConjugate Topology

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- A point of the closed pair of pants. -/
theorem mem_holedDisc_pants {z : ℂ} :
    z ∈ holedDisc 2 pantsHoles ↔ ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  simp [holedDisc, pantsHoles, dist_eq_norm]

/-- The stages between the half twist, at `t = π`, and the point reflection, at `t = 0`. -/
def twistStage (t : ℝ) : ℂ ≃ₜ ℂ :=
  (((turnHomeo 1 (-t) (1 / 2) (3 / 5)).trans (turnHomeo (-1) (-t) (1 / 2) (3 / 5))).trans
    (turnHomeo 0 t (8 / 5) 2)).trans
      (Homeomorph.mulLeft₀ (Complex.exp ((Real.pi - t : ℝ) * Complex.I)) (Complex.exp_ne_zero _))

theorem twistStage_apply (t : ℝ) (z : ℂ) :
    twistStage t z = Complex.exp ((Real.pi - t : ℝ) * Complex.I) *
      turn 0 t (8 / 5) 2 (turn (-1) (-t) (1 / 2) (3 / 5) (turn 1 (-t) (1 / 2) (3 / 5) z)) := rfl

theorem twistStage_pi : ⇑(twistStage Real.pi) = halfTwist := by
  ext z
  rw [twistStage_apply, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rfl

theorem turn_zero (a : ℂ) (r s : ℝ) (z : ℂ) : turn a 0 r s z = z := by
  simp [turn]

theorem twistStage_zero (z : ℂ) : twistStage 0 z = -z := by
  rw [twistStage_apply, neg_zero, turn_zero, turn_zero, turn_zero, sub_zero,
    Complex.exp_pi_mul_I, neg_one_mul]

theorem continuous_twistStage : Continuous fun q : ℝ × ℂ => twistStage q.1 q.2 := by
  have h1 := continuous_profile (1 / 2) (3 / 5)
  have h2 := continuous_profile (8 / 5) 2
  simp only [twistStage_apply, turn]
  fun_prop

/-- The rotation by which a stage turns each circle. -/
def stageUnit (t : ℝ) : ℂ := Complex.exp ((Real.pi - t : ℝ) * Complex.I)

theorem norm_stageUnit (t : ℝ) : ‖stageUnit t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem stageUnit_mul_exp (t : ℝ) : stageUnit t * Complex.exp (t * Complex.I) = -1 := by
  rw [stageUnit, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem stageUnit_eq (t : ℝ) : stageUnit t = -Complex.exp ((-t : ℝ) * Complex.I) := by
  have h : Complex.exp ((-t : ℝ) * Complex.I) * Complex.exp (t * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    push_cast
    rw [neg_mul, neg_add_cancel, Complex.exp_zero]
  linear_combination (-stageUnit t) * h +
    Complex.exp ((-t : ℝ) * Complex.I) * stageUnit_mul_exp t

/-- A stage near the right hole. -/
theorem twistStage_right (t : ℝ) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    twistStage t z = -1 + stageUnit t * (z - 1) := by
  have h1 : turn 1 (-t) (1 / 2) (3 / 5) z = 1 - stageUnit t * (z - 1) := by
    rw [turn_of_le (by norm_num) hz, stageUnit_eq]
    ring
  have hn : ‖stageUnit t * (z - 1)‖ ≤ 1 / 2 := by rwa [norm_mul, norm_stageUnit, one_mul]
  set u := stageUnit t * (z - 1)
  have h2 : turn (-1) (-t) (1 / 2) (3 / 5) (1 - u) = 1 - u := by
    refine turn_of_ge (by norm_num) ?_
    have h := norm_sub_norm_le (2 : ℂ) u
    rw [Complex.norm_ofNat, show (2 : ℂ) - u = 1 - u - -1 by ring] at h
    linarith
  have h3 : ‖1 - u - 0‖ ≤ 8 / 5 := by
    have h := norm_sub_le (1 : ℂ) u
    rw [norm_one] at h
    rw [sub_zero]
    linarith
  rw [twistStage_apply, h1, h2, turn_of_le (by norm_num) h3, ← stageUnit]
  linear_combination (1 - u) * stageUnit_mul_exp t

/-- A stage near the left hole. -/
theorem twistStage_left (t : ℝ) {z : ℂ} (hz : ‖z + 1‖ ≤ 1 / 2) :
    twistStage t z = 1 + stageUnit t * (z + 1) := by
  have h1 : turn 1 (-t) (1 / 2) (3 / 5) z = z := by
    refine turn_of_ge (by norm_num) ?_
    have h := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h
    linarith
  have h2 : turn (-1) (-t) (1 / 2) (3 / 5) z = -1 - stageUnit t * (z + 1) := by
    rw [turn_of_le (by norm_num) (by rwa [sub_neg_eq_add]), stageUnit_eq]
    ring
  have hn : ‖stageUnit t * (z + 1)‖ ≤ 1 / 2 := by rwa [norm_mul, norm_stageUnit, one_mul]
  set u := stageUnit t * (z + 1)
  have h3 : ‖-1 - u - 0‖ ≤ 8 / 5 := by
    have h := norm_sub_le (-1 : ℂ) u
    rw [norm_neg, norm_one] at h
    rw [sub_zero]
    linarith
  rw [twistStage_apply, h1, h2, turn_of_le (by norm_num) h3, ← stageUnit]
  linear_combination (-1 - u) * stageUnit_mul_exp t

/-- A stage outside the outer circle. -/
theorem twistStage_outer (t : ℝ) {z : ℂ} (hz : 2 ≤ ‖z‖) : twistStage t z = stageUnit t * z := by
  have h1 : 3 / 5 ≤ ‖z - 1‖ := by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    linarith
  have h2 : 3 / 5 ≤ ‖z - -1‖ := by
    have := norm_sub_norm_le z (-1)
    rw [norm_neg, norm_one] at this
    linarith
  rw [twistStage_apply, turn_of_ge (by norm_num) h1, turn_of_ge (by norm_num) h2,
    turn_of_ge (by norm_num) (by simpa using hz), ← stageUnit]

/-- A stage maps the closed pair of pants onto itself. -/
theorem bijOn_twistStage (t : ℝ) :
    BijOn (twistStage t) (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) := by
  have hu : stageUnit t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_stageUnit]; exact one_ne_zero)
  have hn : ∀ z, ‖stageUnit t * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_stageUnit, one_mul]
  have hn' : ∀ z, ‖(stageUnit t)⁻¹ * z‖ = ‖z‖ := fun z => by
    rw [norm_mul, norm_inv, norm_stageUnit, inv_one, one_mul]
  have key : ∀ z, twistStage t z ∈ holedDisc 2 pantsHoles ↔ z ∈ holedDisc 2 pantsHoles := by
    intro z
    simp only [mem_holedDisc_pants]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_le] at h
      · rw [twistStage_outer t h.le, hn] at h0
        linarith
      · rw [twistStage_left t h.le, add_sub_cancel_left, hn] at h2
        linarith
      · rw [twistStage_right t h.le, neg_add_cancel_comm, hn] at h1
        linarith
    · rintro ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_le] at h
      · have e := twistStage_outer t (z := (stageUnit t)⁻¹ * twistStage t z)
          (by rw [hn']; exact h.le)
        rw [mul_inv_cancel_left₀ hu] at e
        rw [← (twistStage t).injective e, hn'] at h0
        linarith
      · have e := twistStage_right t (z := 1 + (stageUnit t)⁻¹ * (twistStage t z + 1))
          (by rw [add_sub_cancel_left, hn']; exact h.le)
        rw [add_sub_cancel_left, mul_inv_cancel_left₀ hu, neg_add_cancel_comm_assoc] at e
        rw [← (twistStage t).injective e, add_sub_cancel_left, hn'] at h2
        linarith
      · have e := twistStage_left t (z := -1 + (stageUnit t)⁻¹ * (twistStage t z - 1))
          (by rw [neg_add_cancel_comm, hn']; exact h.le)
        rw [neg_add_cancel_comm, mul_inv_cancel_left₀ hu, add_sub_cancel] at e
        rw [← (twistStage t).injective e, neg_add_cancel_comm, hn'] at h1
        linarith
  exact ⟨fun z hz => (key z).2 hz, (twistStage t).injective.injOn, fun y hy =>
    ⟨(twistStage t).symm y, (key _).1 (by rwa [(twistStage t).apply_symm_apply]),
      (twistStage t).apply_symm_apply y⟩⟩

/-- A turn about the right hole maps the closed pair of pants onto itself. -/
theorem bijOn_turn (θ : ℝ) :
    BijOn (turn 1 θ (1 / 2) (3 / 5)) (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) := by
  have key : ∀ (θ : ℝ) (z : ℂ), z ∈ holedDisc 2 pantsHoles →
      turn 1 θ (1 / 2) (3 / 5) z ∈ holedDisc 2 pantsHoles := by
    intro θ z hz
    rcases le_total (3 / 5) ‖z - 1‖ with h | h
    · rwa [turn_of_ge (by norm_num) h]
    · have hn := norm_turn_sub 1 θ (1 / 2) (3 / 5) z
      rw [mem_holedDisc_pants] at hz ⊢
      set w := turn 1 θ (1 / 2) (3 / 5) z
      have h1 := norm_add_le (w - 1) 1
      have h2 := norm_sub_norm_le (2 : ℂ) (-(w - 1))
      rw [sub_add_cancel, norm_one] at h1
      rw [Complex.norm_ofNat, norm_neg, show (2 : ℂ) - -(w - 1) = w + 1 by ring] at h2
      exact ⟨by linarith, by linarith, by linarith [hz.2.2]⟩
  refine ⟨fun z => key θ z, (turnHomeo 1 θ (1 / 2) (3 / 5)).injective.injOn, fun z hz =>
    ⟨_, key (-θ) z hz, ?_⟩⟩
  simpa using turn_neg 1 (-θ) (1 / 2) (3 / 5) z

/-- The word in a symmetry `ρ` of the pair of pants and a stage. -/
def wordStage (ρ : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  twistStage t (ρ (twistStage t (ρ (turn 1 (2 * t) (1 / 2) (3 / 5) z))))

variable {ρ : ℂ → ℂ}

/-- The word is a bijection of the closed pair of pants. -/
theorem bijOn_wordStage (hb : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles)) (t : ℝ) :
    BijOn (wordStage ρ t) (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) :=
  (bijOn_twistStage t).comp (hb.comp ((bijOn_twistStage t).comp (hb.comp (bijOn_turn _))))

/-- The word is continuous in the stage and the point. -/
theorem continuousOn_wordStage (hc : ContinuousOn ρ (holedDisc 2 pantsHoles))
    (hb : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles)) :
    ContinuousOn (fun q : ℝ × ℂ => wordStage ρ q.1 q.2) (univ ×ˢ holedDisc 2 pantsHoles) := by
  have h1 : Continuous fun q : ℝ × ℂ => turn 1 (2 * q.1) (1 / 2) (3 / 5) q.2 := by
    have := continuous_profile (1 / 2) (3 / 5)
    unfold turn
    fun_prop
  have step : ∀ {g : ℝ × ℂ → ℂ}, ContinuousOn g (univ ×ˢ holedDisc 2 pantsHoles) →
      MapsTo g (univ ×ˢ holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) →
      ContinuousOn (fun q => twistStage q.1 (ρ (g q))) (univ ×ˢ holedDisc 2 pantsHoles) ∧
        MapsTo (fun q => twistStage q.1 (ρ (g q))) (univ ×ˢ holedDisc 2 pantsHoles)
          (holedDisc 2 pantsHoles) := fun hg hm =>
    ⟨continuous_twistStage.comp_continuousOn (continuousOn_fst.prodMk (hc.comp hg hm)),
      fun q hq => (bijOn_twistStage q.1).mapsTo (hb.mapsTo (hm hq))⟩
  obtain ⟨c1, m1⟩ := step h1.continuousOn fun q hq => (bijOn_turn _).mapsTo hq.2
  exact (step c1 m1).1

/-- The word fixes the three circles. -/
theorem wordStage_boundary
    (hκ : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles)) (t : ℝ) {z : ℂ}
    (hz : z ∈ holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles) : wordStage ρ t z = z := by
  have hu : conj (stageUnit t) * stageUnit t = 1 := by
    rw [Complex.conj_mul', norm_stageUnit]; norm_num
  have hu2 : stageUnit t * stageUnit t * Complex.exp ((2 * t : ℝ) * Complex.I) = 1 := by
    have : Complex.exp ((2 * t : ℝ) * Complex.I) =
        Complex.exp (t * Complex.I) * Complex.exp (t * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    linear_combination (stageUnit t * Complex.exp (t * Complex.I) - 1) * stageUnit_mul_exp t
  have hbd : ∀ {w : ℂ}, ‖w‖ = 2 ∨ ‖w + 1‖ = 1 / 2 ∨ ‖w - 1‖ = 1 / 2 → ρ w = boundaryTurn w := by
    intro w hw
    refine hκ ⟨mem_holedDisc_pants.2 ?_, fun h => ?_⟩
    · have h1 := norm_sub_le (w + 1) (w - 1)
      rw [show w + 1 - (w - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h1
      have h2 : ‖w‖ ≤ ‖w + 1‖ + 1 := by simpa using norm_sub_le (w + 1) 1
      have h3 : ‖w‖ ≤ ‖w - 1‖ + 1 := by simpa using norm_add_le (w - 1) 1
      rcases hw with h | h | h <;> exact ⟨by linarith, by linarith, by linarith⟩
    · rw [mem_openHoledDisc_pants] at h
      rcases hw with h' | h' | h' <;> linarith [h.1, h.2.1, h.2.2]
  have hn : ∀ w, ‖stageUnit t * w‖ = ‖w‖ := fun w => by rw [norm_mul, norm_stageUnit, one_mul]
  have hz' : ‖z‖ = 2 ∨ ‖z + 1‖ = 1 / 2 ∨ ‖z - 1‖ = 1 / 2 := by
    obtain ⟨⟨h0, h1, h2⟩, h⟩ := (and_congr_left' mem_holedDisc_pants).1 hz
    by_contra hc
    simp only [not_or] at hc
    exact h (mem_openHoledDisc_pants.2
      ⟨h0.lt_of_ne hc.1, h1.lt_of_ne' hc.2.1, h2.lt_of_ne' hc.2.2⟩)
  rw [wordStage]
  rcases hz' with h | h | h
  · obtain ⟨e, n⟩ := (boundaryTurn_circles z).2.2 h
    have hw : 3 / 5 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    rw [turn_of_ge (by norm_num) hw, hbd (.inl h), twistStage_right t n.le]
    set w := -1 + stageUnit t * (boundaryTurn z - 1) with hw
    have hw' : ‖w + 1‖ = 1 / 2 := by rw [hw, neg_add_cancel_comm, hn, n]
    obtain ⟨e', n'⟩ := (boundaryTurn_circles w).2.1 hw'
    rw [hbd (.inr (.inl hw')), twistStage_outer t n'.ge, e', hw, e]
    simp only [map_add, map_mul, map_sub, map_neg, map_one, map_div₀, Complex.conj_conj, map_ofNat]
    linear_combination z * hu
  · obtain ⟨e, n⟩ := (boundaryTurn_circles z).2.1 h
    have hw : 3 / 5 ≤ ‖z - 1‖ := by
      have h1 := norm_sub_le (z + 1) (z - 1)
      rw [show z + 1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h1
      linarith
    rw [turn_of_ge (by norm_num) hw, hbd (.inr (.inl h)), twistStage_outer t n.ge]
    set w := stageUnit t * boundaryTurn z with hw
    have hw' : ‖w‖ = 2 := by rw [hw, hn, n]
    obtain ⟨e', n'⟩ := (boundaryTurn_circles w).2.2 hw'
    rw [hbd (.inl hw'), twistStage_right t n'.le, e', hw, e]
    simp only [map_add, map_mul, map_neg, map_one, Complex.conj_conj, map_ofNat]
    linear_combination (z + 1) * hu
  · rw [turn_of_le (by norm_num) h.le]
    set v := 1 + (z - 1) * Complex.exp ((2 * t : ℝ) * Complex.I) with hv
    have hv' : ‖v - 1‖ = 1 / 2 := by
      rw [hv, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, h]
    obtain ⟨e, n⟩ := (boundaryTurn_circles v).1 hv'
    rw [hbd (.inr (.inr hv')), twistStage_left t n.le]
    set w := 1 + stageUnit t * (boundaryTurn v + 1) with hw
    have hw' : ‖w - 1‖ = 1 / 2 := by rw [hw, add_sub_cancel_left, hn, n]
    obtain ⟨e', n'⟩ := (boundaryTurn_circles w).1 hw'
    rw [hbd (.inr (.inr hw')), twistStage_left t n'.le, e', hw, e, hv]
    linear_combination (z - 1) * hu2

/-- **A full turn of a hole is a word in the half twist and the symmetry of order three.**  For an
axial symmetry `ρ` of the standard pair of pants with the given values on the circles, half twist
after `ρ`, twice, after a full turn of the right hole is isotopic to the identity, all circles being
fixed throughout. -/
theorem exists_isotopic_word (hc : ContinuousOn ρ (holedDisc 2 pantsHoles))
    (hb : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (haxis : ∀ z ∈ holedDisc 2 pantsHoles, ρ (conj z) = conj (ρ z) ∧ (0 < z.im → 0 < (ρ z).im))
    (hκ : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles)) :
    ∃ w : ℂ ≃ₜ ℂ,
      Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ) w 1 ∧
      ∀ z ∈ holedDisc 2 pantsHoles,
        halfTwist (ρ (halfTwist (ρ (turn 1 (2 * Real.pi) (1 / 2) (3 / 5) z)))) = w z := by
  classical
  set P := holedDisc 2 pantsHoles with hPdef
  set O := openHoledDisc 2 pantsHoles with hOdef
  have hP : IsClosed P := by
    rw [hPdef, ← PantsModel.carrier_eq]
    exact PantsModel.pants.isClosed_carrier
  have hO : IsOpen O := hOdef ▸ PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner
  set F : ℝ → ℂ → ℂ := fun t => P.piecewise (wordStage ρ t) id with hFdef
  have hin : ∀ t, ∀ z ∈ P, F t z = wordStage ρ t z := fun t z hz => piecewise_eq_of_mem _ _ _ hz
  have hfix : ∀ t, ∀ z ∉ O, F t z = z := fun t z hz => by
    by_cases h : z ∈ P
    · rw [hin t z h, wordStage_boundary hκ t ⟨h, hz⟩]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hOP : O ⊆ P := fun z hz => by
    obtain ⟨h0, h1, h2⟩ := mem_openHoledDisc_pants.1 hz
    exact mem_holedDisc_pants.2 ⟨h0.le, h1.le, h2.le⟩
  have hcover : (univ : Set (ℝ × ℂ)) = univ ×ˢ P ∪ univ ×ˢ Oᶜ := by
    have h : P ∪ Oᶜ = univ := eq_univ_of_forall fun z => (em (z ∈ O)).imp (hOP ·) id
    rw [← prod_union, h, univ_prod_univ]
  have hF : Continuous fun q : ℝ × ℂ => F q.1 q.2 := by
    rw [← continuousOn_univ, hcover]
    exact ((continuousOn_wordStage hc hb).congr fun q hq => hin _ _ hq.2).union_of_isClosed
      (continuousOn_snd.congr fun q hq => hfix _ _ hq.2) (isClosed_univ.prod hP)
      (isClosed_univ.prod hO.isClosed_compl)
  have hbij : ∀ t, Function.Bijective (F t) := fun t => by
    refine ⟨(injective_piecewise_iff _).2 ⟨(bijOn_wordStage hb t).injOn, injOn_id _, ?_⟩, ?_⟩
    · intro z hz w hw e
      exact hw ((show wordStage ρ t z = w from e) ▸ (bijOn_wordStage hb t).mapsTo hz)
    · rw [← range_eq_univ, range_piecewise, (bijOn_wordStage hb t).image_eq, image_id,
        union_compl_self]
  have hhomeo : ∀ t, ∃ h : ℂ ≃ₜ ℂ, ⇑h = F t := fun t =>
    exists_homeo_of_fixed (a := 0) (R := 2) (hF.comp (continuous_const.prodMk continuous_id))
      (hbij t) fun z hz => hfix t z fun h => by
        rw [sub_zero] at hz
        exact hz.not_gt (mem_openHoledDisc_pants.1 h).1
  choose h hh using hhomeo
  have hmem : ∀ t, h t ∈ Homeomorph.fixing Oᶜ := fun t z hz => by
    rw [hh t]
    exact hfix t z hz
  have hword : ∀ z ∈ P, h 0 z = -ρ (-ρ z) := fun z hz => by
    rw [hh, hin 0 z hz, wordStage, mul_zero, turn_zero, twistStage_zero, twistStage_zero]
  have hneg : ∀ z ∈ P, -z ∈ P := fun z hz => twistStage_zero z ▸ (bijOn_twistStage 0).mapsTo hz
  have hconjP : ∀ z, conj z ∈ P ↔ z ∈ P := fun z => conj_mem_pants_iff.1
  have hout : ∀ z : ℂ, (2 ≤ ‖z - (0 : ℝ)‖ ∨ ∃ b : Bool, ‖z - (cond b 1 (-1) : ℝ)‖ ≤ 1 / 2) ↔
      z ∈ Oᶜ := fun z => by
    rw [mem_compl_iff, mem_openHoledDisc_pants]
    simp only [Bool.exists_bool, cond_true, cond_false, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add, not_and_or, not_lt]
  have hconj : ∀ z, h 0 (conj z) = conj (h 0 z) := fun z => by
    by_cases hz : z ∈ P
    · rw [hword z hz, hword _ ((hconjP z).2 hz), (haxis z hz).1, ← map_neg,
        (haxis _ (hneg _ (hb.mapsTo hz))).1, map_neg]
    · rw [hmem 0 z fun h => hz (hOP h), hmem 0 _ fun h => hz ((hconjP z).1 (hOP h))]
  have him : ∀ z : ℂ, 0 < z.im → 0 < (h 0 z).im := fun z hi => by
    by_cases hz : z ∈ P
    · have h1 := (haxis z hz).2 hi
      have h2 := (haxis (conj (-ρ z)) ((hconjP _).2 (hneg _ (hb.mapsTo hz)))).2 (by simpa using h1)
      rw [(haxis _ (hneg _ (hb.mapsTo hz))).1] at h2
      simpa [hword z hz] using h2
    · rwa [hmem 0 z fun h => hz (hOP h)]
  refine ⟨h Real.pi, .trans (g := h 0) (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => F (Real.pi * (1 - q.1)) q.2, ?_⟩, fun z => ?_, fun z => ?_, fun t =>
      ⟨h (Real.pi * (1 - t)), hmem _, fun z => by rw [hh]; rfl⟩⟩) ?_, fun z hz => ?_⟩
  · exact hF.comp (f := fun q : unitInterval × ℂ => (Real.pi * (1 - (q.1 : ℝ)), q.2)) (by fun_prop)
  · simp [hh]
  · simp [hh]
  · obtain ⟨G, h0, h1, hG⟩ := exists_axialFamily (ι := Bool) (a := 0) (R := 2) (by norm_num)
      (c := fun b => cond b 1 (-1)) (ρ := fun _ => 1 / 2) (fun b => by cases b <;> norm_num)
      hconj him fun z hz => hmem 0 z ((hout z).1 hz)
    refine Homeomorph.isotopicThrough_iff.2 ⟨G, h0, h1, fun t => ?_⟩
    obtain ⟨k, hk, hkfix⟩ := hG t
    exact ⟨k, fun z hz => hkfix z (hmem 0 z hz) ((hout z).2 hz), hk⟩
  · rw [hh, hin _ z hz, wordStage, twistStage_pi]

/-- **The tripod turned, and the full turn of a hole.**  A symmetry `ρ` of the standard pair of
pants permutes the boundary circles cyclically and carries each leg of the standard tripod onto the
next one; and half twist after `ρ`, twice, after a full turn of the right hole, is isotopic to the
identity relative to the boundary circles. -/
theorem exists_tripodRotation_word :
    ∃ ρ : ℂ → ℂ, IsModelMap ρ 2 pantsHoles ∧
      ρ outerPoint = rightPoint ∧ ρ rightPoint = leftPoint ∧ ρ leftPoint = outerPoint ∧
      (∀ p ∈ vertices 2 pantsHoles,
        ρ '' segment ℝ (-Complex.I) p = segment ℝ (-Complex.I) (ρ p)) ∧
      ∃ w : ℂ ≃ₜ ℂ,
        Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 2 pantsHoles)ᶜ) w 1 ∧
        ∀ z ∈ holedDisc 2 pantsHoles,
          halfTwist (ρ (halfTwist (ρ (turn 1 (2 * Real.pi) (1 / 2) (3 / 5) z)))) = w z := by
  obtain ⟨ρ, hc, hb, hbo, ho, haxis, hκ, htri, -⟩ := exists_axialPantsRotation_eqOn_seamTriangle
  obtain ⟨h0, h1, h2, v0, v1, v2⟩ := image_circles_of_eqOn_boundaryTurn hκ
  have hcentre : -Complex.I ∈ seamTriangle ∧ seamTurn (-Complex.I) = -Complex.I := by
    refine ⟨⟨?_, ?_, ?_⟩, Complex.ext ?_ ?_⟩ <;> norm_num [seamTurn]
  obtain ⟨tO, tR, tL⟩ := points_mem_seamTriangle
  have hverts : ∀ p ∈ vertices 2 pantsHoles, p ∈ seamTriangle := by
    rw [PantsModel.vertices_eq]
    rintro _ (rfl | rfl | rfl) <;> assumption
  refine ⟨ρ, ⟨hc, hb, hbo, ho, fun C hC => ?_, ?_⟩, v0, v1, v2, fun p hp => ?_,
    exists_isotopic_word hc hb haxis hκ⟩
  · rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  · rw [PantsModel.vertices_eq]
    rintro _ (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  · rw [image_congr fun z hz =>
        htri (convex_seamTriangle.segment_subset hcentre.1 (hverts p hp) hz),
      seamTurn_image_segment, hcentre.2, htri (hverts p hp)]

end FurtherTheorems.MaximalMarkings
