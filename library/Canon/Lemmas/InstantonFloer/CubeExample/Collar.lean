/-
The homeomorphism from the model saddle to the collared saddle.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Profile
import Canon.Lemmas.InstantonFloer.CubeExample.Shift

/-!
# The homeomorphism of the collar

At every time the levels of the model saddle and of the collared one are curves `b² - a² = w` with
`w` proportional to `2 - s` or to its bend.  A radial map of the disc `s < 2` changes the factor
of proportionality and a map along the circles `s = const` bends the curves.

## Main definitions and results

* `InstantonFloer.CubeExample.radialStep`, `spin`: the two maps of the plane.
* `InstantonFloer.CubeExample.collarFamily`, `collarFamilyInv`, `isPlanarFamily_collarFamily`.
* `InstantonFloer.CubeExample.collarFamily_level`: levels go to levels.
-/

open Set Filter Topology

noncomputable section

namespace InstantonFloer.CubeExample

variable {c τ : ℝ} {z : ℝ × ℝ}

/-! ### The ratio of the two times -/

/-- The time of the model, clamped to `[-1, 1]`. -/
def modelTime (t : ℝ) : ℝ := max (-1) (min 1 (2 * t - 1))

/-- The ratio of the time of the model to the collared time. -/
def timeRatio (t : ℝ) : ℝ := if t = 1 / 2 then 1 else modelTime t / saddleTime t

/-- In `[0, 1]` the time of the model is `2 t - 1`. -/
theorem modelTime_of_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : modelTime t = 2 * t - 1 := by
  obtain ⟨h0, h1⟩ := h
  rw [modelTime, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The ratio is positive. -/
theorem timeRatio_pos (t : ℝ) : 0 < timeRatio t := by
  rw [timeRatio]
  split
  · exact one_pos
  · rename_i h
    rcases Ne.lt_or_gt h with h | h
    · exact div_pos_of_neg_of_neg
        (max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))) (saddleTime_neg h)
    · exact div_pos (lt_max_of_lt_right (lt_min one_pos (by linarith))) (saddleTime_pos h)

/-- The ratio times the collared time is the time of the model. -/
theorem timeRatio_mul (t : ℝ) : timeRatio t * saddleTime t = modelTime t := by
  rw [timeRatio]
  split
  · rename_i h
    subst h
    rw [saddleTime_of_sq_le (by norm_num), modelTime]
    norm_num
  · rename_i h
    exact div_mul_cancel₀ _ fun h0 => h (saddleTime_eq_zero h0)

/-- The ratio is continuous. -/
theorem continuous_timeRatio : Continuous timeRatio := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t (1 / 2) with rfl | h
  · refine (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with r hr
    obtain ⟨h1, h2⟩ := hr
    rw [timeRatio]
    split
    · rfl
    · rename_i hne
      rw [modelTime_of_mem ⟨by linarith, by linarith⟩, saddleTime_of_sq_le (by nlinarith),
        div_self]
      exact fun h0 => hne (by linarith)
  · have hm : Continuous modelTime := by
      unfold modelTime
      fun_prop
    refine (hm.continuousAt.div contDiff_saddleTime.continuous.continuousAt
      fun h0 => h (saddleTime_eq_zero h0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h] with r hr
    exact if_neg hr

/-! ### The radial step -/

/-- The distance of `s` below `2`. -/
def rimGap (z : ℝ × ℝ) : ℝ := max 0 (2 - planeSq z)

/-- The radial map that multiplies the ratio of `2 - s` to `s` by `c`. -/
def radialStep (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  √(2 / (2 - rimGap z + c * rimGap z)) • z

/-- The gap lies between `0` and `2`. -/
theorem rimGap_mem (z : ℝ × ℝ) : rimGap z ∈ Icc (0 : ℝ) 2 := by
  have : 0 ≤ planeSq z := by unfold planeSq; positivity
  exact ⟨le_max_left _ _, max_le zero_le_two (by linarith)⟩

/-- The denominator of the radial step is positive. -/
theorem radialStep_denom_pos (hc : 0 < c) (z : ℝ × ℝ) : 0 < 2 - rimGap z + c * rimGap z := by
  obtain ⟨h0, h2⟩ := rimGap_mem z
  rcases h2.eq_or_lt with h | h
  · rw [h]
    linarith
  · nlinarith

/-- From `s = 2` on the radial step fixes the point. -/
theorem radialStep_of_le (h : 2 ≤ planeSq z) : radialStep c z = z := by
  rw [radialStep, rimGap, max_eq_left (by linarith)]
  norm_num

/-- The squared radius after the radial step. -/
theorem planeSq_radialStep (hc : 0 < c) (h : planeSq z ≤ 2) :
    planeSq (radialStep c z) = 2 * planeSq z / (planeSq z + c * (2 - planeSq z)) := by
  have hd := radialStep_denom_pos hc z
  rw [radialStep]
  set k := √(2 / (2 - rimGap z + c * rimGap z)) with hk
  have hg : rimGap z = 2 - planeSq z := max_eq_right (by linarith)
  have e : planeSq (k • z) = k ^ 2 * planeSq z := by
    simp [planeSq, Prod.smul_fst, Prod.smul_snd]
    ring
  rw [e, hk, Real.sq_sqrt (by positivity), hg, sub_sub_cancel]
  ring

/-- The radial step keeps the open disc. -/
theorem planeSq_radialStep_lt (hc : 0 < c) (h : planeSq z < 2) :
    planeSq (radialStep c z) < 2 := by
  have hs : 0 ≤ planeSq z := by unfold planeSq; positivity
  rw [planeSq_radialStep hc h.le, div_lt_iff₀ (by nlinarith)]
  nlinarith

/-- The radial step with the inverse factor is the inverse. -/
theorem radialStep_radialStep (hc : 0 < c) (z : ℝ × ℝ) :
    radialStep c⁻¹ (radialStep c z) = z := by
  rcases le_or_gt 2 (planeSq z) with h | h
  · rw [radialStep_of_le h, radialStep_of_le h]
  have hd := radialStep_denom_pos hc z
  have hd' := radialStep_denom_pos (inv_pos.2 hc) (radialStep c z)
  have hg : rimGap z = 2 - planeSq z := max_eq_right (by linarith)
  have hg' : rimGap (radialStep c z) = 2 - planeSq (radialStep c z) :=
    max_eq_right (by linarith [planeSq_radialStep_lt hc h])
  have e : ∀ w : ℝ × ℝ, radialStep c⁻¹ w = √(2 / (2 - rimGap w + c⁻¹ * rimGap w)) • w := fun _ =>
    rfl
  rw [e, hg', planeSq_radialStep hc h.le]
  nth_rw 1 [radialStep]
  rw [smul_smul, ← Real.sqrt_mul', hg, sub_sub_cancel]
  · rw [hg, sub_sub_cancel] at hd
    convert one_smul ℝ z using 2
    rw [Real.sqrt_eq_one]
    set D := planeSq z + c * (2 - planeSq z) with hD
    have hden : 2 * planeSq z / D + c⁻¹ * (2 - 2 * planeSq z / D) = 4 / D := by
      have hc' := hc.ne'
      field_simp
      rw [hD]
      ring
    rw [hden]
    rw [show 2 - (2 - planeSq z) + c * (2 - planeSq z) = D by rw [hD]; ring]
    field_simp
    norm_num
  · positivity

/-- The radial step is continuous in the factor and the point, for positive factors. -/
theorem continuousAt_radialStep {x : ℝ × ℝ × ℝ} (hc : 0 < x.1) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => radialStep w.1 w.2) x := by
  have hg : Continuous fun w : ℝ × ℝ × ℝ => rimGap w.2 :=
    continuous_const.max (continuous_const.sub (continuous_planeSq.comp continuous_snd))
  exact ((continuousAt_const.div ((continuous_const.sub hg).add
    (continuous_fst.mul hg)).continuousAt (radialStep_denom_pos hc x.2).ne').sqrt).smul
      continuousAt_snd

/-! ### The step along the circles -/

/-- `w = b² - a²`. -/
def circleCoord (z : ℝ × ℝ) : ℝ := z.2 ^ 2 - z.1 ^ 2

/-- The coordinate along the circle, moved so that `p` goes to `q`. -/
def spinCoord (p q : ℝ) (z : ℝ × ℝ) : ℝ :=
  interp (max (planeSq z) 1) q (interpInv (max (planeSq z) 1) p (circleCoord z))

/-- A square root with the sign of `a`. -/
def signedRoot (a r : ℝ) : ℝ := if 0 ≤ a then √r else -√r

/-- The map of the plane that keeps `s` and moves `p` to `q` along the circles. -/
def spin (p q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (signedRoot z.1 ((planeSq z - spinCoord p q z) / 2),
    signedRoot z.2 ((planeSq z + spinCoord p q z) / 2))

variable {p q : ℝ}

/-- The admissible nodes at the point `z`: small, and equal where the circle is too small. -/
def SpinNodes (p q : ℝ) (z : ℝ × ℝ) : Prop :=
  |p| < 1 ∧ |q| < 1 ∧ (planeSq z ≤ 1 → p = q)

/-- The coordinate along the circle stays on the circle. -/
theorem abs_spinCoord_le (h : SpinNodes p q z) : |spinCoord p q z| ≤ planeSq z := by
  obtain ⟨hp, hq, he⟩ := h
  have hw : |circleCoord z| ≤ planeSq z := abs_le.2
    ⟨by unfold circleCoord planeSq; nlinarith [sq_nonneg z.2],
      by unfold circleCoord planeSq; nlinarith [sq_nonneg z.1]⟩
  rcases le_or_gt (planeSq z) 1 with hs | hs
  · rw [spinCoord, he hs, interp_interpInv (hq.trans_le (le_max_right _ _))]
    exact hw
  · have hS : max (planeSq z) 1 = planeSq z := max_eq_left hs.le
    rw [spinCoord, hS]
    set η := interpInv (planeSq z) p (circleCoord z) with hη
    have hp' : |p| < planeSq z := hp.trans hs
    have hq' : |q| < planeSq z := hq.trans hs
    have hη1 : |η| ≤ 1 := by
      rcases hw.eq_or_lt with h | h
      · exact (abs_interpInv_eq_one hp' h).le
      · exact (abs_interpInv_lt_one hp' h).le
    rcases hη1.eq_or_lt with h | h
    · rw [interp, h, sub_self, mul_zero, zero_add, abs_mul, h, mul_one,
        abs_of_pos ((abs_nonneg _).trans_lt hp')]
    · exact ((abs_interp_lt_iff hq').2 h).le

/-- A circle point on an axis keeps its coordinate. -/
theorem spinCoord_of_eq (h : SpinNodes p q z) (hz : |circleCoord z| = planeSq z) :
    spinCoord p q z = circleCoord z := by
  obtain ⟨hp, hq, he⟩ := h
  rcases le_or_gt (planeSq z) 1 with hs | hs
  · rw [spinCoord, he hs, interp_interpInv (hq.trans_le (le_max_right _ _))]
  · have hS : max (planeSq z) 1 = planeSq z := max_eq_left hs.le
    rw [spinCoord, hS]
    have h1 := abs_interpInv_eq_one (hp.trans hs) hz
    have h2 := interp_interpInv (hp.trans hs) (circleCoord z)
    rw [interp, h1, sub_self, mul_zero, zero_add] at h2 ⊢
    exact h2

/-- Where the nodes agree nothing moves. -/
theorem spin_self (hp : |p| < 1) (z : ℝ × ℝ) : spin p p z = z := by
  have e : spinCoord p p z = circleCoord z :=
    interp_interpInv (hp.trans_le (le_max_right _ _)) _
  have root : ∀ a : ℝ, signedRoot a (a ^ 2) = a := fun a => by
    rw [signedRoot, Real.sqrt_sq_eq_abs]
    split <;> rename_i h
    · exact abs_of_nonneg h
    · rw [abs_of_neg (not_le.1 h), neg_neg]
  rw [spin, e]
  exact Prod.ext ((congrArg (signedRoot z.1) (by unfold planeSq circleCoord; ring)).trans (root _))
    ((congrArg (signedRoot z.2) (by unfold planeSq circleCoord; ring)).trans (root _))

/-- The squares of the coordinates after the step. -/
theorem sq_spin (h : SpinNodes p q z) :
    (spin p q z).1 ^ 2 = (planeSq z - spinCoord p q z) / 2 ∧
      (spin p q z).2 ^ 2 = (planeSq z + spinCoord p q z) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_spinCoord_le h)
  have root : ∀ a r : ℝ, 0 ≤ r → signedRoot a r ^ 2 = r := fun a r hr => by
    rw [signedRoot]
    split <;> simp [Real.sq_sqrt hr]
  exact ⟨root _ _ (by linarith), root _ _ (by linarith)⟩

/-- The step keeps `s` and gives the circle the moved coordinate. -/
theorem planeSq_spin (h : SpinNodes p q z) :
    planeSq (spin p q z) = planeSq z ∧ circleCoord (spin p q z) = spinCoord p q z := by
  obtain ⟨h1, h2⟩ := sq_spin h
  unfold planeSq circleCoord at *
  constructor <;> linarith

/-- The step with the nodes exchanged is the inverse. -/
theorem spin_spin (h : SpinNodes p q z) : spin q p (spin p q z) = z := by
  obtain ⟨hs, hw⟩ := planeSq_spin h
  have e : spinCoord q p (spin p q z) = circleCoord z := by
    rw [spinCoord, hs, hw, spinCoord, interpInv_interp (h.2.1.trans_le (le_max_right _ _)),
      interp_interpInv (h.1.trans_le (le_max_right _ _))]
  have hback : ∀ a r : ℝ, 0 ≤ r → (r = 0 → a = 0) → signedRoot (signedRoot a r) (a ^ 2) = a := by
    intro a r hr h0
    rw [signedRoot, signedRoot, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 a with ha | ha
    · rw [if_pos ha, if_pos (Real.sqrt_nonneg _), abs_of_nonneg ha]
    · have hr0 : 0 < √r := Real.sqrt_pos.2 (hr.lt_of_ne fun h => ha.ne (h0 h.symm))
      rw [if_neg ha.not_ge, if_neg (by linarith), abs_of_neg ha, neg_neg]
  obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_spinCoord_le h)
  have hswap : SpinNodes q p (spin p q z) := ⟨h.2.1, h.1, fun hle => (h.2.2 (hs ▸ hle)).symm⟩
  -- at a vanishing coordinate the circle point is on an axis
  have hzero : ∀ σ : ℝ, σ ^ 2 = 1 → spinCoord p q z = σ * planeSq z →
      circleCoord z = σ * planeSq z := by
    intro σ hσ hc
    have habs : |circleCoord (spin p q z)| = planeSq (spin p q z) := by
      have hσ1 : |σ| = 1 := by rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
      have hs0 : 0 ≤ planeSq z := by unfold planeSq; positivity
      rw [hw, hs, hc, abs_mul, hσ1, one_mul, abs_of_nonneg hs0]
    have := spinCoord_of_eq hswap habs
    rw [e, hw, hc] at this
    exact this
  refine Prod.ext ?_ ?_
  · have he : (planeSq (spin p q z) - spinCoord q p (spin p q z)) / 2 = z.1 ^ 2 := by
      rw [hs, e]
      unfold planeSq circleCoord
      ring
    show signedRoot (signedRoot z.1 _) _ = z.1
    rw [he]
    refine hback _ _ (by linarith) fun h0 => ?_
    have := hzero 1 (one_pow 2) (by linarith)
    unfold circleCoord planeSq at this
    nlinarith
  · have he : (planeSq (spin p q z) + spinCoord q p (spin p q z)) / 2 = z.2 ^ 2 := by
      rw [hs, e]
      unfold planeSq circleCoord
      ring
    show signedRoot (signedRoot z.2 _) _ = z.2
    rw [he]
    refine hback _ _ (by linarith) fun h0 => ?_
    have := hzero (-1) (by norm_num) (by linarith)
    unfold circleCoord planeSq at this
    nlinarith

/-- The step is continuous in the nodes and the point, where these are admissible. -/
theorem continuous_spin {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {h : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hn : ∀ x, SpinNodes (f x) (g x) (h x)) : Continuous fun x => spin (f x) (g x) (h x) := by
  have hS : Continuous fun x => max (planeSq (h x)) 1 :=
    (continuous_planeSq.comp hh).max continuous_const
  have hw : Continuous fun x => circleCoord (h x) := (hh.snd.pow 2).sub (hh.fst.pow 2)
  have hη : Continuous fun x =>
      interpInv (max (planeSq (h x)) 1) (f x) (circleCoord (h x)) := by
    refine Continuous.div (((hw.sub hf).mul hS).add (hf.mul (hw.sub hf).abs))
      ((hS.pow 2).sub (hf.pow 2)) fun x => ?_
    exact (interp_denom_pos ((hn x).1.trans_le (le_max_right _ _))).ne'
  have hc : Continuous fun x => spinCoord (f x) (g x) (h x) :=
    (hg.mul (continuous_const.sub hη.abs)).add (hS.mul hη)
  have hp := continuous_planeSq.comp hh
  refine Continuous.prodMk ?_ ?_
  · refine continuous_if_le continuous_const hh.fst ?_ ?_ fun x hx => ?_
    · exact (((hp.sub hc).div_const 2).sqrt).continuousOn
    · exact (((hp.sub hc).div_const 2).sqrt.neg).continuousOn
    · have e := spinCoord_of_eq (hn x) (by
        unfold circleCoord planeSq
        rw [← hx, abs_of_nonneg (by nlinarith [sq_nonneg (h x).2])]
        ring)
      have : planeSq (h x) - spinCoord (f x) (g x) (h x) = 0 := by
        rw [e]
        unfold circleCoord planeSq
        rw [← hx]
        ring
      rw [this]
      simp
  · refine continuous_if_le continuous_const hh.snd ?_ ?_ fun x hx => ?_
    · exact (((hp.add hc).div_const 2).sqrt).continuousOn
    · exact (((hp.add hc).div_const 2).sqrt.neg).continuousOn
    · have e := spinCoord_of_eq (hn x) (by
        unfold circleCoord planeSq
        rw [← hx, abs_of_nonpos (by nlinarith [sq_nonneg (h x).1])]
        ring)
      have : planeSq (h x) + spinCoord (f x) (g x) (h x) = 0 := by
        rw [e]
        unfold circleCoord planeSq
        rw [← hx]
        ring
      rw [this]
      simp

/-! ### The family -/

/-- The weight of a fibre coordinate. -/
def fibreWeight (η : ℝ) : ℝ := max 0 (1 - |η|)

/-- The node that the step along the circles moves. -/
def nodeFrom (t : ℝ) (z : ℝ × ℝ) : ℝ := saddleTime t / 2 * min 1 (2 * rimGap z)

/-- The node to which it moves it. -/
def nodeTo (t η : ℝ) (z : ℝ × ℝ) : ℝ :=
  nodeFrom t z +
    fibreWeight η * (saddleTime t * bend (min (1 / 2) (rimGap z)) - nodeFrom t z)

/-- The planar family of the collar. -/
def collarFamily (t η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  spin (nodeFrom t (radialStep (1 + (timeRatio t - 1) * fibreWeight η) z))
    (nodeTo t η (radialStep (1 + (timeRatio t - 1) * fibreWeight η) z))
    (radialStep (1 + (timeRatio t - 1) * fibreWeight η) z)

/-- Its inverse family. -/
def collarFamilyInv (t η : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  radialStep (1 + (timeRatio t - 1) * fibreWeight η)⁻¹ (spin (nodeTo t η z) (nodeFrom t z) z)

/-- The weight lies in `[0, 1]`. -/
theorem fibreWeight_mem (η : ℝ) : fibreWeight η ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg η])⟩

/-- The radial factor is positive. -/
theorem radialFactor_pos (t η : ℝ) : 0 < 1 + (timeRatio t - 1) * fibreWeight η := by
  obtain ⟨h0, h1⟩ := fibreWeight_mem η
  rcases h1.eq_or_lt with h | h
  · rw [h]
    linarith [timeRatio_pos t]
  · nlinarith [timeRatio_pos t]

/-- The node in terms of the clamped gap. -/
theorem nodeFrom_eq (t : ℝ) (z : ℝ × ℝ) :
    nodeFrom t z = saddleTime t * min (1 / 2) (rimGap z) := by
  rw [nodeFrom]
  rcases le_or_gt (1 / 2) (rimGap z) with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]
    ring
  · rw [min_eq_right (by linarith), min_eq_right h.le]
    ring

/-- The nodes are admissible. -/
theorem spinNodes_collar (t η : ℝ) (z : ℝ × ℝ) : SpinNodes (nodeFrom t z) (nodeTo t η z) z := by
  obtain ⟨h0, h1⟩ := fibreWeight_mem η
  obtain ⟨g0, g2⟩ := rimGap_mem z
  have hκ := abs_saddleTime_le t
  have hu1 : min (1 / 2) (rimGap z) ≤ 1 / 2 := min_le_left _ _
  have hu0 : (0 : ℝ) ≤ min (1 / 2) (rimGap z) := le_min (by norm_num) g0
  have hb0 := bend_nonneg (min (1 / 2) (rimGap z))
  have hb1 := (bend_le (min (1 / 2) (rimGap z))).trans (max_le hu1 (by norm_num))
  rw [nodeTo, nodeFrom_eq]
  obtain ⟨k0, k1⟩ := abs_le.1 hκ
  refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, abs_lt.2 ⟨?_, ?_⟩, fun hs => ?_⟩
  · nlinarith [mul_nonneg h0 hb0, mul_nonneg (sub_nonneg.2 h1) hu0]
  · nlinarith [mul_nonneg h0 hb0, mul_nonneg (sub_nonneg.2 h1) hu0]
  · have hg : 1 / 2 ≤ rimGap z := le_trans (by linarith) (le_max_right _ _)
    rw [min_eq_left hg, bend_of_ge le_rfl]
    ring

/-- The family at the rim and at the ends of the fibre is trivial, and so is its inverse. -/
theorem collarFamily_eq_self {t η : ℝ} {z : ℝ × ℝ} (h : 2 ≤ planeSq z ∨ |η| = 1) :
    collarFamily t η z = z ∧ collarFamilyInv t η z = z := by
  have hnode : nodeTo t η z = nodeFrom t z := by
    rcases h with h | h
    · rw [nodeTo, nodeFrom_eq, show rimGap z = 0 from max_eq_left (by linarith),
        min_eq_right (by norm_num), bend_of_le (by norm_num)]
      ring
    · rw [nodeTo, fibreWeight, h]
      simp
  have hrad : radialStep (1 + (timeRatio t - 1) * fibreWeight η) z = z ∧
      radialStep (1 + (timeRatio t - 1) * fibreWeight η)⁻¹ z = z := by
    rcases h with h | h
    · exact ⟨radialStep_of_le h, radialStep_of_le h⟩
    · rw [fibreWeight, h]
      simp [radialStep]
  have hp := (spinNodes_collar t η z).1
  constructor
  · rw [collarFamily, hrad.1, hnode, spin_self hp]
  · rw [collarFamilyInv, hnode, spin_self hp, hrad.2]

/-- The nodes depend on `s` only. -/
theorem node_spin {t η : ℝ} {z : ℝ × ℝ} {z' : ℝ × ℝ} (h : planeSq z' = planeSq z) :
    nodeFrom t z' = nodeFrom t z ∧ nodeTo t η z' = nodeTo t η z := by
  have e : rimGap z' = rimGap z := by rw [rimGap, rimGap, h]
  constructor <;> simp only [nodeFrom, nodeTo, e]

/-- The clamped gap is continuous. -/
theorem continuous_rimGap : Continuous rimGap :=
  continuous_const.max (continuous_const.sub continuous_planeSq)

/-- The family and its inverse are continuous. -/
theorem continuous_collarFamily :
    Continuous (fun x : ℝ × ℝ × ℝ × ℝ => collarFamily x.1 x.2.1 x.2.2) ∧
      Continuous fun x : ℝ × ℝ × ℝ × ℝ => collarFamilyInv x.1 x.2.1 x.2.2 := by
  have hκ : Continuous fun x : ℝ × ℝ × ℝ × ℝ => saddleTime x.1 :=
    contDiff_saddleTime.continuous.comp continuous_fst
  have hw : Continuous fun x : ℝ × ℝ × ℝ × ℝ => fibreWeight x.2.1 :=
    continuous_const.max (continuous_const.sub (continuous_fst.comp continuous_snd).abs)
  have hc : Continuous fun x : ℝ × ℝ × ℝ × ℝ => 1 + (timeRatio x.1 - 1) * fibreWeight x.2.1 :=
    continuous_const.add (((continuous_timeRatio.comp continuous_fst).sub continuous_const).mul hw)
  have node : ∀ {h : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ}, Continuous h →
      Continuous (fun x => nodeFrom x.1 (h x)) ∧ Continuous fun x => nodeTo x.1 x.2.1 (h x) := by
    intro h hh
    have hu := continuous_rimGap.comp hh
    have h1 : Continuous fun x => nodeFrom x.1 (h x) :=
      (hκ.div_const 2).mul (continuous_const.min (continuous_const.mul hu))
    exact ⟨h1, h1.add (hw.mul ((hκ.mul (contDiff_bend.continuous.comp
      (continuous_const.min hu))).sub h1))⟩
  constructor
  · have hz : Continuous fun x : ℝ × ℝ × ℝ × ℝ =>
        radialStep (1 + (timeRatio x.1 - 1) * fibreWeight x.2.1) x.2.2 :=
      continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := fun w : ℝ × ℝ × ℝ => radialStep w.1 w.2)
          (f := fun x : ℝ × ℝ × ℝ × ℝ => (1 + (timeRatio x.1 - 1) * fibreWeight x.2.1, x.2.2))
          (continuousAt_radialStep (radialFactor_pos x.1 x.2.1))
          (hc.prodMk (continuous_snd.comp continuous_snd)).continuousAt
    exact continuous_spin (node hz).1 (node hz).2 hz fun x => spinNodes_collar _ _ _
  · have hz : Continuous fun x : ℝ × ℝ × ℝ × ℝ => x.2.2 := continuous_snd.comp continuous_snd
    have hs := continuous_spin (node hz).2 (node hz).1 hz fun x =>
      ⟨(spinNodes_collar x.1 x.2.1 x.2.2).2.1, (spinNodes_collar x.1 x.2.1 x.2.2).1,
        fun h => ((spinNodes_collar x.1 x.2.1 x.2.2).2.2 h).symm⟩
    exact continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := fun w : ℝ × ℝ × ℝ => radialStep w.1 w.2)
        (f := fun x : ℝ × ℝ × ℝ × ℝ => ((1 + (timeRatio x.1 - 1) * fibreWeight x.2.1)⁻¹,
          spin (nodeTo x.1 x.2.1 x.2.2) (nodeFrom x.1 x.2.2) x.2.2))
        (continuousAt_radialStep (inv_pos.2 (radialFactor_pos x.1 x.2.1)))
        ((hc.inv₀ fun y => (radialFactor_pos y.1 y.2.1).ne').prodMk hs).continuousAt

/-- **The family of the collar is a planar family with its inverse.** -/
theorem isPlanarFamily_collarFamily :
    IsPlanarFamily collarFamily collarFamilyInv ∧ IsPlanarFamily collarFamilyInv collarFamily := by
  have swap : ∀ t η z, SpinNodes (nodeTo t η z) (nodeFrom t z) z := fun t η z =>
    ⟨(spinNodes_collar t η z).2.1, (spinNodes_collar t η z).1,
      fun h => ((spinNodes_collar t η z).2.2 h).symm⟩
  refine ⟨⟨continuous_collarFamily.1, fun t η z h => (collarFamily_eq_self (Or.inl h)).1,
      fun t η z h => (collarFamily_eq_self (Or.inr h)).1, fun t η z h => ?_, fun t η z => ?_⟩,
    ⟨continuous_collarFamily.2, fun t η z h => (collarFamily_eq_self (Or.inl h)).2,
      fun t η z h => (collarFamily_eq_self (Or.inr h)).2, fun t η z h => ?_, fun t η z => ?_⟩⟩
  · rw [collarFamily, (planeSq_spin (spinNodes_collar _ _ _)).1]
    exact planeSq_radialStep_lt (radialFactor_pos t η) h
  · set z₁ := radialStep (1 + (timeRatio t - 1) * fibreWeight η) z with hz₁
    have hs := (planeSq_spin (spinNodes_collar t η z₁)).1
    rw [collarFamilyInv, collarFamily, ← hz₁, (node_spin (η := η) hs).1, (node_spin hs).2,
      spin_spin (spinNodes_collar t η z₁), hz₁, radialStep_radialStep (radialFactor_pos t η)]
  · rw [collarFamilyInv]
    refine planeSq_radialStep_lt (inv_pos.2 (radialFactor_pos t η)) ?_
    rwa [(planeSq_spin (swap t η z)).1]
  · have hr := radialStep_radialStep (inv_pos.2 (radialFactor_pos t η))
      (spin (nodeTo t η z) (nodeFrom t z) z)
    rw [inv_inv] at hr
    have hs := (planeSq_spin (swap t η z)).1
    rw [collarFamily, collarFamilyInv, hr, (node_spin (η := η) hs).1, (node_spin hs).2,
      spin_spin (swap t η z)]

/-- **Levels go to levels.**  At the fibre coordinate `0` the level of the model goes to the level
of the collared saddle. -/
theorem collarFamily_level (t : ℝ) {z : ℝ × ℝ} (h : planeSq z < 2) :
    circleCoord z = modelTime t * (2 - planeSq z) ↔
      circleCoord (collarFamily t 0 z) =
        saddleTime t * bend (2 - planeSq (collarFamily t 0 z)) := by
  have hw : fibreWeight 0 = 1 := by simp [fibreWeight]
  have hc := timeRatio_pos t
  set z₁ := radialStep (timeRatio t) z with hz₁
  have e : collarFamily t 0 z = spin (nodeFrom t z₁) (nodeTo t 0 z₁) z₁ := by
    rw [collarFamily, hw, mul_one, add_sub_cancel, hz₁]
  have hn := spinNodes_collar t 0 z₁
  obtain ⟨hs, hc'⟩ := planeSq_spin hn
  rw [e, hc', hs]
  -- the radial step changes the ratio
  have h1 := planeSq_radialStep_lt hc h
  have hsq := planeSq_radialStep hc h.le
  have hs0 : 0 ≤ planeSq z := by unfold planeSq; positivity
  have hd : 0 < planeSq z + timeRatio t * (2 - planeSq z) := by nlinarith
  have hcoord : circleCoord z₁ = circleCoord z * (2 / (planeSq z + timeRatio t * (2 - planeSq z))) := by
    rw [hz₁, radialStep, show rimGap z = 2 - planeSq z from max_eq_right (by linarith),
      sub_sub_cancel]
    simp only [circleCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hlev : circleCoord z = modelTime t * (2 - planeSq z) ↔
      circleCoord z₁ = saddleTime t * (2 - planeSq z₁) := by
    rw [hcoord, hz₁, hsq, ← timeRatio_mul t]
    constructor <;> intro hh
    · rw [hh]
      field_simp
      ring
    · field_simp at hh
      linarith
  rw [hlev]
  -- the step along the circles
  have hu : rimGap z₁ = 2 - planeSq z₁ := max_eq_right (by linarith)
  rcases le_or_gt (1 / 2) (2 - planeSq z₁) with hge | hlt
  · have hsame : nodeTo t 0 z₁ = nodeFrom t z₁ := by
      rw [nodeTo, nodeFrom_eq, hu, min_eq_left hge, bend_of_ge le_rfl]
      ring
    rw [bend_of_ge hge, spinCoord, hsame, interp_interpInv (hn.1.trans_le (le_max_right _ _))]
  · have hfrom : nodeFrom t z₁ = saddleTime t * (2 - planeSq z₁) := by
      rw [nodeFrom_eq, hu, min_eq_right hlt.le]
    have hto : nodeTo t 0 z₁ = saddleTime t * bend (2 - planeSq z₁) := by
      rw [nodeTo, hw, hu, min_eq_right hlt.le]
      ring
    have hS : ∀ r, |r| < 1 → |r| < max (planeSq z₁) 1 := fun r hr => hr.trans_le (le_max_right _ _)
    rw [← hto, ← hfrom, spinCoord]
    constructor <;> intro hh
    · rw [hh]
      simp [interpInv, interp]
    · have h0 : interpInv (max (planeSq z₁) 1) (nodeFrom t z₁) (circleCoord z₁) = 0 := by
        have h2 := congrArg (interpInv (max (planeSq z₁) 1) (nodeTo t 0 z₁)) hh
        rw [interpInv_interp (hS _ hn.2.1)] at h2
        rw [h2]
        simp [interpInv]
      have h3 := interp_interpInv (hS _ hn.1) (circleCoord z₁)
      rw [h0] at h3
      rw [← h3]
      simp [interp]

end InstantonFloer.CubeExample
