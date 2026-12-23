/-
A closed band that runs once through a given 1-handle and once through a small new one.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.GluedBand
import Canon.Lemmas.FurtherNotions.KirbySlide.NearbyHandle
import Canon.Lemmas.Skein.OpensRestrict

/-!
# A pair of handles joined by a band

Let the standard handle `i` at the height `Z` be a 1-handle of a region `R`. In the coordinates
`standardFoot i Z b` at its two feet, one map `plug σ d T ε e` describes a small ball on the ray of
slope `d` at the distance `2 ^ T`, and the two images of that ball are the feet of a second
1-handle `plugFoot i Z σ d T ε e`. The parts of the rays of slopes near `d` between the two balls
are two strips, and together with the two handles they make a closed band
`gluedBand R x₀ (plugStrip i Z σ d T ε)`.

## Main statements

* `Region.IsPlugged`: the region has both handles, and no other feet come near.
* `Region.IsPlugged.exists_runsOnce_standardFoot`, `Region.IsPlugged.exists_runsOnce_plugFoot`: the
  band runs once through each of the handles.
* `Region.IsPlugged.gluedBand_eq_cableChart`: near the standard handle the band is a straight one in
  the coordinates of the cable through the handle.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The attaching map of a small new handle over the feet of the standard handle `i` at the height
`Z`. -/
def plugFoot (i : ℕ) (Z σ d T ε e : ℝ) : AttachingMap :=
  fun b w => standardFoot i Z b (plug σ d T ε e w)

/-- The strip from the foot `b` of the standard handle to that of the new one. -/
def plugStrip (i : ℕ) (Z σ d T ε : ℝ) (b : Bool) (p : ℝ × ℝ) : Space :=
  standardFoot i Z b (radialPoint σ ((d, ε * (widthClamp 1 p.2 / 2)), 2 * T * p.1))

/-- The slopes of the strip are less than one. -/
theorem abs_widthClamp_div_lt (t : ℝ) : |widthClamp 1 t / 2| < 1 := by
  rw [abs_div, abs_two, div_lt_one two_pos]
  exact (abs_widthClamp_lt one_pos t).trans_eq (by norm_num)

/-- The clamp does not change the values in `[-1, 1]`. -/
theorem widthClamp_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : widthClamp 1 t = t :=
  widthClamp_of_abs_le one_pos (by linarith)

/-- The strips are smooth. -/
theorem contDiff_plugStrip (i : ℕ) (Z σ d T ε : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (plugStrip i Z σ d T ε b) :=
  (contDiff_standardFoot i Z b).comp ((contDiff_radialPoint σ).comp
    ((contDiff_const.prodMk (contDiff_const.mul (((contDiff_widthClamp 1).comp
      contDiff_snd).div_const 2))).prodMk (contDiff_const.mul contDiff_fst)))

namespace Region

/-- The region has the standard handle `i` at the height `Z` and a small new handle over its feet as
1-handles, and no other feet over them. -/
structure IsPlugged (R : Region) (i : ℕ) (Z σ d T ε e : ℝ) : Prop where
  sq_sigma : σ ^ 2 = 1
  sq_e : e ^ 2 = 1
  one_lt : 1 < T
  pos : 0 < ε
  lt_two : T + ε < 2
  mem_feet : standardFoot i Z ∈ R.feet
  plugFoot_mem_feet : plugFoot i Z σ d T ε e ∈ R.feet
  two_lt_norm : ∀ w ∈ closedBall (0 : Space) 2, 2 < ‖plug σ d T ε e w‖
  norm_lt_four : ∀ w ∈ closedBall (0 : Space) 2, ‖plug σ d T ε e w‖ < 4
  mem_carrier : ∀ b v, 0 < σ * v 2 → ‖v‖ < 4 → standardFoot i Z b v ∈ R.carrier
  eq_or_eq : ∀ b v, 0 < σ * v 2 → ‖v‖ < 4 → ∀ ψ ∈ R.feet, ∀ (c : Bool),
    ∀ w ∈ closedBall (0 : Space) 2, ψ c w = standardFoot i Z b v →
      ψ = standardFoot i Z ∨ ψ = plugFoot i Z σ d T ε e

namespace IsPlugged

variable {R : Region} {i : ℕ} {Z σ d T ε e : ℝ} (h : R.IsPlugged i Z σ d T ε e)

include h

/-- The two handles are different. -/
theorem ne : standardFoot i Z ≠ plugFoot i Z σ d T ε e := fun h1 => by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  have h2 := standardFoot_injective i Z false (congrFun₂ h1 false 0)
  have h3 := h.two_lt_norm 0 h0
  rw [← h2, norm_zero] at h3
  linarith

/-- Points of the rays up to the new foot have a distance less than `4`. -/
theorem norm_radialPoint_lt {q : (ℝ × ℝ) × ℝ} (hq : q.2 < T + ε) : ‖radialPoint σ q‖ < 4 := by
  rw [norm_radialPoint h.sq_sigma, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
    Real.rpow_lt_rpow_left_iff one_lt_two]
  linarith [h.lt_two]

/-- Points of the rays lie over the foot. -/
theorem mul_radialPoint_pos (q : (ℝ × ℝ) × ℝ) : 0 < σ * radialPoint σ q 2 := by
  rw [mul_radialPoint_apply_two h.sq_sigma]
  exact div_pos (by positivity) (slant_pos _)

omit h in
/-- The points of the rays that enter the new foot are not moved by `press`. -/
theorem quarter_le {y u : ℝ} (hy : |y| < 1) (hu : -1 ≤ u) : 1 / 4 ≤ 2 ^ u / slant (0, y) := by
  have h1 : slant (0, y) ≤ 2 := by
    refine Real.sqrt_le_iff.2 ⟨two_pos.le, ?_⟩
    have := (sq_lt_one_iff_abs_lt_one y).2 hy
    simp only
    linarith
  have h2 : (1 / 2 : ℝ) ≤ 2 ^ u := by
    calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 2 ^ u := Real.rpow_le_rpow_of_exponent_le one_le_two hu
  rw [div_le_div_iff₀ (by norm_num) (slant_pos _)]
  linarith

/-- The points of the rays over the feet that lie in feet. -/
theorem eq_of_apply_eq {y u : ℝ} (hy : |y| < 1) (hu : u < T + ε) {ψ : AttachingMap}
    (hψ : ψ ∈ R.feet) {b c : Bool} {w : Space} (hw : w ∈ closedBall (0 : Space) 2)
    (e1 : ψ c w = standardFoot i Z b (radialPoint σ ((d, ε * y), u))) : c = b ∧
      (ψ = standardFoot i Z ∧ w = radialPoint σ ((d, ε * y), u) ∨
        ψ = plugFoot i Z σ d T ε e ∧ w = radialPoint (-1) ((0, y), (T - u) / ε)) := by
  have h4 := h.norm_radialPoint_lt (q := ((d, ε * y), u)) hu
  have h4' := (PiLp.norm_apply_le (radialPoint σ ((d, ε * y), u)) 0).trans_lt h4
  obtain rfl | rfl := h.eq_or_eq b _ (h.mul_radialPoint_pos _) h4 ψ hψ c w hw e1
  · obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hw 0).trans (by norm_num))
      h4' (congrArg (fun p : Space => p 0) e1)
    exact ⟨rfl, Or.inl ⟨rfl, standardFoot_injective _ _ _ e1⟩⟩
  · obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero
      ((PiLp.norm_apply_le _ 0).trans (h.norm_lt_four w hw).le) h4'
      (congrArg (fun p : Space => p 0) e1)
    refine ⟨rfl, Or.inr ⟨rfl, injective_plug (d := d) (T := T) h.sq_sigma h.pos.ne' h.sq_e ?_⟩⟩
    have hu' : -1 ≤ (T - u) / ε := by
      rw [le_div_iff₀ h.pos]
      linarith
    rw [plug_radialPoint (quarter_le hy hu'), standardFoot_injective _ _ _ e1,
      mul_div_cancel₀ _ h.pos.ne', sub_sub_cancel]

/-- The strips have injective differentials. -/
theorem injective_fderiv_plugStrip (b : Bool) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    Injective (fderiv ℝ (plugStrip i Z σ d T ε b) (s, t)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => ((d, ε * (p.2 / 2)), 2 * T * p.1)
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    fun_prop
  have he : plugStrip i Z σ d T ε b =ᶠ[𝓝 (s, t)] standardFoot i Z b ∘ radialPoint σ ∘ g := by
    have ho : IsOpen {p : ℝ × ℝ | |p.2| < 1 + 1 / 2} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    filter_upwards [ho.mem_nhds (show |t| < 1 + 1 / 2 by linarith)] with p hp
    simp only [plugStrip, widthClamp_of_abs_le one_pos (le_of_lt hp), comp_apply, g]
  have h1 : Injective (fderiv ℝ g (s, t)) := by
    have hk : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.2 / (2 * T), 2 * (q.1.2 / ε)) := by fun_prop
    refine injective_fderiv_of_leftInverse (hg.differentiable hn _) (hk.differentiable hn _)
      (Filter.Eventually.of_forall fun p => ?_)
    have hT := h.one_lt
    have hε := h.pos
    refine Prod.ext ?_ ?_
    · simp only [g]
      field_simp
    · simp only [g]
      field_simp
  rw [he.fderiv_eq, fderiv_comp _ ((contDiff_standardFoot i Z b).differentiable hn _)
    (((contDiff_radialPoint σ).differentiable hn _).comp _ (hg.differentiable hn _)),
    fderiv_comp _ ((contDiff_radialPoint σ).differentiable hn _) (hg.differentiable hn _),
    fderiv_standardFoot]
  exact (injective_footLinear b).comp ((injective_fderiv_radialPoint h.sq_sigma _).comp h1)

/-- The strips between the feet fit together to a closed band. -/
theorem isStripPair : R.IsStripPair (ε / 4) (plugStrip i Z σ d T ε) := by
  have hT := h.one_lt
  have hε := h.pos
  have h2 := h.lt_two
  have hσ := h.sq_sigma
  have hσ' : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hTε : T * ε < 2 * ε := by nlinarith
  have hy := abs_widthClamp_div_lt
  have hy' : ∀ {t t' : ℝ}, |t| ≤ 1 → |t'| ≤ 1 → widthClamp 1 t / 2 = widthClamp 1 t' / 2 → t = t' :=
    fun ht ht' e1 => by
      rw [widthClamp_one_of_abs_le ht, widthClamp_one_of_abs_le ht'] at e1
      linarith
  refine ⟨by positivity, by linarith, contDiff_plugStrip i Z σ d T ε,
    fun b s _ t ht => h.injective_fderiv_plugStrip b s ht, fun b s hs t => ?_, fun b s t hs => ?_,
    fun b s t hs => ?_, fun b c s hs s' hs' t t' ht ht' hr => ?_⟩
  · have hu : 2 * T * s < T + ε := by nlinarith [hs.2]
    have hu' : -1 < 2 * T * s := by nlinarith [hs.1]
    refine ⟨h.mem_carrier b _ (h.mul_radialPoint_pos _) (h.norm_radialPoint_lt hu), fun hm => ?_⟩
    simp only [mem_iUnion] at hm
    obtain ⟨ψ, hψ, c, w, hw, e1⟩ := hm
    have hle : ∀ r : ℝ, -1 < r → ¬(2 : ℝ) ^ r ≤ 1 / 2 := fun r hr => by
      rw [one_div, ← Real.rpow_neg_one, Real.rpow_le_rpow_left_iff one_lt_two]
      exact hr.not_ge
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h.eq_of_apply_eq (hy t) hu hψ
      (mem_closedBall_zero_iff.2 (hw.trans (by norm_num))) e1
    · rw [norm_radialPoint hσ] at hw
      exact hle _ hu' hw
    · rw [norm_radialPoint hσ'] at hw
      refine hle _ ?_ hw
      rw [lt_div_iff₀ hε]
      linarith
  · have hu : |2 * T * s| < 1 := by
      rw [abs_lt] at hs ⊢
      constructor <;> nlinarith
    refine Or.inr ⟨_, h.mem_feet, b, _, (radialPoint_mem_shell_iff hσ
      (q := ((d, ε * (widthClamp 1 t / 2)), 2 * T * s))).2 hu, rfl, ?_⟩
    rw [invert_radialPoint hσ, plugStrip, mul_neg]
  · have hu : |(T - 2 * T * s) / ε| < 1 := by
      rw [abs_div, abs_of_pos hε, div_lt_one hε]
      rw [abs_lt] at hs ⊢
      constructor <;> nlinarith
    have hu' := abs_lt.1 hu
    refine Or.inr ⟨_, h.plugFoot_mem_feet, b, _, (radialPoint_mem_shell_iff hσ'
      (q := ((0, widthClamp 1 t / 2), (T - 2 * T * s) / ε))).2 hu, ?_, ?_⟩
    · rw [plugFoot, plug_radialPoint (quarter_le (hy t) hu'.1.le), mul_div_cancel₀ _ hε.ne',
        sub_sub_cancel, plugStrip]
    · rw [invert_radialPoint hσ', plugFoot, plug_radialPoint (quarter_le (hy t) (by linarith)),
        mul_neg, mul_div_cancel₀ _ hε.ne', plugStrip]
      congr 3
      ring
  · have hu : ∀ {s}, s ∈ Icc (0 : ℝ) (1 / 2) → 0 ≤ 2 * T * s ∧ 2 * T * s ≤ T := fun hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hT0 : (2 * T) ≠ 0 := by positivity
    have hu1 := hu hs
    have hu2 := hu hs'
    obtain e1 | ⟨ψ, hψ, b', w, hw, e1, e2⟩ := hr
    · have k1 := (PiLp.norm_apply_le _ 0).trans_lt (h.norm_radialPoint_lt
        (q := ((d, ε * (widthClamp 1 t / 2)), 2 * T * s)) (show 2 * T * s < T + ε by linarith))
      have k2 := (PiLp.norm_apply_le _ 0).trans_lt (h.norm_radialPoint_lt
        (q := ((d, ε * (widthClamp 1 t' / 2)), 2 * T * s')) (show 2 * T * s' < T + ε by linarith))
      obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero k1.le k2 (congrArg (fun p : Space => p 0) e1)
      have e3 := injective_radialPoint hσ (standardFoot_injective _ _ _ e1)
      simp only [Prod.mk.injEq, true_and] at e3
      exact ⟨mul_left_cancel₀ hT0 e3.2, hy' ht ht' (mul_left_cancel₀ hε.ne' e3.1), Or.inl rfl⟩
    · obtain ⟨rfl, k1⟩ := h.eq_of_apply_eq (hy t) (by linarith) hψ (mem_closedBall_of_mem_shell hw)
        e1.symm
      obtain ⟨rfl, k2⟩ := h.eq_of_apply_eq (hy t') (by linarith) hψ
        (mem_closedBall_of_mem_shell (invert_mem_shell hw)) e2.symm
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := k1
      · obtain ⟨-, k2⟩ := k2.resolve_right fun k2 => h.ne k2.1
        rw [invert_radialPoint hσ] at k2
        have e3 := injective_radialPoint hσ k2
        simp only [Prod.mk.injEq, true_and] at e3
        have hs0 : 2 * T * s = 0 := by linarith
        have hs0' : 2 * T * s' = 0 := by linarith
        rw [mul_eq_zero, or_iff_right hT0] at hs0 hs0'
        exact ⟨hs0.trans hs0'.symm, hy' ht ht' (mul_left_cancel₀ hε.ne' e3.1), Or.inr (Or.inl hs0)⟩
      · obtain ⟨-, k2⟩ := k2.resolve_left fun k2 => h.ne k2.1.symm
        rw [invert_radialPoint hσ'] at k2
        have e3 := injective_radialPoint hσ' k2
        simp only [Prod.mk.injEq, true_and] at e3
        have e4 := e3.2
        rw [← neg_div, div_left_inj' hε.ne'] at e4
        have hs1 : 2 * T * s = 2 * T * (1 / 2) := by linarith
        have hs1' : 2 * T * s' = 2 * T * (1 / 2) := by linarith
        have hs2 := mul_left_cancel₀ hT0 hs1
        exact ⟨hs2.trans (mul_left_cancel₀ hT0 hs1').symm, hy' ht ht' e3.1, Or.inr (Or.inr hs2)⟩

/-- The closed band, made thinner by the factor `m`, runs once through the given handle. -/
theorem exists_runsOnce_standardFoot {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (x₀ : R.Front) :
    ∃ k : ℝ × ℝ → R.Front, IsBandFamily (𝓡 3) (fun _ : Fin 1 => k) ∧
      Handlebody.RunsOnce R (standardFoot i Z) k ∧ (bandSet fun _ : Fin 1 => k) =
        bandSet (thinBand m fun _ : Fin 1 => R.gluedBand x₀ (plugStrip i Z σ d T ε)) := by
  have hT := h.one_lt
  have hε := h.pos
  have h2 := h.lt_two
  have hσ := h.sq_sigma
  rw [thinBand_gluedBand]
  refine (h.isStripPair.thin hm hm').exists_runsOnce h.mem_feet (c := 2 * T)
    (γ := fun t => radialDirection σ (d, ε * (widthClamp 1 (m * t) / 2))) (by linarith)
    (fun t => norm_radialDirection hσ _) (fun r hr t _ => ?_) (fun b r t _ _ _ => rfl)
    fun b r t hr hr' _ b' v hv e1 => ?_
  · have hr' : 2 * T * r < T + ε := by linarith [(abs_lt.1 hr).2]
    exact h.mem_carrier false (radialPoint σ ((d, ε * (widthClamp 1 (m * t) / 2)), 2 * T * r))
      (h.mul_radialPoint_pos _) (h.norm_radialPoint_lt hr')
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨k, -⟩⟩ := h.eq_of_apply_eq (abs_widthClamp_div_lt _) (by nlinarith)
      h.mem_feet (mem_closedBall_of_mem_shell hv) e1.symm
    · exact ((abs_lt.1 ((radialPoint_mem_shell_iff hσ).1 hv)).2).not_ge hr
    · exact h.ne k

/-- The closed band, made thinner by the factor `m`, runs once through the new handle. -/
theorem exists_runsOnce_plugFoot {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (x₀ : R.Front) :
    ∃ k : ℝ × ℝ → R.Front, IsBandFamily (𝓡 3) (fun _ : Fin 1 => k) ∧
      Handlebody.RunsOnce R (plugFoot i Z σ d T ε e) k ∧ (bandSet fun _ : Fin 1 => k) =
        bandSet (thinBand m fun _ : Fin 1 => R.gluedBand x₀ (plugStrip i Z σ d T ε)) := by
  have hT := h.one_lt
  have hε := h.pos
  have h2 := h.lt_two
  have hσ' : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hS := h.isStripPair.thin hm hm'
  let γ : ℝ → Space := fun t => radialDirection (-1) (0, widthClamp 1 (m * t) / 2)
  have h0 : ∀ r, |2 * T / ε * r| < 1 → ∀ t, |t| ≤ 1 →
      plugFoot i Z σ d T ε e false ((2 : ℝ) ^ (2 * T / ε * r) • γ t) ∈ R.carrier :=
    fun r hr t _ => by
    have hm : radialPoint (-1) ((0, widthClamp 1 (m * t) / 2), 2 * T / ε * r) ∈ shell :=
      (radialPoint_mem_shell_iff hσ').2 hr
    exact h.mem_carrier false _ (h.mul_radialPoint_pos _)
      (h.norm_lt_four _ (mem_closedBall_of_mem_shell hm))
  have h1 : ∀ b r t, 0 ≤ r → 2 * T / ε * r < 1 → |t| ≤ 1 →
      plugStrip i Z σ d T ε b (1 / 2 - r, m * t) =
        plugFoot i Z σ d T ε e b ((2 : ℝ) ^ (2 * T / ε * r) • γ t) := fun b r t hr _ _ => by
    have hr' : -1 ≤ 2 * T / ε * r := by
      have : 0 ≤ 2 * T / ε * r := by positivity
      linarith
    refine Eq.trans ?_ (congrArg (standardFoot i Z b) (plug_radialPoint
      (quarter_le (abs_widthClamp_div_lt (m * t)) hr')).symm)
    simp only [plugStrip]
    congr 3
    field_simp
  have h3 : ∀ b r t, 1 ≤ 2 * T / ε * r → r ≤ 1 / 2 → |t| ≤ 1 → ∀ b', ∀ v ∈ shell,
      plugStrip i Z σ d T ε b (1 / 2 - r, m * t) ≠ plugFoot i Z σ d T ε e b' v := by
    intro b r t hr hr' _ b' v hv e1
    have hr0 : ε ≤ 2 * T * r := by
      rw [div_mul_eq_mul_div, one_le_div hε] at hr
      exact hr
    obtain ⟨-, ⟨k, -⟩ | ⟨-, rfl⟩⟩ := h.eq_of_apply_eq (abs_widthClamp_div_lt (m * t))
      (by linarith) h.plugFoot_mem_feet (mem_closedBall_of_mem_shell hv) e1.symm
    · exact h.ne k.symm
    · refine ((abs_lt.1 ((radialPoint_mem_shell_iff hσ').1 hv)).2).not_ge ?_
      rw [one_le_div hε]
      linarith
  obtain ⟨k, hk, hk1, hk2⟩ := hS.reverse.exists_runsOnce (x₀ := x₀) h.plugFoot_mem_feet
    (c := 2 * T / ε) (γ := γ) (by
      rw [lt_div_iff₀ hε]
      nlinarith) (fun t => norm_radialDirection hσ' _) h0 h1 h3
  refine ⟨k, hk, hk1, ?_⟩
  rw [thinBand_gluedBand, hS.bandSet_gluedBand, hk2, hS.reverse.bandSet_gluedBand]
  ext x
  constructor
  · rintro ⟨b, r, hr, t, ht, e1⟩
    exact ⟨b, 1 / 2 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, t, ht, e1⟩
  · rintro ⟨b, r, hr, t, ht, e1⟩
    exact ⟨b, 1 / 2 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, t, ht, by
      simpa only [sub_sub_cancel] using e1⟩

/-- The rays over the feet of the given handle, up to the new handle, form a cable. -/
theorem isCable {h' : ℝ} (h1 : 1 ≤ h') (h2 : h' ≤ 2)
    (hw : ∀ w ∈ closedBall (0 : Space) 2, 2 ^ h' ≤ ‖plug σ d T ε e w‖) :
    R.IsCable univ 1 h' fun b q => standardFoot i Z b (radialPoint σ q) := by
  refine isCable_radialPoint h.sq_sigma isOpen_univ h1 h2 h.mem_feet fun b q hq => ?_
  have hq' : ‖radialPoint σ q‖ < 2 ^ h' := by
    rw [norm_radialPoint h.sq_sigma, Real.rpow_lt_rpow_left_iff one_lt_two]
    exact hq.2.2
  have h4 : (2 : ℝ) ^ h' ≤ 4 := by
    calc (2 : ℝ) ^ h' ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h2
      _ = 4 := by norm_num
  refine ⟨h.mem_carrier b _ (h.mul_radialPoint_pos q) (hq'.trans_le h4), fun ψ hψ c v hv e1 => ?_⟩
  refine (h.eq_or_eq b _ (h.mul_radialPoint_pos q) (hq'.trans_le h4) ψ hψ c v hv
    e1).resolve_right ?_
  rintro rfl
  obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero
    ((PiLp.norm_apply_le _ 0).trans (h.norm_lt_four v hv).le)
    ((PiLp.norm_apply_le (radialPoint σ q) 0).trans_lt (hq'.trans_le h4))
    (congrArg (fun p : Space => p 0) e1)
  rw [← standardFoot_injective _ _ _ e1] at hq'
  exact hq'.not_ge (hw v hv)

variable {h' : ℝ} (x₀ : R.Front)
  (hc : R.IsCable univ 1 h' fun b q => standardFoot i Z b (radialPoint σ q))

include hc

/-- In the cable the closed band runs straight. -/
theorem gluedBand_eq_cableChart (hT : h' ≤ T) {s t : ℝ} (hs : |2 * T * s| < h') (ht : |t| ≤ 1) :
    R.gluedBand x₀ (plugStrip i Z σ d T ε) (s, t) =
      R.cableChart x₀ (fun b q => standardFoot i Z b (radialPoint σ q))
        ((d, ε / 2 * t), 2 * T * s) := by
  have hT' := h.one_lt
  have hε := h.pos
  have hs' := abs_lt.1 hs
  have key : ∀ b r, 0 ≤ r → 2 * T * r < h' → R.gluedBand x₀ (plugStrip i Z σ d T ε)
      (stripSign b * r, t) = R.cableChart x₀ (fun b q => standardFoot i Z b (radialPoint σ q))
        ((d, ε / 2 * t), 2 * T * (stripSign b * r)) := fun b r hr hr' => by
    have h1 := h.isStripPair.gluedBand_eq (x₀ := x₀) b 0 (r := r) ⟨by linarith, by nlinarith⟩ t
    rw [Int.cast_zero, zero_add] at h1
    have h2 := hc.cableChart_cableTurn x₀ b (q := ((d, ε / 2 * t), 2 * T * r))
      ⟨mem_univ _, by nlinarith, hr'⟩
    rw [h1, plugStrip, widthClamp_one_of_abs_le ht, show ε * (t / 2) = ε / 2 * t by ring, ← h2]
    cases b <;> simp [cableTurn, stripSign]
  obtain h0 | h0 := le_total 0 s
  · simpa [stripSign] using key false s h0 hs'.2
  · simpa [stripSign] using key true (-s) (by linarith) (by linarith)

/-- The closed band runs through the cable only once. -/
theorem exists_abs_lt_of_mem (hT : h' ≤ T) {s t : ℝ}
    (hm : R.gluedBand x₀ (plugStrip i Z σ d T ε) (s, t) ∈ R.cableChart x₀
      (fun b q => standardFoot i Z b (radialPoint σ q)) '' (univ ×ˢ Ioo (-h') h')) :
    ∃ n : ℤ, |2 * T * (s - n)| < h' := by
  have hT' := h.one_lt
  have hε := h.pos
  have h2 := h.lt_two
  obtain ⟨b, n, r, hr, -, e1, e2⟩ := h.isStripPair.exists_eq (x₀ := x₀) s
  refine ⟨n, ?_⟩
  have hr0 : 0 ≤ 2 * T * r := by nlinarith [hr.1]
  suffices h3 : 2 * T * r < h' by
    rw [e1, add_sub_cancel_left, abs_lt]
    cases b <;> simp only [stripSign] <;> constructor <;> simp <;> linarith
  obtain ⟨q, hq, e3⟩ := hm
  obtain ⟨c, hc'⟩ := hc.exists_eq_cableTurn hq
  have e4 := hc.cableChart_cableTurn x₀ c hc'
  rw [cableTurn_cableTurn, e3, e2, point_eq_point_iff (h.isStripPair.mem_outside b r
    ⟨by linarith [hr.1], by linarith [hr.2]⟩ t) (hc.mem_outside c _ hc')] at e4
  have key : ∀ c' q', q'.2 < h' → plugStrip i Z σ d T ε b (r, t) =
      standardFoot i Z c' (radialPoint σ q') → 2 * T * r < h' := fun c' q' hq' e5 => by
    have hu : 2 * T * r < T + ε := by nlinarith [hr.2]
    have k1 := (PiLp.norm_apply_le _ 0).trans_lt (h.norm_radialPoint_lt
      (q := ((d, ε * (widthClamp 1 t / 2)), 2 * T * r)) hu)
    have k2 := (PiLp.norm_apply_le _ 0).trans_lt (h.norm_radialPoint_lt
      (q := q') (by linarith))
    obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero k1.le k2 (congrArg (fun p : Space => p 0) e5)
    rw [← injective_radialPoint h.sq_sigma (standardFoot_injective _ _ _ e5)] at hq'
    exact hq'
  obtain e5 | ⟨h6, e5⟩ := (hc.rel_iff c _ hc' _).1 e4.symm
  · exact key c _ hc'.2.2 e5
  · exact key (!c) _ (by linarith [hc'.2.1, hc.le]) e5

end IsPlugged

end Region

end FurtherNotions.RelativeHandlebody

end
