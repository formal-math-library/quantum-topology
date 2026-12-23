/-
The framed points of the curl, the bump and the loop below the crossing.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.StripTangle
import Canon.Lemmas.Homfly.AxisStrands

/-!
# The framed points of the curl and of its oriented smoothing

Inside the cube of the crossing the cores of the curl of either sign are the strands of a standard
crossing and those of the bump and the loop below it are the arcs of the oriented smoothing, with
normals that give the blackboard framing. Outside the cube all three are the points of one planar
walk, with vertical parallel.
-/

noncomputable section

namespace FurtherTheory.CrossingCurl

open Set Homfly Homfly.AxisStrands Skein Skein.StripSurgery Skein.Curl Knot.BallCurve
open scoped ContDiff Topology

/-- Where the transverse direction is horizontal and on the left of the core, and orthogonal to
it, the normal gives the vertical framing. -/
theorem fibre_of_orth (P : E3) {a b : E3} (hb : b 2 = 0) (ho : a 0 * b 0 + a 1 * b 1 = 0)
    (hd : 0 < a 0 * b 1 - a 1 * b 0) :
    fibre P a ((4 : ℝ) • normal a b) = fibre P a vertical := by
  set n := b 0 * b 0 + b 1 * b 1 with hn
  set d := a 0 * b 1 - a 1 * b 0 with hd'
  have e : normal a b = (d + a 2 * a 2 * n / d) • vertical + (-(a 2 * n / d)) • a := by
    ext k
    fin_cases k <;> simp [normal, vertical, hb] <;> field_simp
    · rw [hd', hn]; linear_combination -(a 2 * b 0) * ho
    · rw [hd', hn]; linear_combination (a 2 * b 1) * ho
    · ring
  have h4 : 0 < 4 * (d + a 2 * a 2 * n / d) := by
    have : 0 ≤ a 2 * a 2 * n / d :=
      div_nonneg (mul_nonneg (mul_self_nonneg _) (add_nonneg (mul_self_nonneg _)
        (mul_self_nonneg _))) hd.le
    linarith
  rw [e, smul_add, smul_smul, smul_smul]
  simpa using fibre_congr P a vertical (4 * -(a 2 * n / d)) one_pos h4

/-- Where core and transverse direction are horizontal, the second on the left, the normal gives
the vertical framing. -/
theorem fibre_of_planar (P : E3) {a b : E3} (ha : a 2 = 0) (hb : b 2 = 0)
    (hd : 0 < a 0 * b 1 - a 1 * b 0) :
    fibre P a ((4 : ℝ) • normal a b) = fibre P a vertical := by
  have e : normal a b = (a 0 * b 1 - a 1 * b 0) • vertical := by
    ext k
    fin_cases k <;> simp [normal, vertical, ha, hb]
  rw [e, smul_smul]
  simpa using fibre_congr P a vertical 0 one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hd)

/-- The velocity along a walk in the plane. -/
def walkVel (c : ℤ → Cell) (Λ : ℝ) : E3 :=
  !₂[(fderiv ℝ (chain c) (Λ, 0) (1, 0)).1 / 2, (fderiv ℝ (chain c) (Λ, 0) (1, 0)).2 / 2, 0]

/-- The framed points over a point of a walk in the plane, with vertical parallel. -/
def planarFibre (c : ℤ → Cell) (Λ : ℝ) : Set (E3 × E3 × E3) :=
  fibre (walkPoint c (fun _ => 0) Λ) (walkVel c Λ) vertical

/-- The framed points over a point of a strand, carried to the cube of the crossing. -/
def cubeFibre (γ : ℝ → E3) (u : ℝ) : Set (E3 × E3 × E3) :=
  fibre (crossChart (γ u)) (deriv γ u) vertical

/-- The velocity of a walk with no heights. -/
theorem hasDerivAt_walkPoint {c : ℤ → Cell} (hw : IsWalk c) (Λ : ℝ) :
    HasDerivAt (walkPoint c fun _ => 0) (walkVel c Λ) Λ := by
  have hp : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) Λ :=
    (hasDerivAt_id Λ).prodMk (hasDerivAt_const Λ 0)
  have h := (((contDiff_chain hw).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := (Λ, (0 : ℝ)))).comp_hasDerivAt Λ hp
  have h0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Λ h).div_const 2
  have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Λ h).div_const 2
  have e : walkPoint c (fun _ => 0) =
      fun x => vec ((chain c (x, 0)).1 / 2) ((chain c (x, 0)).2 / 2) 0 := funext fun x => by
    simp [walkPoint, toLp_eq_vec]
  rw [e, walkVel, toLp_eq_vec]
  exact hasDerivAt_vec h0 h1 (hasDerivAt_const Λ 0)

/-- Walks that run through the same points near a parameter have the same framed points there. -/
theorem planarFibre_congr {c c' : ℤ → Cell} (hw : IsWalk c) (hw' : IsWalk c') {Λ d : ℝ}
    (h : ∀ᶠ x in 𝓝 Λ, chain c (x, 0) = chain c' (x + d, 0)) :
    planarFibre c Λ = planarFibre c' (Λ + d) := by
  have e : walkPoint c (fun _ => 0) =ᶠ[𝓝 Λ] fun x => walkPoint c' (fun _ => 0) (x + d) := by
    filter_upwards [h] with x hx
    simp only [walkPoint, hx]
  have hv := ((hasDerivAt_walkPoint hw Λ).congr_of_eventuallyEq e.symm).unique
    ((hasDerivAt_walkPoint hw' (Λ + d)).comp_add_const Λ d)
  simp only [planarFibre, hv, e.eq_of_nhds]

/-- A walk along the image of a strand in the cube of the crossing has its framed points there. -/
theorem planarFibre_eq_cubeFibre {c : ℤ → Cell} (hw : IsWalk c) {γ : ℝ → E3}
    (hγ : ContDiff ℝ ∞ γ) {Λ j : ℝ}
    (h : ∀ᶠ x in 𝓝 Λ, walkPoint c (fun _ => 0) x = crossChart (γ (16 * (x - j)))) :
    planarFibre c Λ = cubeFibre γ (16 * (Λ - j)) := by
  have hin : HasDerivAt (fun x : ℝ => 16 * (x - j)) 16 Λ := by
    simpa using ((hasDerivAt_id Λ).sub_const j).const_mul (16 : ℝ)
  have hg := ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := 16 * (Λ - j))).scomp Λ hin
  have hc : HasDerivAt (fun x : ℝ => crossChart (γ (16 * (x - j))))
      ((1 / 2 : ℝ) • deriv γ (16 * (Λ - j))) Λ := by
    have h2 := (hg.const_smul (1 / 32 : ℝ)).const_add !₂[-(1 / 2), 0, 0]
    rw [smul_smul, show (1 / 32 : ℝ) * 16 = 1 / 2 by norm_num] at h2
    exact h2
  have hv := (hasDerivAt_walkPoint hw Λ).unique (hc.congr_of_eventuallyEq h)
  rw [planarFibre, hv, h.self_of_nhds]
  simpa [cubeFibre] using fibre_congr (crossChart (γ (16 * (Λ - j)))) (deriv γ (16 * (Λ - j)))
    vertical 0
    (by norm_num : (0 : ℝ) < 1 / 2) one_pos

variable {c : ℤ → Cell} {m r : ℤ} {H : ℝ → ℝ}

/-- A coordinate of the velocity of the core is the derivative of that coordinate. -/
theorem coreVel_eq {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) (t : ℝ) (k : Fin 3) :
    deriv (fun x => S (x, 0) k) t = coreVel S t k :=
  (Skein.StripSlide.hasDerivAt_fst_coord (hS.differentiable (by simp)).differentiableAt k).deriv

/-- A coordinate that is constant across the strip has no velocity across it. -/
theorem acrossVel_coord {S : ℝ × ℝ → E3} (hS : ContDiff ℝ ∞ S) {t : ℝ} {k : Fin 3} {a : ℝ}
    (h : ∀ᶠ σ in 𝓝 (0 : ℝ), S (t, σ) k = a) : acrossVel S t k = 0 :=
  (Skein.StripSlide.hasDerivAt_snd_coord (hS.differentiable (by simp)).differentiableAt k).unique
    ((hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq h)

/-- The velocity of a strip along a walk. -/
theorem coreVel_strip (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    coreVel (strip c m H) t = deriv (param m) t •
      (walkVel c (param m t) + (deriv H (param m t) / 32) • vertical) := by
  have hS := hc.contDiff_strip hH
  obtain ⟨d0, d1⟩ := hc.deriv_strip_core H t
  have d2 : deriv (fun x => strip c m H (x, 0) 2) t =
      deriv (param m) t * deriv H (param m t) / 32 := by
    simp only [strip_apply_two]
    have h := ((hH.differentiable (by simp)).differentiableAt.hasDerivAt.comp t
      ((contDiff_param m).differentiable (by simp)).differentiableAt.hasDerivAt).div_const 32
    rw [mul_comm (deriv (param m) t)]
    exact h.deriv
  ext k
  rw [← coreVel_eq hS t k]
  fin_cases k
  · simp [d0, walkVel, vertical]
    ring
  · simp [d1, walkVel, vertical]
    ring
  · simp [d2, walkVel, vertical]
    ring

/-- The transverse direction of a strip along a walk is horizontal, on the left of the core. -/
theorem acrossVel_strip (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    acrossVel (strip c m H) t 2 = 0 ∧
      0 < coreVel (strip c m H) t 0 * acrossVel (strip c m H) t 1 -
        coreVel (strip c m H) t 1 * acrossVel (strip c m H) t 0 := by
  simpa [coreVel_eq (hc.contDiff_strip hH), acrossVel] using hc.strip_field hH t

/-- Where the height vanishes the strip has the framed points of the planar walk. -/
theorem coreFibre_planar (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H) {t : ℝ}
    (h0 : H (param m t) = 0) (h1 : deriv H (param m t) = 0) :
    coreFibre (strip c m H) t = planarFibre c (param m t) := by
  obtain ⟨hb, hd⟩ := acrossVel_strip hc hH t
  have hv : coreVel (strip c m H) t = deriv (param m) t • walkVel c (param m t) := by
    rw [coreVel_strip hc hH, h1]
    simp
  have hp : strip c m H (t, 0) = walkPoint c (fun _ => 0) (param m t) := by
    rw [strip_core]
    simp [walkPoint, h0]
  rw [coreFibre, coreField, fibre_of_planar _ (by rw [hv]; simp [walkVel]) hb hd, hv, hp]
  simpa [planarFibre] using fibre_congr (walkPoint c (fun _ => 0) (param m t))
    (walkVel c (param m t)) vertical 0
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_deriv_param hc.nonneg t)) one_pos

/-- The parameters of the walk of the curl outside the cube of the crossing. -/
def Outer (Λ : ℝ) : Prop :=
  Λ ∈ Icc (-10) 20 ∧ 3 / 16 < |Λ - 1| ∧ 3 / 16 < |Λ - 5|

/-- Outside these parameters the walk of the curl misses the cube of the crossing. -/
theorem walkPoint_notMem {Λ : ℝ} (h : Outer Λ) :
    walkPoint cellK (fun _ => 0) Λ ∉ crossChart '' standardBall := fun hm => by
  obtain ⟨hx, hy, -⟩ := (mem_crossChart_ball _).1 hm
  simp only [walkPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  obtain ⟨g0, g1⟩ := chain_mem_closedSquare isWalk_cellK (round Λ) (Λ := Λ) (s := 0)
    (abs_sub_round Λ) (by simp)
  have g0' := abs_le.1 g0
  have g1' := abs_le.1 g1
  have ex : (cellK (round Λ)).gx = (cellK 1).gx := by
    rw [cellK_one]
    refine int_eq_of_abs_sub_lt ?_
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  have ey : (cellK (round Λ)).gy = (cellK 1).gy := by
    rw [cellK_one]
    refine int_eq_of_abs_sub_lt ?_
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  rcases cellK_vertex ex ey with hr | ⟨hr, -⟩ | ⟨hr, -⟩
  · rw [chain_cellK_one hr (by simp)] at hx'
    simp at hx'
    linarith [abs_le.2 (show -(3 / 16) ≤ Λ - 1 ∧ Λ - 1 ≤ 3 / 16 from
      ⟨by linarith, by linarith⟩), h.2.1]
  · rw [chain_cellK_one hr (by simp)] at hx'
    simp at hx'
    linarith [abs_le.2 (show -(3 / 16) ≤ Λ - 1 ∧ Λ - 1 ≤ 3 / 16 from
      ⟨by linarith, by linarith⟩), h.2.1]
  · rw [chain_cellK_five hr (by simp)] at hy'
    simp at hy'
    linarith [abs_le.2 (show -(3 / 16) ≤ Λ - 5 ∧ Λ - 5 ≤ 3 / 16 from
      ⟨by linarith, by linarith⟩), h.2.2]

/-- The walk of the curl with the height `ε` times that of the curl. -/
def curlStrip (ε : ℝ) : ℝ × ℝ → E3 :=
  strip cellK 3 fun Λ => ε * curlHeight Λ

/-- The parameters of the middle part of the walk are at most `5 / 4` in absolute value. -/
theorem param_mid_bounds {t : ℝ} (h1 : 0 < param 3 t) (h2 : param 3 t < 10) : |t| ≤ 5 / 4 := by
  have hm := strictMono_param (m := 3) (by norm_num)
  have a : param 3 (-1) = 0 := by rw [param_of_le 3 le_rfl]; norm_num
  have b : param 3 1 = 10 := by rw [param_of_ge 3 le_rfl]; norm_num
  have c1 := hm.lt_iff_lt.1 (show param 3 (-1) < param 3 t by linarith)
  have c2 := hm.lt_iff_lt.1 (show param 3 t < param 3 1 by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Numbers near `0` are less than `1` in absolute value. -/
theorem eventually_small : ∀ᶠ σ in 𝓝 (0 : ℝ), |σ| < 1 :=
  (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num))

/-- A number nearer than `1 / 2` to an integer rounds to it. -/
theorem round_eq_of_near {Λ : ℝ} {j : ℤ} (h : |Λ - j| < 1 / 2) : round Λ = j :=
  round_eq_iff.2 ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩

/-- Rounding is locally constant away from the half integers. -/
theorem eventually_round {Λ : ℝ} {j : ℤ} (h : |Λ - j| < 1 / 2) : ∀ᶠ x in 𝓝 Λ, round x = j := by
  filter_upwards [((continuous_id.sub continuous_const).abs.tendsto Λ).eventually
    (gt_mem_nhds h)] with x hx using round_eq_of_near hx

/-- Near its first passage through the crossing the curl is the strand along the first axis. -/
theorem coreFibre_curlStrip_one (ε : ℝ) {t : ℝ} (h : |param 3 t - 1| ≤ 3 / 16) :
    coreFibre (curlStrip ε) t = cubeFibre (overCurve ε) (16 * (param 3 t - 1)) := by
  have hH : ContDiff ℝ ∞ fun Λ => ε * curlHeight Λ := contDiff_const.mul contDiff_curlHeight
  have hS := isCurlWalk_cellK.contDiff_strip hH
  set Λ := param 3 t with hΛ
  have hr : round Λ = 1 := round_eq_of_near (by push_cast; linarith)
  obtain ⟨hb, hd⟩ : acrossVel (curlStrip ε) t 2 = 0 ∧
      0 < coreVel (curlStrip ε) t 0 * acrossVel (curlStrip ε) t 1 -
        coreVel (curlStrip ε) t 1 * acrossVel (curlStrip ε) t 0 :=
    acrossVel_strip isCurlWalk_cellK hH t
  have hb0 : acrossVel (curlStrip ε) t 0 = 0 := by
    refine acrossVel_coord hS (a := (Λ - 2) / 2) (eventually_small.mono fun σ hσ => ?_)
    rw [strip_apply_zero, chain_cellK_one hr hσ.le]
  have hp : ∀ᶠ x in 𝓝 Λ, walkPoint cellK (fun _ => 0) x =
      crossChart (vec (16 * (x - 1)) 0 0) := by
    filter_upwards [eventually_round (j := 1) (by push_cast; linarith)] with x hx
    ext k
    fin_cases k <;> simp [walkPoint, crossChart, chain_cellK_one hx]
    ring
  have hw : walkVel cellK Λ = (1 / 2 : ℝ) • vec 1 0 0 := by
    have hc : HasDerivAt (fun x : ℝ => crossChart (vec (16 * (x - 1)) 0 0))
        ((1 / 32 : ℝ) • vec 16 0 0) Λ := by
      have h0 : HasDerivAt (fun x : ℝ => 16 * (x - 1)) 16 Λ := by
        simpa using ((hasDerivAt_id Λ).sub_const 1).const_mul (16 : ℝ)
      exact ((hasDerivAt_vec h0 (hasDerivAt_const Λ 0) (hasDerivAt_const Λ 0)).const_smul
        (1 / 32 : ℝ)).const_add _
    rw [(hasDerivAt_walkPoint isWalk_cellK Λ).unique (hc.congr_of_eventuallyEq hp), smul_vec,
      smul_vec]
    norm_num
  have hh : HasDerivAt (fun x => ε * curlHeight x) (ε * (16 * deriv hill (16 * (Λ - 1)))) Λ := by
    have h0 : HasDerivAt (fun x : ℝ => 16 * (x - 1)) 16 Λ := by
      simpa using ((hasDerivAt_id Λ).sub_const 1).const_mul (16 : ℝ)
    have h1 := ((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt.comp Λ
      h0).const_mul ε
    rw [mul_comm (deriv hill _)] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id.sub continuous_const).abs.tendsto Λ).eventually
      (gt_mem_nhds (show |Λ - 1| < 2 by linarith))] with x hx
    have hx' : |x - 1| < 2 := hx
    simp [curlHeight_near_one (le_of_lt hx')]
  have hv : coreVel (curlStrip ε) t =
      (deriv (param 3) t / 2) • deriv (overCurve ε) (16 * (Λ - 1)) := by
    have ho : deriv (overCurve ε) (16 * (Λ - 1)) = vec 1 0 (ε * deriv hill (16 * (Λ - 1))) :=
      (hasDerivAt_vec (hasDerivAt_id _) (hasDerivAt_const _ 0)
        ((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul ε)).deriv
    unfold curlStrip
    rw [coreVel_strip isCurlWalk_cellK hH, hh.deriv, hw, ho]
    ext k
    fin_cases k <;> simp [vertical] <;> ring
  have hP : curlStrip ε (t, 0) = crossChart (overCurve ε (16 * (Λ - 1))) := by
    unfold curlStrip
    rw [strip_core]
    ext k
    fin_cases k <;> simp [walkPoint, crossChart, overCurve, chain_cellK_one hr, ← hΛ,
      curlHeight_near_one (show |Λ - 1| ≤ 2 by linarith)]
    all_goals ring
  rw [coreFibre, coreField, fibre_of_orth _ hb ?_ hd, hv, hP]
  · simpa [cubeFibre] using fibre_congr (crossChart (overCurve ε (16 * (Λ - 1))))
      (deriv (overCurve ε) (16 * (Λ - 1))) vertical 0
      (div_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_deriv_param (by norm_num) t))
        two_pos) one_pos
  · have ho1 : coreVel (curlStrip ε) t 1 = 0 := by
      unfold curlStrip
      rw [coreVel_strip isCurlWalk_cellK hH, hw]
      simp [vertical]
    rw [hb0, ho1]
    ring

/-- Near its second passage through the crossing the curl is the strand along the second axis. -/
theorem coreFibre_curlStrip_five (ε : ℝ) {t : ℝ} (h : |param 3 t - 5| ≤ 3 / 16) :
    coreFibre (curlStrip ε) t = cubeFibre (underCurve ε) (16 * (param 3 t - 5)) := by
  have hH : ContDiff ℝ ∞ fun Λ => ε * curlHeight Λ := contDiff_const.mul contDiff_curlHeight
  have hS := isCurlWalk_cellK.contDiff_strip hH
  set Λ := param 3 t with hΛ
  have h' := abs_le.1 h
  have hr : round Λ = 5 := round_eq_of_near (by push_cast; linarith)
  obtain ⟨hb, hd⟩ : acrossVel (curlStrip ε) t 2 = 0 ∧
      0 < coreVel (curlStrip ε) t 0 * acrossVel (curlStrip ε) t 1 -
        coreVel (curlStrip ε) t 1 * acrossVel (curlStrip ε) t 0 :=
    acrossVel_strip isCurlWalk_cellK hH t
  have hb1 : acrossVel (curlStrip ε) t 1 = 0 := by
    refine acrossVel_coord hS (a := (Λ - 5) / 2) (eventually_small.mono fun σ hσ => ?_)
    rw [strip_apply_one, chain_cellK_five hr hσ.le,
      pinch_of_abs_le (param_mid_bounds (by linarith) (by linarith)),
      StripSurgery.clamp_of_abs_le (by linarith)]
    ring
  have hp : ∀ᶠ x in 𝓝 Λ, walkPoint cellK (fun _ => 0) x =
      crossChart (vec 0 (16 * (x - 5)) 0) := by
    filter_upwards [eventually_round (j := 5) (by push_cast; linarith)] with x hx
    ext k
    fin_cases k <;> simp [walkPoint, crossChart, chain_cellK_five hx]
    all_goals ring
  have hw : walkVel cellK Λ = (1 / 2 : ℝ) • vec 0 1 0 := by
    have hc : HasDerivAt (fun x : ℝ => crossChart (vec 0 (16 * (x - 5)) 0))
        ((1 / 32 : ℝ) • vec 0 16 0) Λ := by
      have h0 : HasDerivAt (fun x : ℝ => 16 * (x - 5)) 16 Λ := by
        simpa using ((hasDerivAt_id Λ).sub_const 5).const_mul (16 : ℝ)
      exact ((hasDerivAt_vec (hasDerivAt_const Λ 0) h0 (hasDerivAt_const Λ 0)).const_smul
        (1 / 32 : ℝ)).const_add _
    rw [(hasDerivAt_walkPoint isWalk_cellK Λ).unique (hc.congr_of_eventuallyEq hp), smul_vec,
      smul_vec]
    norm_num
  have hh : HasDerivAt (fun x => ε * curlHeight x) (ε * -(16 * deriv hill (16 * (Λ - 5)))) Λ := by
    have h0 : HasDerivAt (fun x : ℝ => 16 * (x - 5)) 16 Λ := by
      simpa using ((hasDerivAt_id Λ).sub_const 5).const_mul (16 : ℝ)
    have h1 := ((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt.comp Λ
      h0).neg.const_mul ε
    rw [mul_comm (deriv hill _)] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id.sub continuous_const).abs.tendsto Λ).eventually
      (gt_mem_nhds (show |Λ - 5| < 2 by linarith))] with x hx
    have hx' : |x - 5| < 2 := hx
    simp [curlHeight_near_five (le_of_lt hx')]
  have hv : coreVel (curlStrip ε) t =
      (deriv (param 3) t / 2) • deriv (underCurve ε) (16 * (Λ - 5)) := by
    have ho : deriv (underCurve ε) (16 * (Λ - 5)) = vec 0 1 (-(ε * deriv hill (16 * (Λ - 5)))) :=
      (hasDerivAt_vec (hasDerivAt_const _ 0) (hasDerivAt_id _)
        ((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul
          ε).neg).deriv
    unfold curlStrip
    rw [coreVel_strip isCurlWalk_cellK hH, hh.deriv, hw, ho]
    ext k
    fin_cases k <;> simp [vertical] <;> ring
  have hP : curlStrip ε (t, 0) = crossChart (underCurve ε (16 * (Λ - 5))) := by
    unfold curlStrip
    rw [strip_core]
    ext k
    fin_cases k <;> simp [walkPoint, crossChart, underCurve, chain_cellK_five hr, ← hΛ,
      curlHeight_near_five (show |Λ - 5| ≤ 2 by linarith)]
    all_goals ring
  rw [coreFibre, coreField, fibre_of_orth _ hb ?_ hd, hv, hP]
  · simpa [cubeFibre] using fibre_congr (crossChart (underCurve ε (16 * (Λ - 5))))
      (deriv (underCurve ε) (16 * (Λ - 5))) vertical 0
      (div_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_deriv_param (by norm_num) t))
        two_pos) one_pos
  · have ho0 : coreVel (curlStrip ε) t 0 = 0 := by
      unfold curlStrip
      rw [coreVel_strip isCurlWalk_cellK hH, hw]
      simp [vertical]
    rw [hb1, ho0]
    ring

/-- Outside the cube the curl has the framed points of the planar walk. -/
theorem coreFibre_curlStrip_outer (ε : ℝ) {t : ℝ} (h1 : 3 / 16 < |param 3 t - 1|)
    (h5 : 3 / 16 < |param 3 t - 5|) :
    coreFibre (curlStrip ε) t = planarFibre cellK (param 3 t) := by
  refine coreFibre_planar isCurlWalk_cellK (contDiff_const.mul contDiff_curlHeight) ?_ ?_
  · rw [curlHeight_eq_zero (by linarith) (by linarith), mul_zero]
  · refine ((hasDerivAt_const (param 3 t) (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [((continuous_id.sub continuous_const).abs.tendsto _).eventually
      (lt_mem_nhds (show (1 / 16 : ℝ) < |param 3 t - 1| by linarith)),
      ((continuous_id.sub continuous_const).abs.tendsto _).eventually
      (lt_mem_nhds (show (1 / 16 : ℝ) < |param 3 t - 5| by linarith))] with x a b
    have a' : 1 / 16 < |x - 1| := a
    have b' : 1 / 16 < |x - 5| := b
    rw [curlHeight_eq_zero (le_of_lt a') (le_of_lt b'), mul_zero]

/-- Every parameter between the ends of a walk is taken by the strip. -/
theorem exists_param {m : ℤ} {Λ : ℝ} (h : Λ ∈ Icc (-10 : ℝ) (14 + 2 * m)) :
    ∃ t ∈ Icc (-6 : ℝ) 6, param m t = Λ := by
  have a : param m (-6) = -10 := by rw [param_of_le m (by norm_num)]; norm_num
  have b : param m 6 = 14 + 2 * m := by rw [param_of_ge m (by norm_num)]; ring
  have := intermediate_value_Icc (by norm_num : (-6 : ℝ) ≤ 6)
    (contDiff_param m).continuous.continuousOn
  rw [a, b] at this
  exact this h

/-- The range of the parameter over the arc. -/
theorem param_mem_range {m : ℤ} (hm : 0 ≤ m) {t : ℝ} (h : t ∈ Icc (-6 : ℝ) 6) :
    param m t ∈ Icc (-10 : ℝ) (14 + 2 * m) := by
  have a : param m (-6) = -10 := by rw [param_of_le m (by norm_num)]; norm_num
  have b : param m 6 = 14 + 2 * m := by rw [param_of_ge m (by norm_num)]; ring
  exact ⟨a ▸ (strictMono_param hm).monotone h.1, b ▸ (strictMono_param hm).monotone h.2⟩

/-- The framed points of the curl of height `ε`. -/
theorem mem_points_curlStrip (ε : ℝ) {q : E3 × E3 × E3} :
    q ∈ (ofStrips (curlStrip ε) (Fin.elim0 : Fin 0 → ℝ × ℝ → E3)).points ↔
      ((∃ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (overCurve ε) u) ∨
        ∃ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (underCurve ε) u) ∨
      ∃ Λ, Outer Λ ∧ q ∈ planarFibre cellK Λ := by
  have hS : ContDiff ℝ ∞ (curlStrip ε) :=
    isCurlWalk_cellK.contDiff_strip (contDiff_const.mul contDiff_curlHeight)
  rw [mem_points_ofStrips hS fun j => j.elim0]
  constructor
  · rintro (⟨t, ht, hq⟩ | ⟨j, -⟩)
    · have hr := param_mem_range (m := 3) (by norm_num) ht
      rcases le_or_gt |param 3 t - 1| (3 / 16) with h1 | h1
      · refine Or.inl (Or.inl ⟨16 * (param 3 t - 1), ?_, coreFibre_curlStrip_one ε h1 ▸ hq⟩)
        constructor <;> linarith [abs_le.1 h1]
      rcases le_or_gt |param 3 t - 5| (3 / 16) with h5 | h5
      · refine Or.inl (Or.inr ⟨16 * (param 3 t - 5), ?_, coreFibre_curlStrip_five ε h5 ▸ hq⟩)
        constructor <;> linarith [abs_le.1 h5]
      · refine Or.inr ⟨param 3 t, ⟨⟨hr.1, ?_⟩, h1, h5⟩, coreFibre_curlStrip_outer ε h1 h5 ▸ hq⟩
        have := hr.2
        push_cast at this
        linarith
    · exact j.elim0
  · rintro ((⟨u, hu, hq⟩ | ⟨u, hu, hq⟩) | ⟨Λ, ⟨hΛ, h1, h5⟩, hq⟩)
    · obtain ⟨t, ht, e⟩ := exists_param (m := 3) (Λ := 1 + u / 16)
        ⟨by linarith [hu.1], by push_cast; linarith [hu.2]⟩
      refine Or.inl ⟨t, ht, ?_⟩
      rw [coreFibre_curlStrip_one ε (by rw [e, abs_le]; constructor <;> linarith [hu.1, hu.2]), e]
      convert hq using 2
      ring
    · obtain ⟨t, ht, e⟩ := exists_param (m := 3) (Λ := 5 + u / 16)
        ⟨by linarith [hu.1], by push_cast; linarith [hu.2]⟩
      refine Or.inl ⟨t, ht, ?_⟩
      rw [coreFibre_curlStrip_five ε (by rw [e, abs_le]; constructor <;> linarith [hu.1, hu.2]), e]
      convert hq using 2
      ring
    · obtain ⟨t, ht, e⟩ := exists_param (m := 3) (Λ := Λ)
        ⟨hΛ.1, by push_cast; linarith [hΛ.2]⟩
      exact Or.inl ⟨t, ht, by rw [coreFibre_curlStrip_outer ε (e ▸ h1) (e ▸ h5), e]; exact hq⟩

/-- The velocity of the square loop is four times that of its walk. -/
theorem coreVel_squareLoop (τ : ℝ) :
    coreVel (squareLoop 1 0 0) τ = (4 : ℝ) • walkVel loopCell (4 * τ + 5 / 2) := by
  have hS : ContDiff ℝ ∞ (squareLoop 1 0 0) := by
    have := isStripOn_bump_squareLoop_first.contDiff_loop 0
    exact this
  have h0 : HasDerivAt (fun x : ℝ => 4 * x + 5 / 2) 4 τ := by
    simpa using ((hasDerivAt_id τ).const_mul (4 : ℝ)).add_const (5 / 2)
  have h := (hasDerivAt_walkPoint isWalk_loopCell (4 * τ + 5 / 2)).scomp τ h0
  refine (hasDerivAt_core hS τ).unique (h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_))
  intro x
  exact squareLoop_core x

/-- The loop below the crossing has the framed points of its planar walk. -/
theorem coreFibre_squareLoop (τ : ℝ) :
    coreFibre (squareLoop 1 0 0) τ = planarFibre loopCell (4 * τ + 5 / 2) := by
  have hS : ContDiff ℝ ∞ (squareLoop 1 0 0) := isStripOn_bump_squareLoop_first.contDiff_loop 0
  set Λ := 4 * τ + 5 / 2 with hΛ
  have hp : HasDerivAt (fun σ : ℝ => (Λ, σ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 Λ).prodMk (hasDerivAt_id 0)
  have h := (((contDiff_chain isWalk_loopCell).differentiable (by
    simp)).differentiableAt.hasFDerivAt
    (x := (Λ, (0 : ℝ)))).comp_hasDerivAt 0 hp
  have hb : acrossVel (squareLoop 1 0 0) τ =
      !₂[(fderiv ℝ (chain loopCell) (Λ, 0) (0, 1)).1 / 2,
        (fderiv ℝ (chain loopCell) (Λ, 0) (0, 1)).2 / 2, 0] := by
    ext k
    refine (Skein.StripSlide.hasDerivAt_snd_coord (hS.differentiable (by simp)).differentiableAt
      k).unique ?_
    simp only [squareLoop_first]
    fin_cases k
    · simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h).div_const 2
    · simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h).div_const 2
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hd := det_fderiv_chain_pos isWalk_loopCell (Λ := Λ) (s := 0) (by simp)
  rw [coreFibre, coreField, fibre_of_planar _ (by rw [coreVel_squareLoop]; simp [walkVel])
    (by rw [hb]; simp) (by rw [coreVel_squareLoop, hb]; simp [walkVel, ← hΛ]; nlinarith [hd]),
    coreVel_squareLoop, squareLoop_core, ← hΛ]
  simpa [planarFibre] using fibre_congr (walkPoint loopCell (fun _ => 0) Λ)
    (walkVel loopCell Λ) vertical 0 (by norm_num : (0 : ℝ) < 4) one_pos

/-- Near the first cell the long walk shows one arc of the smoothing. -/
theorem planarFibre_cellZ_one {Λ : ℝ} (h : |Λ - 1| ≤ 3 / 16) :
    planarFibre cellZ Λ = cubeFibre (smoothingArc 1) (16 * (Λ - 1)) := by
  refine planarFibre_eq_cubeFibre isWalk_cellZ (contDiff_smoothingArc 1) ?_
  filter_upwards [((continuous_id.sub continuous_const).abs.tendsto Λ).eventually
    (gt_mem_nhds (show |Λ - 1| < 3 / 4 by linarith))] with x hx
  have e := chain_core isWalk_cellZ 1 (Λ := x) (by simpa using hx)
  rw [cellZ_one, cellMap_left_zero, corner_sixteenth] at e
  push_cast at e
  ext k
  fin_cases k <;>
    simp [walkPoint, crossChart, smoothingArc, e, Cell.place, quarter, dirX, dirY] <;> ring

/-- Near the first cell the loop shows the other arc of the smoothing. -/
theorem planarFibre_loopCell_one {Λ : ℝ} (h : |Λ - 1| ≤ 3 / 16) :
    planarFibre loopCell Λ = cubeFibre (smoothingArc (-1)) (16 * (Λ - 1)) := by
  refine planarFibre_eq_cubeFibre isWalk_loopCell (contDiff_smoothingArc _) ?_
  filter_upwards [((continuous_id.sub continuous_const).abs.tendsto Λ).eventually
    (gt_mem_nhds (show |Λ - 1| < 3 / 4 by linarith))] with x hx
  have e := chain_core isWalk_loopCell 1 (Λ := x) (by simpa using hx)
  rw [show loopCell 1 = ⟨-1, 0, 1, Turn.right⟩ by simp [loopCell], cellMap_right_zero,
    corner_sixteenth] at e
  push_cast at e
  ext k
  fin_cases k <;>
    simp [walkPoint, crossChart, smoothingArc, e, Cell.place, quarter, dirX, dirY] <;> ring

/-- A strict upper bound holds weakly nearby. -/
theorem eventually_lt' {Λ a : ℝ} (h : Λ < a) : ∀ᶠ x in 𝓝 Λ, x ≤ a :=
  (eventually_lt_nhds h).mono fun _ hx => le_of_lt hx

/-- A strict lower bound holds weakly nearby. -/
theorem eventually_gt' {Λ a : ℝ} (h : a < Λ) : ∀ᶠ x in 𝓝 Λ, a ≤ x :=
  (eventually_gt_nhds h).mono fun _ hx => le_of_lt hx

/-- The framed points of the bump with the loop below the crossing. -/
theorem mem_points_bumpLoop {q : E3 × E3 × E3} :
    q ∈ (ofStrips bump fun _ : Fin 1 => squareLoop 1 0 0).points ↔
      ((∃ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (smoothingArc 1) u) ∨
        ∃ u ∈ Icc (-3 : ℝ) 3, q ∈ cubeFibre (smoothingArc (-1)) u) ∨
      ∃ Λ, Outer Λ ∧ q ∈ planarFibre cellK Λ := by
  have hbump : ∀ t, coreFibre bump t = planarFibre cellZ (param 1 t) := fun t =>
    coreFibre_planar isCurlWalk_cellZ contDiff_const rfl (deriv_const _ _)
  have hin : ∀ Λ, Λ < 13 / 16 → planarFibre cellZ Λ = planarFibre cellK Λ := fun Λ h => by
    rw [← add_zero Λ]
    simp only [add_zero]
    simpa using (planarFibre_congr isWalk_cellK isWalk_cellZ (Λ := Λ) (d := 0)
      ((eventually_lt' h).mono fun x hx => by rw [add_zero]; exact chain_cellK_in hx)).symm
  have hout : ∀ Λ, 83 / 16 < Λ → planarFibre cellZ (Λ - 4) = planarFibre cellK Λ := fun Λ h =>
    (planarFibre_congr isWalk_cellK isWalk_cellZ (Λ := Λ) (d := -4)
      ((eventually_gt' h).mono fun x hx => chain_cellK_out hx)).symm
  have hmid : ∀ Λ, 19 / 16 < Λ → Λ < 77 / 16 → planarFibre loopCell Λ = planarFibre cellK Λ :=
    fun Λ h h' => by
    simpa using (planarFibre_congr isWalk_cellK isWalk_loopCell (Λ := Λ) (d := 0)
      (((eventually_gt' h).and (eventually_lt' h')).mono fun x hx => by
        rw [add_zero]; exact chain_cellK_loop hx.1 hx.2)).symm
  rw [mem_points_ofStrips (isStripOn_bump Fin.elim0).contDiff
    fun j => isStripOn_bump_squareLoop_first.contDiff_loop j]
  constructor
  · rintro (⟨t, ht, hq⟩ | ⟨j, τ, hq⟩)
    · have hr := param_mem_range (m := 1) zero_le_one ht
      have hr2 := hr.2
      push_cast at hr2
      rw [hbump] at hq
      rcases le_or_gt |param 1 t - 1| (3 / 16) with h1 | h1
      · refine Or.inl (Or.inl ⟨16 * (param 1 t - 1), ?_, planarFibre_cellZ_one h1 ▸ hq⟩)
        constructor <;> linarith [abs_le.1 h1]
      rcases lt_abs.1 h1 with h | h
      · refine Or.inr ⟨param 1 t + 4, ⟨⟨by linarith [hr.1], by linarith⟩, ?_, ?_⟩, ?_⟩
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
        · rwa [← hout _ (by linarith), add_sub_cancel_right]
      · refine Or.inr ⟨param 1 t, ⟨⟨hr.1, by linarith⟩, h1, ?_⟩, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rwa [← hin _ (by linarith)]
    · set k := ⌊τ + 27 / 64⌋ with hk
      have k1 := Int.floor_le (τ + 27 / 64)
      have k2 := Int.lt_floor_add_one (τ + 27 / 64)
      rw [← hk] at k1 k2
      have e : coreFibre (squareLoop 1 0 0) τ = coreFibre (squareLoop 1 0 0) (τ - k) := by
        have := (coreFibre_periodic (squareLoop_add_one 1 0 0)).sub_int_mul_eq k (x := τ)
        rw [mul_one] at this
        exact this.symm
      rw [e, coreFibre_squareLoop] at hq
      set Λ := 4 * (τ - k) + 5 / 2 with hΛ
      rcases le_or_gt |Λ - 1| (3 / 16) with h1 | h1
      · refine Or.inl (Or.inr ⟨16 * (Λ - 1), ?_, planarFibre_loopCell_one h1 ▸ hq⟩)
        constructor <;> linarith [abs_le.1 h1]
      · have h19 : 19 / 16 < Λ := by
          rcases lt_abs.1 h1 with h | h <;> linarith
        refine Or.inr ⟨Λ, ⟨⟨by linarith, by linarith⟩, h1, ?_⟩, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rwa [← hmid _ h19 (by linarith)]
  · rintro ((⟨u, hu, hq⟩ | ⟨u, hu, hq⟩) | ⟨Λ, ⟨hΛ, h1, h5⟩, hq⟩)
    · obtain ⟨t, ht, e⟩ := exists_param (m := 1) (Λ := 1 + u / 16)
        ⟨by linarith [hu.1], by push_cast; linarith [hu.2]⟩
      refine Or.inl ⟨t, ht, ?_⟩
      rw [hbump, e, planarFibre_cellZ_one (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])]
      convert hq using 2
      ring
    · refine Or.inr ⟨0, (1 + u / 16 - 5 / 2) / 4, ?_⟩
      rw [coreFibre_squareLoop, show 4 * ((1 + u / 16 - 5 / 2) / 4) + 5 / 2 = 1 + u / 16 by ring,
        planarFibre_loopCell_one (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])]
      convert hq using 2
      ring
    · rcases lt_abs.1 h5 with h | h
      · obtain ⟨t, ht, e⟩ := exists_param (m := 1) (Λ := Λ - 4)
          ⟨by linarith, by push_cast; linarith [hΛ.2]⟩
        exact Or.inl ⟨t, ht, by rw [hbump, e, hout _ (by linarith)]; exact hq⟩
      rcases lt_abs.1 h1 with h' | h'
      · refine Or.inr ⟨0, (Λ - 5 / 2) / 4, ?_⟩
        rw [coreFibre_squareLoop, show 4 * ((Λ - 5 / 2) / 4) + 5 / 2 = Λ by ring,
          hmid _ (by linarith) (by linarith)]
        exact hq
      · obtain ⟨t, ht, e⟩ := exists_param (m := 1) (Λ := Λ)
          ⟨hΛ.1, by push_cast; linarith⟩
        exact Or.inl ⟨t, ht, by rw [hbump, e, hin _ (by linarith)]; exact hq⟩

end FurtherTheory.CrossingCurl
