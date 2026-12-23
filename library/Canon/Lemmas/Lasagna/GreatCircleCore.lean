/-
A copy of the core of the handle of S² × D².
-/
import Canon.Lemmas.Kirby.ZeroTraceUnknot
import Canon.Lemmas.Lasagna.CoreFilling.EmptyBoundary
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.HandleBall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A copy of the core in `S² × D²`

In `S² × D²`, the 0-trace of the great circle, the rays through the parallel `t ↦ T (t, 1/2)`
make a graph over the northern hemisphere.  The formula of this graph, bent off its pole below
the equator, continues it to a disc over the southern hemisphere with disc coordinates in the
handle between `0` and `1`.  Together with a shrunk 0-handle it is a filling by cores of the
cable with one copy.

## Main definitions and results

* `Lasagna.GreatCircleCore.coreMap`: the graph, over the stereographic coordinate of the handle.
* `Lasagna.GreatCircleCore.exists_isCoreFilling`: the filling.
-/

open scoped Manifold ContDiff
open Metric Module Filter Topology
open Kirby.UnknotZeroTrace hiding disc

noncomputable section

namespace Lasagna.GreatCircleCore

open Knot (SphereTube.tubeFun)

/-- The identity on nonnegative numbers, bent to stay above `-1/4`. -/
def bend (s : ℝ) : ℝ := s * Real.smoothTransition (1 + 4 * s)

theorem bend_of_nonneg {s : ℝ} (hs : 0 ≤ s) : bend s = s := by
  rw [bend, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem neg_quarter_le_bend (s : ℝ) : -(1 / 4) ≤ bend s := by
  rcases le_total 0 s with hs | hs
  · rw [bend_of_nonneg hs]
    linarith
  rcases le_total (1 + 4 * s) 0 with h | h
  · rw [bend, Real.smoothTransition.zero_of_nonpos h, mul_zero]
    norm_num
  · rw [bend]
    nlinarith [Real.smoothTransition.le_one (1 + 4 * s), Real.smoothTransition.nonneg (1 + 4 * s)]

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.add
    (contDiff_const.mul contDiff_id)))

/-- The disc coordinate of the copy of the core. -/
def profile (w : ℂ) : ℝ := (2 * √(1 + 2 * bend (‖w‖ ^ 2 - 1)))⁻¹

theorem one_add_two_bend_pos (s : ℝ) : 0 < 1 + 2 * bend s := by
  linarith [neg_quarter_le_bend s]

theorem profile_pos (w : ℂ) : 0 < profile w :=
  inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (one_add_two_bend_pos _)))

theorem profile_sq (w : ℂ) : profile w ^ 2 = (4 * (1 + 2 * bend (‖w‖ ^ 2 - 1)))⁻¹ := by
  rw [profile, inv_pow, mul_pow, Real.sq_sqrt (one_add_two_bend_pos _).le]
  norm_num

theorem profile_lt_one (w : ℂ) : profile w < 1 := by
  refine (sq_lt_one_iff₀ (profile_pos w).le).1 ?_
  rw [profile_sq]
  exact inv_lt_one_of_one_lt₀ (by linarith [neg_quarter_le_bend (‖w‖ ^ 2 - 1)])

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have h : ContDiff ℝ ∞ fun w : ℂ => 1 + 2 * bend (‖w‖ ^ 2 - 1) :=
    contDiff_const.add (contDiff_const.mul (contDiff_bend.comp
      ((contDiff_norm_sq ℝ).sub contDiff_const)))
  exact (contDiff_const.mul (h.sqrt fun w => (one_add_two_bend_pos _).ne')).inv fun w =>
    (mul_pos two_pos (Real.sqrt_pos.2 (one_add_two_bend_pos _))).ne'

theorem profile_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : profile w = 1 / 2 := by
  rw [profile, hw]
  norm_num [bend_of_nonneg le_rfl]

theorem norm_profile_lt_one (w : ℂ) : ‖((profile w : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (profile_pos w).le]
  exact profile_lt_one w

/-- The copy of the core, over the stereographic coordinate of the handle. -/
def coreMap (w : ℂ) : Space := handleMap (w, (profile w : ℂ))

/-- The distance from the origin of the ball of the point over a circle of radius `c`. -/
def radius (c : ℝ) : ℝ := √(5 * (2 * c ^ 2 - 1) / (c ^ 2 * (8 * c ^ 2 - 3)))

theorem radius_one : radius 1 = 1 := by norm_num [radius]

theorem radius_two : radius 2 = √(35 / 116) := by norm_num [radius]

theorem radius_two_pos : 0 < radius 2 := by rw [radius_two]; positivity

theorem radius_two_lt_one : radius 2 < 1 := by
  rw [radius_two, Real.sqrt_lt' one_pos]
  norm_num

theorem radius_den_pos {c : ℝ} (hc : 1 ≤ c) : 0 < c ^ 2 * (8 * c ^ 2 - 3) := by
  have : 1 ≤ c ^ 2 := one_le_pow₀ hc
  exact mul_pos (by linarith) (by linarith)

theorem radius_mem {c : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2) : radius c ∈ Set.Icc (radius 2) 1 := by
  obtain ⟨h1, h2⟩ := hc
  have hm : 1 ≤ c ^ 2 := one_le_pow₀ h1
  have hm' : c ^ 2 ≤ 4 := by nlinarith
  have hd := radius_den_pos h1
  constructor
  · rw [radius_two]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hd]
    nlinarith
  · rw [radius, Real.sqrt_le_one, div_le_one hd]
    nlinarith

theorem eq_two_of_radius_eq {c : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) 2) (h : radius c = radius 2) :
    c = 2 := by
  obtain ⟨h1, h2⟩ := hc
  have hm : 1 ≤ c ^ 2 := one_le_pow₀ h1
  have hd := radius_den_pos h1
  rw [radius_two, radius, Real.sqrt_inj (div_nonneg (by nlinarith) hd.le) (by norm_num),
    div_eq_iff hd.ne'] at h
  have h4 : (c ^ 2 - 4) * (280 * c ^ 2 - 145) = 0 := by linarith
  have h5 : c ^ 2 = 4 := by
    rcases mul_eq_zero.1 h4 with h | h <;> linarith
  nlinarith

theorem continuousOn_radius : ContinuousOn radius (Set.Icc 1 2) := fun c hc => by
  have h : ContinuousAt (fun x : ℝ => 5 * (2 * x ^ 2 - 1) / (x ^ 2 * (8 * x ^ 2 - 3))) c :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (radius_den_pos hc.1).ne'
  exact h.sqrt.continuousWithinAt

theorem exists_radius_eq {ρ : ℝ} (hρ : ρ ∈ Set.Icc (radius 2) 1) :
    ∃ c ∈ Set.Icc (1 : ℝ) 2, radius c = ρ :=
  intermediate_value_Icc' one_le_two continuousOn_radius (by rwa [radius_one])

theorem hasDerivAt_radius_two : ∃ d < 0, HasDerivAt radius d 2 := by
  have h2 := hasDerivAt_pow 2 (2 : ℝ)
  have hnum := ((h2.const_mul (2 : ℝ)).sub_const 1).const_mul (5 : ℝ)
  have hden := h2.mul ((h2.const_mul (8 : ℝ)).sub_const 3)
  refine ⟨_, ?_, (hnum.fun_div hden (by norm_num)).sqrt (by norm_num)⟩
  norm_num
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- The point of the unit circle with parameter `t`. -/
def unit (t : ℝ) : ℂ := cmk (Real.cos t) (Real.sin t)

theorem norm_smul_unit {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : ‖c • unit t‖ = c := by
  have h : ‖unit t‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    simp [unit, ← sq]
  rw [norm_smul, h, Real.norm_of_nonneg hc, mul_one]

theorem eq_norm_smul_unit_arg {w : ℂ} (hw : w ≠ 0) : w = ‖w‖ • unit w.arg := by
  have hn := norm_ne_zero_iff.2 hw
  rw [unit, smul_cmk, Complex.cos_arg hw, Complex.sin_arg]
  apply Complex.ext <;> simp <;> field_simp

/-- The parallel of disc coordinate `1/2` of the untwisted tube, in `ℝ⁴`. -/
def parallel (t : ℝ) : R4 := Knot.SphereTube.tubeFun 0 (t, 1 / 2)

theorem norm_parallel (t : ℝ) : ‖parallel t‖ = 1 := Knot.SphereTube.norm_tubeFun 0 _

theorem norm_smul_parallel {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : ‖c • parallel t‖ = c := by
  rw [norm_smul, norm_parallel, Real.norm_of_nonneg hc, mul_one]

/-- A point of the handle outside the rim is a point of the ball, at the point of `ℝ⁴` with the
coordinates of `ballBack`. -/
theorem ballMap_ballBack {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖) (h2 : ‖q.2‖ ≤ 1) :
    ‖ballBack (coords (handleMap q))‖ ≤ 1 ∧
      ballMap (ballBack (coords (handleMap q))) = handleMap q := by
  have key : ∃ p : R4, ‖p‖ ≤ 1 ∧ ballMap p = handleMap q := by
    rcases exists_preimage (handleMap q) with h | ⟨q', h1', h2', h⟩
    · exact h
    · have e : q' = q := by
        rw [← handleBack_handleMap h2', h, handleBack_handleMap h2]
      subst e
      exact ⟨_, Kirby.DottedUnknot.norm_handleFun_le h1',
        ballMap_handleFun (le_antisymm h1' h1) h2⟩
  obtain ⟨p, hp, hpe⟩ := key
  rw [← hpe, ballBack_ballMap hp]
  exact ⟨hp, rfl⟩

/-- The radius through a point of the parallel is the copy of the core outside the unit circle. -/
theorem ballBack_coreMap {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    ballBack (coords (coreMap (c • unit t))) = radius c • parallel t := by
  have hn := norm_smul_unit (zero_le_one.trans hc) t
  have hz := profile_sq (c • unit t)
  have hm : 1 ≤ c ^ 2 := one_le_pow₀ hc
  rw [hn, bend_of_nonneg (by linarith)] at hz
  have hz' : profile (c • unit t) ^ 2 = (4 * (2 * c ^ 2 - 1))⁻¹ := by rw [hz]; ring
  have hp := profile_pos (c • unit t)
  have hle := (norm_profile_lt_one (c • unit t)).le
  rw [coreMap, coords_handleMap hle]
  set z := profile (c • unit t) with hzdef
  have hz2 : 2 / (1 + z ^ 2) * z ^ 2 = 2 / (8 * c ^ 2 - 3) := by
    have hb : ∀ B : ℝ, 0 < B → 2 / (1 + B⁻¹) * B⁻¹ = 2 / (B + 1) := fun B hB => by field_simp
    rw [hz', hb _ (by linarith)]
    congr 1
    ring
  have hst : ‖stretch (z : ℂ)‖ ^ 2 = 2 / (8 * c ^ 2 - 3) := by
    rw [norm_stretch_sq, Complex.norm_real, Real.norm_of_nonneg hp.le, hz2]
  have hu : capInv 1 (capVec (-1) (c • unit t)) = c⁻¹ • unit t := by
    obtain ⟨h0, h1, h2⟩ := capVec_apply (-1) (c • unit t)
    have : c ≠ 0 := by linarith
    have : 1 + c ^ 2 ≠ 0 := by positivity
    have e : 1 + 1 * ((1 + c ^ 2)⁻¹ * (-1 * (1 - c ^ 2))) = 2 * c ^ 2 / (1 + c ^ 2) := by
      field_simp
      ring
    rw [capInv, h0, h1, h2, hn, e, smul_cmk]
    apply Complex.ext <;> simp [unit] <;> field_simp
  have hun : ‖c⁻¹ • unit t‖ = c⁻¹ := norm_smul_unit (by positivity) t
  have hr0 : 0 ≤ radius c := Real.sqrt_nonneg _
  have hs2 : (√(1 + (1 / 2 : ℝ) ^ 2))⁻¹ ^ 2 = 4 / 5 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hρ : ∀ x : ℝ, 0 ≤ x → x ^ 2 = radius c ^ 2 * (4 / 5) →
      x = radius c * (√(1 + (1 / 2 : ℝ) ^ 2))⁻¹ := fun x hx h => by
    refine (pow_left_inj₀ hx (mul_nonneg hr0 (by positivity)) two_ne_zero).1 ?_
    rw [h, mul_pow, hs2]
  have hr : radius c ^ 2 = 5 * (2 * c ^ 2 - 1) / (c ^ 2 * (8 * c ^ 2 - 3)) :=
    Real.sq_sqrt (div_nonneg (by nlinarith) (radius_den_pos hc).le)
  have hne : c ≠ 0 := by linarith
  have hden : 8 * c ^ 2 - 3 ≠ 0 := by linarith
  have hA : √(1 - ‖stretch (z : ℂ)‖ ^ 2 / 2) * c⁻¹ = radius c * (√(1 + (1 / 2 : ℝ) ^ 2))⁻¹ := by
    refine hρ _ (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt, hst, hr]
    · field_simp
      ring
    · have := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_stretch_le hle)
      linarith
  have hB : √(1 - ‖c⁻¹ • unit t‖ ^ 2 / 2) * (√(2 / (1 + z ^ 2)) * z) =
      radius c * (√(1 + (1 / 2 : ℝ) ^ 2))⁻¹ * (1 / 2) := by
    refine (pow_left_inj₀ (by positivity)
      (mul_nonneg (mul_nonneg hr0 (by positivity)) (by norm_num))
      two_ne_zero).1 ?_
    rw [hun, mul_pow, mul_pow, mul_pow, mul_pow, hs2, Real.sq_sqrt,
      Real.sq_sqrt (by positivity), hr, hz2]
    · field_simp
      ring
    · have : c⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc)
      linarith
  unfold ballBack parallel Knot.SphereTube.tubeFun
  simp only [hu]
  ext i
  fin_cases i <;>
    simp [Knot.SphereTube.twist, Knot.SphereTube.rho, stretch, toPlane, unit] at hA hB ⊢
  · linear_combination (Real.cos t) * hA
  · linear_combination (Real.sin t) * hA
  · linear_combination hB

theorem coreMap_smul_unit {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    coreMap (c • unit t) = ballMap (radius c • parallel t) := by
  rw [← ballBack_coreMap hc t]
  exact (ballMap_ballBack (by rw [norm_smul_unit (zero_le_one.trans hc)]; exact hc)
    (norm_profile_lt_one _).le).2.symm

/-- The model of `S² × D²`. -/
abbrev Model : ModelWithCorners ℝ (R2 × R2)
    (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2)) :=
  (𝓡 2).prod (𝓡∂ 2)

/-- The open domain on which the handle map is smooth. -/
def handleDomain : Set (ℂ × ℂ) := {q | ‖q.2‖ < 1}

theorem isOpen_handleDomain : IsOpen handleDomain :=
  isOpen_lt continuous_snd.norm continuous_const

theorem contMDiffOn_handleMap : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) Model ∞ handleMap handleDomain := by
  intro q hq
  have hst : ContDiff ℝ ∞ fun r : ℂ × ℂ => stretch r.2 := by
    refine (ContDiff.sqrt ?_ fun r => (by positivity)).smul (contDiff_toPlane.comp contDiff_snd)
    exact contDiff_const.div (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))
      fun r => by positivity
  exact ((contMDiff_cap _).contMDiffAt.comp q
    contDiff_fst.contDiffAt.contMDiffAt).contMDiffWithinAt.prodMk
      (contMDiffWithinAt_toDisc_comp hst.contDiffAt
        (fun r hr => norm_stretch_le (le_of_lt hr)) hq)

theorem mdifferentiableAt_handleMap {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) Model handleMap q :=
  ((contMDiffOn_handleMap.contMDiffAt (isOpen_handleDomain.mem_nhds hq)).mdifferentiableAt
    (by simp))

/-- The differential of the handle map is injective off the rim of its disc. -/
theorem mfderiv_handleMap_injective {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) Model handleMap q) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (id : ℂ × ℂ → ℂ × ℂ) q
      ((mfderiv Model 𝓘(ℝ, ℂ × ℂ) (handleBack ∘ coords) (handleMap q)).comp
        (mfderiv 𝓘(ℝ, ℂ × ℂ) Model handleMap q)) := by
    refine ((mdifferentiableAt_back (differentiableAt_handleBack hq.le)).hasMFDerivAt.comp q
      (mdifferentiableAt_handleMap hq).hasMFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_handleDomain.mem_nhds hq] with r hr
    exact (handleBack_handleMap (le_of_lt hr)).symm
  intro u v huv
  have e := h.mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, ℂ × ℂ)))
  have hu := congrArg (fun D => D u) e
  have hv := congrArg (fun D => D v) e
  exact hu.symm.trans ((congrArg _ huv).trans hv)

theorem disc_ne_zero {p : R4} (hp : ‖p‖ < 1) : Kirby.UnknotZeroTrace.disc p ≠ 0 := fun h => by
  obtain ⟨x, -, hx⟩ := mem_boundaryTorus_of_disc_eq_zero hp.le h
  rw [← hx, norm_eq_of_mem_sphere] at hp
  exact lt_irrefl _ hp

theorem mdifferentiableAt_ballMap {p : R4} (hp : ‖p‖ < 1) :
    MDifferentiableAt (𝓡 4) Model ballMap p :=
  ((isLocalDiffeomorphWithinAt_ballMap hp.le (disc_ne_zero hp)).1.contMDiffAt
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp))
      ball_subset_closedBall)).mdifferentiableAt (by simp)

/-- Curves that agree near a time have the same velocity, computed through different maps. -/
theorem mk_mfderiv_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → Space} {g : G → Space} {γ : ℝ → F}
    {δ : ℝ → G} {u : F} {v : G} {τ : ℝ} {x : F} {y : G} (hx : γ τ = x) (hy : δ τ = y)
    (hγ : HasDerivAt γ u τ) (hδ : HasDerivAt δ v τ)
    (hf : MDifferentiableAt 𝓘(ℝ, F) Model f x) (hg : MDifferentiableAt 𝓘(ℝ, G) Model g y)
    (h : f ∘ γ =ᶠ[𝓝 τ] g ∘ δ) :
    (⟨f x, mfderiv 𝓘(ℝ, F) Model f x u⟩ : TangentBundle Model Space) =
      ⟨g y, mfderiv 𝓘(ℝ, G) Model g y v⟩ := by
  subst hx hy
  have h1 := (hf.hasMFDerivAt.comp τ hγ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h.symm
  have h2 := hg.hasMFDerivAt.comp τ hδ.hasFDerivAt.hasMFDerivAt
  have e := congrArg (fun D => D (1 : ℝ)) (h2.mfderiv.symm.trans h1.mfderiv)
  refine Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq ?_)
  exact ((congrArg (mfderiv 𝓘(ℝ, F) Model f (γ τ)) (one_smul ℝ u)).symm.trans e.symm).trans
    (congrArg (mfderiv 𝓘(ℝ, G) Model g (δ τ)) (one_smul ℝ v))

/-- The stereographic coordinate of the handle, over the plane of the disc. -/
def lift : R2 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (cmk 2 0) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (cmk 0 (-2))

theorem lift_apply (y : R2) : lift y = cmk (2 * y 0) (-2 * y 1) := by
  apply Complex.ext <;> simp [lift] <;> ring

theorem lift_injective : Function.Injective lift := fun x y h => by
  rw [lift_apply, lift_apply] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp at h0 h1
  ext i
  fin_cases i <;> assumption

theorem norm_lift (y : R2) : ‖lift y‖ = 2 * ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [lift_apply, Complex.sq_norm, Complex.normSq_apply, mul_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp
  ring

theorem lift_circle (c t : ℝ) :
    lift !₂[c / 2 * Real.cos t, -(c / 2 * Real.sin t)] = c • unit t := by
  rw [lift_apply]
  apply Complex.ext <;> simp [unit] <;> ring

/-- The handle coordinates of the copy of the core. -/
def graph (y : R2) : ℂ × ℂ := (lift y, (profile (lift y) : ℂ))

theorem contDiff_graph : ContDiff ℝ ∞ graph :=
  lift.contDiff.prodMk (Complex.ofRealCLM.contDiff.comp (contDiff_profile.comp lift.contDiff))

theorem graph_mem (y : R2) : ‖(graph y).2‖ < 1 := norm_profile_lt_one _

/-- The parametrisation of the surface, over the plane. -/
def param (y : R2) : Space := handleMap (graph y)

theorem param_eq_coreMap (y : R2) : param y = coreMap (lift y) := rfl

theorem contMDiff_param : ContMDiff 𝓘(ℝ, R2) Model ∞ param :=
  contMDiffOn_handleMap.comp_contMDiff contDiff_graph.contMDiff graph_mem

theorem param_injective : Function.Injective param := fun x y h => by
  have e := congrArg (fun z => handleBack (coords z)) h
  simp only [param, handleBack_handleMap (graph_mem _).le] at e
  exact lift_injective (congrArg Prod.fst e)

theorem mfderiv_param (y v : R2) :
    mfderiv 𝓘(ℝ, R2) Model param y v =
      mfderiv 𝓘(ℝ, ℂ × ℂ) Model handleMap (graph y) (fderiv ℝ graph y v) :=
  congrArg (fun D => D v) ((mdifferentiableAt_handleMap (graph_mem y)).hasMFDerivAt.comp y
    ((contDiff_graph.differentiable (by simp)) y).hasFDerivAt.hasMFDerivAt).mfderiv

theorem fst_fderiv_graph (y v : R2) : (fderiv ℝ graph y v).1 = lift v := by
  have h := lift.hasFDerivAt.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_profile.comp lift.contDiff)).differentiable
      (by simp) y).hasFDerivAt
  exact congrArg (fun D => (D v).1) h.fderiv

theorem mfderiv_param_injective (y : R2) :
    Function.Injective (mfderiv 𝓘(ℝ, R2) Model param y) := fun u v h => by
  have h' := (mfderiv_param y u).symm.trans (h.trans (mfderiv_param y v))
  exact lift_injective ((fst_fderiv_graph y u).symm.trans
    ((congrArg Prod.fst (mfderiv_handleMap_injective (graph_mem y) h')).trans
      (fst_fderiv_graph y v)))

/-- The vector of the handle coordinates that the framing is the image of. -/
def framingVector : ℂ × ℂ := (0, ((√7)⁻¹ : ℝ) • Complex.I)

/-- The framing of the surface, over the plane. -/
def field (y : R2) : TangentBundle Model Space :=
  ⟨param y, mfderiv 𝓘(ℝ, ℂ × ℂ) Model handleMap (graph y) framingVector⟩

theorem contMDiff_field : ContMDiff 𝓘(ℝ, R2) Model.tangent ∞ field := by
  have hσ : ContMDiff 𝓘(ℝ, R2) 𝓘(ℝ, ℂ × ℂ).tangent ∞
      fun y => (⟨graph y, framingVector⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) := fun y => by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contDiff_graph.contMDiff y, ?_⟩
    exact contMDiffAt_const (c := framingVector) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp)
  have h := (contMDiffOn_handleMap.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    isOpen_handleDomain.uniqueMDiffOn).comp_contMDiff hσ fun y => graph_mem y
  convert h using 1
  exact funext fun y =>
    (tangentMapWithin_eq_tangentMap (p := ⟨graph y, framingVector⟩)
      (isOpen_handleDomain.uniqueMDiffOn _ (graph_mem y))
      (mdifferentiableAt_handleMap (graph_mem y))).symm

theorem field_ne (y v : R2) : field y ≠ ⟨param y, mfderiv 𝓘(ℝ, R2) Model param y v⟩ := fun h => by
  have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  rw [mfderiv_param] at h2
  have h3 := mfderiv_handleMap_injective (graph_mem y) h2
  have h4 : lift v = 0 := (fst_fderiv_graph y v).symm.trans (congrArg Prod.fst h3).symm
  obtain rfl : v = 0 := lift_injective (h4.trans (map_zero lift).symm)
  rw [map_zero] at h3
  have h5 : framingVector = 0 := h3
  simpa [framingVector] using congrArg (fun q : ℂ × ℂ => q.2.im) h5

local instance : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiIsManifold

/-- The surface, as a map of the disc. -/
def coreDisc (s : Disc) : Space := param s.val

theorem mfderiv_coreDisc (s : Disc) (v : TangentSpace (𝓡∂ 2) s) :
    mfderiv (𝓡∂ 2) Model coreDisc s v =
      mfderiv 𝓘(ℝ, R2) Model param s.val (mvfderiv (𝓡∂ 2) (Disc.val : Disc → R2) s v) := by
  have h := HasMFDerivAt.comp s ((contMDiff_param s.val).mdifferentiableAt (by simp)).hasMFDerivAt
    ((Disc.contMDiff_val.mdifferentiable (by simp)) s).hasMFDerivAt
  have e : coreDisc = param ∘ (Disc.val : Disc → R2) := rfl
  rw [e, h.mfderiv]
  rfl

/-- The framing along the surface. -/
def coreField (s : Disc) : TangentBundle Model Space := field s.val

/-- The surface. -/
def coreSurface : Surface Model Space where
  carrier := Set.range coreDisc
  boundary := coreDisc '' (𝓡∂ 2).boundary Disc
  frames := {p | ∃ (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (Disc.orientation.toFun s) ∧
    p = (⟨coreDisc s, mfderiv (𝓡∂ 2) Model coreDisc s (b 0)⟩,
      ⟨coreDisc s, mfderiv (𝓡∂ 2) Model coreDisc s (b 1)⟩)}
  normal := Set.range coreField
  exists_parametrization' := ⟨Disc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Disc.orientation, coreDisc, coreField,
    contMDiff_param.comp Disc.contMDiff_val,
    fun _ _ h => Disc.ext (param_injective h),
    fun s u v h => (FlatDisc.bijective_mvfderiv_val s).1 (mfderiv_param_injective _
      ((mfderiv_coreDisc s u).symm.trans (h.trans (mfderiv_coreDisc s v)))),
    contMDiff_field.comp Disc.contMDiff_val, fun _ => rfl,
    fun s v h => field_ne s.val _ (h.trans (congrArg (fun e => (⟨param s.val, e⟩ :
      TangentBundle Model Space)) (mfderiv_coreDisc s v))),
    rfl, rfl, rfl, rfl⟩

theorem mem_frames {y u v : R2} (hy : ‖y‖ ≤ 1) (hd : 0 < u 0 * v 1 - u 1 * v 0) :
    ((⟨param y, mfderiv 𝓘(ℝ, R2) Model param y u⟩,
      ⟨param y, mfderiv 𝓘(ℝ, R2) Model param y v⟩) :
        TangentBundle Model Space × TangentBundle Model Space) ∈ coreSurface.frames := by
  obtain ⟨s, b, hb, rfl, rfl, rfl⟩ := FlatDisc.exists_basis hy hd
  refine ⟨s, b, hb, ?_⟩
  rw [mfderiv_coreDisc, mfderiv_coreDisc]
  rfl

/-- One copy of the single component. -/
abbrev oneCopy : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 1, fun _ => 0)

/-- The one strand. -/
abbrev strand : Strand oneCopy := ⟨0, Sum.inl 0⟩

theorem strand_eq : ∀ a : Strand oneCopy, a = strand := by
  rintro ⟨i, j | j⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg (fun x : Fin 1 => (⟨0, Sum.inl x⟩ : Strand oneCopy)) (Subsingleton.elim j 0)
  · exact j.elim0

theorem point_strand : strand.point = 1 / 2 := by
  simp [Strand.point, copyRadius]

theorem direction_strand : strand.direction = 1 := rfl

/-- The cable with one copy. -/
abbrev oneCable : SphereLink := cable (Knot.SphereTube.tube 0) oneCopy

theorem coe_tube (t : ℝ) :
    (Knot.SphereTube.tube 0 0 (t, strand.point) : R4) = parallel t := by
  rw [point_strand]
  rfl

theorem coe_strandCurve (t : ℝ) :
    (strandCurve (Knot.SphereTube.tube 0) strand t : R4) = parallel t := by
  rw [strandCurve, direction_strand, one_mul, coe_tube]

/-- The circle of radius `c` of the stereographic coordinate, in the plane of the disc. -/
def circle (c t : ℝ) : R2 := !₂[c / 2 * Real.cos t, -(c / 2 * Real.sin t)]

theorem norm_circle {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : ‖circle c t‖ = c / 2 := by
  have h := norm_lift (circle c t)
  rw [circle, lift_circle, norm_smul_unit hc] at h
  rw [circle]
  linarith

theorem param_circle {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    param (circle c t) = ballMap (radius c • parallel t) := by
  rw [param_eq_coreMap, circle, lift_circle, coreMap_smul_unit hc]

theorem eq_circle {y : R2} (hy : y ≠ 0) : y = circle ‖lift y‖ (lift y).arg :=
  lift_injective (by
    rw [circle, lift_circle]
    exact eq_norm_smul_unit_arg fun h => hy (lift_injective (h.trans (map_zero lift).symm)))

theorem carrier_oneCable :
    (Subtype.val '' oneCable.carrier : Set R4) = Set.range parallel := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩, rfl⟩
    obtain rfl := strand_eq a
    exact ⟨t, (coe_strandCurve t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨_, ⟨strand, t, 1, one_pos, rfl⟩, rfl⟩, coe_strandCurve t⟩

/-- The shrunk 0-handle, read in `ℝ⁴`. -/
def innerMap (p : R4) : Space := ballMap (radius 2 • p)

theorem mdifferentiableAt_innerMap {p : R4} (hp : ‖p‖ ≤ 1) :
    MDifferentiableAt (𝓡 4) Model innerMap p := by
  refine (mdifferentiableAt_ballMap ?_).comp p
    (differentiableAt_id.const_smul (radius 2)).mdifferentiableAt
  rw [norm_smul, Real.norm_of_nonneg radius_two_pos.le]
  exact (mul_le_of_le_one_right radius_two_pos.le hp).trans_lt radius_two_lt_one

theorem image_oneCable :
    (fun q : sphere (0 : R4) 1 => innerMap q) '' oneCable.carrier =
      Set.range fun t => param (circle 2 t) := by
  rw [show (fun q : sphere (0 : R4) 1 => innerMap q) = innerMap ∘ Subtype.val from rfl,
    Set.image_comp, carrier_oneCable, ← Set.range_comp]
  exact congrArg Set.range (funext fun t => (param_circle one_le_two t).symm)

theorem coreDisc_image_boundary :
    coreDisc '' (𝓡∂ 2).boundary Disc = Set.range fun t => param (circle 2 t) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hn := (Disc.norm_val_eq_one_iff s).2 hs
    have h0 : s.val ≠ 0 := fun h => by simp [h] at hn
    refine ⟨(lift s.val).arg, congrArg param ?_⟩
    conv_rhs => rw [eq_circle h0, norm_lift, hn, mul_one]
  · rintro ⟨t, rfl⟩
    have hn : ‖circle 2 t‖ = 1 := by rw [norm_circle zero_le_two]; norm_num
    exact ⟨Disc.mk _ hn.le,
      (Disc.norm_val_eq_one_iff _).1 ((congrArg norm (Disc.val_mk _ _)).trans hn),
      congrArg param (Disc.val_mk _ _)⟩

theorem carrier_inter_innerBall :
    coreSurface.carrier ∩ innerMap '' closedBall 0 1 = Set.range fun t => param (circle 2 t) := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, p, hp, he⟩
    rw [mem_closedBall_zero_iff] at hp
    set w := lift s.val with hw
    have hq : ‖radius 2 • p‖ ≤ radius 2 := by
      rw [norm_smul, Real.norm_of_nonneg radius_two_pos.le]
      exact mul_le_of_le_one_right radius_two_pos.le hp
    have hq1 := hq.trans radius_two_lt_one.le
    rcases le_or_gt ‖w‖ 1 with h | h
    · obtain ⟨h1, h2⟩ := eq_handleFun_of_ballMap_eq (q := graph s.val) hq1 h
        (graph_mem _).le he
      have h3 := (Kirby.DottedUnknot.norm_handleFun_eq_one_iff _).2 h1
      rw [← h2] at h3
      linarith [radius_two_lt_one]
    · have h0 : s.val ≠ 0 := fun e => by simp [hw, e] at h; linarith
      have hc : ‖w‖ ≤ 2 := by rw [hw, norm_lift]; linarith [s.norm_val_le]
      have e := eq_circle h0
      have h2 : innerMap p = ballMap (radius ‖w‖ • parallel w.arg) := by
        rw [he, ← param_circle h.le, ← e]
        rfl
      have hr := radius_mem ⟨h.le, hc⟩
      have hn : ‖radius ‖w‖ • parallel w.arg‖ = radius ‖w‖ :=
        norm_smul_parallel (radius_two_pos.le.trans hr.1) _
      have h3 : radius 2 • p = radius ‖w‖ • parallel w.arg := by
        rw [← ballBack_ballMap hq1, ← ballBack_ballMap (hn.trans_le hr.2)]
        exact congrArg (fun z => ballBack (coords z)) h2
      have h4 : ‖w‖ = 2 := eq_two_of_radius_eq ⟨h.le, hc⟩
        (le_antisymm (hn.symm.trans_le (h3 ▸ hq)) hr.1)
      refine ⟨w.arg, congrArg param ?_⟩
      rw [← h4]
      exact e.symm
  · rintro ⟨t, rfl⟩
    refine ⟨?_, parallel t, mem_closedBall_zero_iff.2 (norm_parallel t).le,
      (param_circle one_le_two t).symm⟩
    exact ⟨Disc.mk _ ((norm_circle zero_le_two t).trans (by norm_num)).le,
      congrArg param (Disc.val_mk _ _)⟩

theorem carrier_inter_boundary : coreSurface.carrier ∩ Model.boundary Space = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨⟨s, rfl⟩, hx⟩
  rw [ModelWithCorners.boundary_of_boundaryless_left] at hx
  have h1 : ‖(coreDisc s).2.val‖ = 1 := (Disc.norm_val_eq_one_iff _).2 hx.2
  have hz := graph_mem s.val
  rw [show (coreDisc s).2.val = stretch (graph s.val).2 from
    val_toDisc (norm_stretch_le hz.le), ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    norm_stretch_sq, div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)] at h1
  nlinarith [pow_lt_one₀ (norm_nonneg _) hz two_ne_zero]

theorem contDiff_parallel : ContDiff ℝ ∞ parallel :=
  (Knot.SphereTube.contDiff_tubeFun 0).comp (contDiff_id.prodMk contDiff_const)

theorem mem_frames_tangents (t c : ℝ) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧
      ((⟨innerMap (parallel t), mfderiv (𝓡 4) Model innerMap (parallel t) (a • parallel t)⟩,
        ⟨innerMap (parallel t),
          mfderiv (𝓡 4) Model innerMap (parallel t) (c • deriv parallel t)⟩) :
        TangentBundle Model Space × TangentBundle Model Space) ∈ coreSurface.frames := by
  obtain ⟨d, hd, hr⟩ := hasDerivAt_radius_two
  refine ⟨-d / radius 2, div_pos (neg_pos.2 hd) radius_two_pos, ?_⟩
  have e : ∀ a b : ℝ, (!₂[a, b] : R2) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun a b => by
    ext i
    fin_cases i <;> simp
  have hf := mdifferentiableAt_innerMap (norm_parallel t).le
  have hg : ∀ y, MDifferentiableAt 𝓘(ℝ, R2) Model param y := fun y =>
    (contMDiff_param y).mdifferentiableAt (by simp)
  have h1 : HasDerivAt (fun s => circle (2 - s) t)
      !₂[-(Real.cos t / 2), Real.sin t / 2] 0 := by
    have hs : HasDerivAt (fun s : ℝ => (2 - s) / 2) (-(1 / 2)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 2).div_const 2).congr_deriv (by ring)
    simp only [circle, e]
    refine (((hs.mul_const (Real.cos t)).smul_const _).add
      ((hs.mul_const (Real.sin t)).neg.smul_const _)).congr_deriv ?_
    module
  have h2 : HasDerivAt (fun s => (radius (2 - s) / radius 2) • parallel t)
      ((-d / radius 2) • parallel t) 0 := by
    have h := hr.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 2) (by simp)
    refine ((h.div_const (radius 2)).smul_const (parallel t)).congr_deriv ?_
    simp
  have hE : param ∘ (fun s => circle (2 - s) t) =ᶠ[𝓝 0]
      innerMap ∘ fun s => (radius (2 - s) / radius 2) • parallel t := by
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    simp only [Function.comp_apply, innerMap, smul_smul,
      mul_div_cancel₀ _ radius_two_pos.ne']
    exact param_circle (by rw [Set.mem_Iio] at hs; linarith) t
  have f1 := mk_mfderiv_eq (x := circle 2 t) (y := parallel t) (by simp)
    (by simp [radius_two_pos.ne']) h1 h2 (hg _) hf hE
  have h3 : HasDerivAt (fun s => circle 2 (t + c * s))
      !₂[-(c * Real.sin t), -(c * Real.cos t)] 0 := by
    have ha : HasDerivAt (fun s : ℝ => t + c * s) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add t
    have hcos := (Real.hasDerivAt_cos t).comp_of_eq (0 : ℝ) ha (by simp)
    have hsin := (Real.hasDerivAt_sin t).comp_of_eq (0 : ℝ) ha (by simp)
    simp only [circle, e, div_self (two_ne_zero' ℝ), one_mul]
    refine ((hcos.smul_const _).add (hsin.neg.smul_const _)).congr_deriv ?_
    module
  have h4 : HasDerivAt (fun s => parallel (t + c * s)) (c • deriv parallel t) 0 := by
    have ha : HasDerivAt (fun s : ℝ => t + c * s) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add t
    exact (contDiff_parallel.differentiable (by simp) t).hasDerivAt.scomp_of_eq (0 : ℝ) ha
      (by simp)
  have f2 := mk_mfderiv_eq (g := innerMap) (x := circle 2 t) (y := parallel t) (by simp) (by simp)
    h3 h4 (hg _) hf (Filter.Eventually.of_forall fun s => param_circle one_le_two (t + c * s))
  have hfr := mem_frames (y := circle 2 t) (u := !₂[-(Real.cos t / 2), Real.sin t / 2])
    (v := !₂[-(c * Real.sin t), -(c * Real.cos t)])
    ((norm_circle zero_le_two t).trans (by norm_num)).le (by
      simp
      nlinarith [Real.cos_sq_add_sin_sq t])
  rwa [f1, f2] at hfr

/-- A function of the square of a variable has derivative zero at the origin. -/
theorem hasDerivAt_comp_sq {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun s => f (s ^ 2)) 0 0 := by
  exact (hf.hasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_pow 2 (0 : ℝ)) (by simp)).congr_deriv
    (by simp)

/-- A curve in `ℝ⁴` is differentiated by coordinates. -/
theorem hasDerivAt_four {γ : ℝ → R4} {v : R4} {τ : ℝ}
    (h : ∀ i, HasDerivAt (fun s => γ s i) (v i) τ) : HasDerivAt γ v τ := by
  have h' : HasDerivAt (fun s => WithLp.ofLp (γ s)) (WithLp.ofLp v) τ := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt τ h'

/-- The push-off of the parallel along the vector `I` of the disc. -/
theorem hasDerivAt_push (t : ℝ) :
    HasDerivAt (fun s : ℝ => Knot.SphereTube.tubeFun 0 (t, 1 / 2 + s • Complex.I))
      ((√(5 / 4))⁻¹ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 0 := by
  have hF : DifferentiableAt ℝ (fun x : ℝ => (√(5 / 4 + x))⁻¹) 0 :=
    ((differentiableAt_id.const_add (5 / 4 : ℝ)).sqrt (by norm_num)).fun_inv (by norm_num)
  have hd := hasDerivAt_comp_sq hF
  have e : (fun s : ℝ => Knot.SphereTube.tubeFun 0 (t, 1 / 2 + s • Complex.I)) = fun s =>
      !₂[(√(5 / 4 + s ^ 2))⁻¹ * Real.cos t, (√(5 / 4 + s ^ 2))⁻¹ * Real.sin t,
        (√(5 / 4 + s ^ 2))⁻¹ * (1 / 2), (√(5 / 4 + s ^ 2))⁻¹ * s] := by
    funext s
    have hn : ‖(1 / 2 : ℂ) + s • Complex.I‖ ^ 2 = 1 / 4 + s ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    unfold Knot.SphereTube.tubeFun Knot.SphereTube.rho
    simp only [hn, ← add_assoc, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]
    ext i
    fin_cases i <;> simp [Knot.SphereTube.twist]
  rw [e]
  refine hasDerivAt_four fun i => ?_
  fin_cases i
  · simpa using hd.mul_const (Real.cos t)
  · simpa using hd.mul_const (Real.sin t)
  · simpa using hd.mul_const (1 / 2 : ℝ)
  · simpa using hd.fun_mul (hasDerivAt_id (0 : ℝ))

/-- The handle coordinate pushed along the framing vector, read in `ℝ⁴`. -/
theorem hasDerivAt_ballBack_framing (t : ℝ) :
    HasDerivAt (fun s : ℝ => ballBack (coords (handleMap (graph (circle 2 t) + s • framingVector))))
      (radius 2 • ((√(5 / 4))⁻¹ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 0 := by
  set z := profile ((2 : ℝ) • unit t) with hz
  have hg : graph (circle 2 t) = ((2 : ℝ) • unit t, (z : ℂ)) := by
    rw [graph, circle, lift_circle]
  have hz2 : z ^ 2 = 1 / 28 := by
    rw [hz, profile_sq,
      norm_smul_unit zero_le_two, bend_of_nonneg (by norm_num)]
    norm_num
  set κ := (√7)⁻¹ with hκ
  have hfv : framingVector = ((0 : ℂ), κ • Complex.I) := rfl
  set u := capInv 1 (capVec (-1) ((2 : ℝ) • unit t))
  set C := √(1 - ‖u‖ ^ 2 / 2)
  let S : ℝ → ℝ := fun x => √(2 / (1 + (z ^ 2 + x * κ ^ 2)))
  let N : ℝ → ℝ := fun x => √(1 - (2 / (1 + (z ^ 2 + x * κ ^ 2)) * (z ^ 2 + x * κ ^ 2)) / 2)
  have hS : DifferentiableAt ℝ S 0 := by
    refine DifferentiableAt.sqrt ?_ (by rw [hz2]; norm_num)
    exact (differentiableAt_const _).div (by fun_prop) (by rw [hz2]; norm_num)
  have hN : DifferentiableAt ℝ N 0 := by
    refine DifferentiableAt.sqrt ?_ (by rw [hz2]; norm_num)
    exact (((differentiableAt_const _).div (by fun_prop) (by rw [hz2]; norm_num)).mul
      (by fun_prop)).div_const 2 |>.const_sub 1
  have e : (fun s : ℝ => ballBack (coords (handleMap (graph (circle 2 t) + s • framingVector)))) =ᶠ[𝓝 0]
      fun s => !₂[N (s ^ 2) * u.re, N (s ^ 2) * u.im, C * (S (s ^ 2) * z),
        C * (S (s ^ 2) * (s * κ))] := by
    filter_upwards [(isOpen_handleDomain.preimage (by fun_prop :
      Continuous fun s : ℝ => graph (circle 2 t) + s • framingVector)).mem_nhds
        (by simpa [handleDomain] using graph_mem (circle 2 t))] with s hs
    have hs' : ‖((z : ℂ) + s • (κ • Complex.I))‖ < 1 := by
      simpa [handleDomain, hg, hfv] using hs
    have hb : ‖((z : ℂ) + s • (κ • Complex.I))‖ ^ 2 = z ^ 2 + s ^ 2 * κ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [hg, coords_handleMap (by simpa [hfv] using hs'.le)]
    simp only [hfv, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    unfold ballBack
    rw [norm_stretch_sq, hb]
    ext i
    fin_cases i <;> simp [stretch, toPlane, hb, N, S, C, u, Complex.smul_re, Complex.smul_im, -Complex.real_smul]
  refine (hasDerivAt_four fun i => ?_).congr_of_eventuallyEq e
  have hu : u = (1 / 2 : ℝ) • unit t := by
    obtain ⟨h0, h1, h2⟩ := capVec_apply (-1) ((2 : ℝ) • unit t)
    have e : (1 : ℝ) + 1 * ((1 + 2 ^ 2)⁻¹ * (-1 * (1 - 2 ^ 2))) = 8 / 5 := by norm_num
    rw [show u = capInv 1 (capVec (-1) ((2 : ℝ) • unit t)) from rfl, capInv, h0, h1, h2,
      norm_smul_unit zero_le_two, e, smul_cmk]
    apply Complex.ext <;> simp [unit] <;> ring
  have hC : C * (S 0 * κ) = radius 2 * (√(5 / 4))⁻¹ := by
    refine (pow_left_inj₀ (by positivity) (by rw [radius_two]; positivity) two_ne_zero).1 ?_
    simp only [C, S, hu, norm_smul_unit (by norm_num : (0 : ℝ) ≤ 1 / 2), zero_mul, add_zero,
      mul_pow, radius_two, hκ, inv_pow, hz2]
    norm_num [div_pow]
  fin_cases i
  · simpa using (hasDerivAt_comp_sq hN).mul_const u.re
  · simpa using (hasDerivAt_comp_sq hN).mul_const u.im
  · simpa using ((hasDerivAt_comp_sq hS).mul_const z).const_mul C
  · have h := ((hasDerivAt_comp_sq hS).fun_mul
      ((hasDerivAt_id (0 : ℝ)).mul_const κ)).const_mul C
    simpa [hC] using h

theorem mk_push_eq_field (t : ℝ) :
    (⟨innerMap (parallel t), mfderiv (𝓡 4) Model innerMap (parallel t)
        ((√(5 / 4))⁻¹ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))⟩ : TangentBundle Model Space) =
      field (circle 2 t) := by
  set y := circle 2 t
  set v : R4 := (√(5 / 4))⁻¹ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  have hz := graph_mem y
  have hy : ‖(graph y).1‖ = 2 := by
    rw [show (graph y).1 = lift y from rfl, norm_lift, norm_circle zero_le_two]
    norm_num
  have hback : ballBack (coords (handleMap (graph y))) = radius 2 • parallel t := by
    have h := ballBack_coreMap one_le_two t
    rwa [show coreMap ((2 : ℝ) • unit t) = param (circle 2 t) by
      rw [param_eq_coreMap, circle, lift_circle]] at h
  have hp : ‖radius 2 • parallel t‖ < 1 := by
    rw [norm_smul_parallel radius_two_pos.le]
    exact radius_two_lt_one
  have hγ : HasDerivAt (fun s : ℝ => graph y + s • framingVector) framingVector 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const framingVector).const_add (graph y)
  have hE : handleMap ∘ (fun s : ℝ => graph y + s • framingVector) =ᶠ[𝓝 0]
      ballMap ∘ fun s => ballBack (coords (handleMap (graph y + s • framingVector))) := by
    filter_upwards [(isOpen_handleDomain.preimage (by fun_prop :
      Continuous fun s : ℝ => graph y + s • framingVector)).mem_nhds
        (by simpa [handleDomain] using hz)] with s hs
    refine (ballMap_ballBack ?_ (le_of_lt hs)).2.symm
    simp [framingVector, hy]
  have f1 := mk_mfderiv_eq (f := handleMap) (g := ballMap) (x := graph y)
    (y := radius 2 • parallel t) (by simp) (by rw [← hback]; simp [y]) hγ
    (hasDerivAt_ballBack_framing t) (mdifferentiableAt_handleMap hz)
    (mdifferentiableAt_ballMap hp) hE
  have hl : HasDerivAt (fun s : ℝ => parallel t + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (parallel t)
  have f2 := mk_mfderiv_eq (f := innerMap) (g := ballMap) (x := parallel t)
    (y := radius 2 • parallel t) (by simp) (by simp) hl (hl.const_smul (radius 2))
    (mdifferentiableAt_innerMap (norm_parallel t).le) (mdifferentiableAt_ballMap hp)
    (Filter.Eventually.of_forall fun s => rfl)
  exact f2.trans f1.symm

theorem tangentMap_innerMap_val {γ : ℝ → sphere (0 : R4) 1} {v : R4} {τ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ τ)
    (hv : HasDerivAt (fun s => (γ s : R4)) v τ) (c : ℝ) :
    tangentMap (𝓡 3) Model (fun q : sphere (0 : R4) 1 => innerMap q)
        ⟨γ τ, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ τ (1 : ℝ)⟩ =
      ⟨innerMap (γ τ), mfderiv (𝓡 4) Model innerMap (γ τ) (c • v)⟩ := by
  have : Fact (finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : R4) 1 → R4) (γ τ) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have hi := mdifferentiableAt_innerMap (mem_sphere_zero_iff_norm.1 (γ τ).2).le
  have h2 := (hc.hasMFDerivAt.comp τ hγ.hasMFDerivAt).mfderiv.symm.trans
    hv.hasFDerivAt.hasMFDerivAt.mfderiv
  have e : mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : R4) 1 → R4) (γ τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ τ (1 : ℝ)) = v :=
    (congrArg (fun D => D (1 : ℝ)) h2).trans (one_smul ℝ v)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv (𝓡 3) Model (innerMap ∘ Subtype.val) (γ τ) (c • _) = _
  rw [(hi.hasMFDerivAt.comp (γ τ) hc.hasMFDerivAt).mfderiv]
  refine congrArg (mfderiv (𝓡 4) Model innerMap (γ τ)) ?_
  exact (map_smul _ _ _).trans (congrArg (c • ·) e)

theorem tangentMap_parallelField (t : ℝ) :
    tangentMap (𝓡 3) Model (fun q : sphere (0 : R4) 1 => innerMap q)
        ((Knot.SphereTube.tube 0).parallelField strand.point Complex.I 0 t) =
      field (circle 2 t) := by
  let γ : ℝ → sphere (0 : R4) 1 := fun s =>
    Knot.SphereTube.tube 0 0 (t, strand.point + s • Complex.I)
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Knot.SphereTube.tube 0 0)
      (t, strand.point + (0 : ℝ) • Complex.I) :=
    (((Knot.SphereTube.tube 0).contMDiff 0).mdifferentiable (by simp)) _
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun s : ℝ => (t, strand.point + s • Complex.I)) 0
      ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t (0 : ℝ)).prodMk
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).hasFDerivAt).const_add
        strand.point).hasMFDerivAt
  have hγ := hT.hasMFDerivAt.comp (0 : ℝ) hc
  have hv : HasDerivAt (fun s => (γ s : R4))
      ((√(5 / 4))⁻¹ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 0 := by
    simp only [γ, point_strand]
    exact hasDerivAt_push t
  have h := tangentMap_innerMap_val (γ := γ) hγ.mdifferentiableAt hv 1
  have h0 : γ 0 = Knot.SphereTube.tube 0 0 (t, strand.point) := by simp [γ]
  have e : (⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) (sphere (0 : R4) 1)) =
      (Knot.SphereTube.tube 0).parallelField strand.point Complex.I 0 t := by
    refine Bundle.TotalSpace.ext h0 (heq_of_eq ?_)
    rw [one_smul]
    refine (congrArg (fun D => D (1 : ℝ)) hγ.mfderiv).trans ?_
    have hx : ((t, strand.point + (0 : ℝ) • Complex.I) : ℝ × ℂ) = (t, strand.point) := by simp
    have key : ∀ x : ℝ × ℂ, x = (t, strand.point) →
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Knot.SphereTube.tube 0 0) x
            ((0 : ℝ), (1 : ℝ) • Complex.I) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Knot.SphereTube.tube 0 0) (t, strand.point)
            ((0 : ℝ), Complex.I) := by
      rintro x rfl
      rw [one_smul]
    exact key _ hx
  rw [e, one_smul] at h
  rw [h, ← mk_push_eq_field t]
  have hp : ((γ 0 : sphere (0 : R4) 1) : R4) = parallel t := by rw [h0, coe_tube]
  rw [hp]

theorem crosses {o : Manifold.Orientation Model Space} (b : Ball o) (hb : b.toFun = innerMap) :
    coreSurface.Crosses b oneCable := by
  have hs : b.sphereMap = fun q : sphere (0 : R4) 1 => innerMap q := funext fun q => by
    rw [Ball.sphereMap, hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, image_oneCable]
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨h1, q, rfl⟩ := hx
      exact carrier_inter_innerBall.subset ⟨h1, q, sphere_subset_closedBall q.2, rfl⟩
    · refine ⟨(carrier_inter_innerBall.symm.subset hx).1, ?_⟩
      exact Set.image_subset_range _ _ (image_oneCable.symm.subset hx)
  · rintro v ⟨a, t, c, hc, rfl⟩
    obtain rfl := strand_eq a
    obtain ⟨d, hd, hfr⟩ := mem_frames_tangents t c hc
    refine ⟨d • parallel t, ?_, ?_⟩
    · rw [coe_strandCurve, inner_smul_left, real_inner_self_eq_norm_sq, norm_parallel]
      simpa using hd
    · rw [hs, hb]
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
          (strandCurve (Knot.SphereTube.tube 0) strand) t :=
        (Knot.Tube.contMDiff_comp_curve (c₁ := fun s => strand.direction * s)
          ((Knot.SphereTube.tube 0).contMDiff _) (contDiff_const.mul contDiff_id)
          contDiff_const).mdifferentiableAt (by simp)
      have hv : HasDerivAt (fun s => (strandCurve (Knot.SphereTube.tube 0) strand s : R4))
          (deriv parallel t) t := by
        simp only [coe_strandCurve]
        exact (contDiff_parallel.differentiable (by simp) t).hasDerivAt
      rw [tangentMap_innerMap_val hγ hv c, coe_strandCurve]
      exact hfr
  · rintro _ ⟨v, ⟨a, t, rfl⟩, rfl⟩
    obtain rfl := strand_eq a
    rw [hs, tangentMap_parallelField]
    have hn : ‖circle 2 t‖ ≤ 1 := ((norm_circle zero_le_two t).trans (by norm_num)).le
    exact ⟨Disc.mk _ hn, congrArg field (Disc.val_mk _ hn)⟩

/-- The radial part and the part in the handle make the surface. -/
theorem carrier_coreSurface :
    coreSurface.carrier =
      {x | ∃ (a : Strand oneCopy) (t : ℝ), ∃ ρ ∈ Set.Icc (radius 2) 1,
          x = ballMap (ρ • (Knot.SphereTube.tube 0 a.1 (t, a.point) : R4))} ∪
        {x | ∃ _a : Strand oneCopy, ∃ w ∈ closedBall (0 : ℂ) 1,
          x = handleMap (w, (profile w : ℂ))} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    rcases le_or_gt ‖lift s.val‖ 1 with h | h
    · exact Or.inr ⟨strand, lift s.val, mem_closedBall_zero_iff.2 h, rfl⟩
    · have hc : ‖lift s.val‖ ≤ 2 := by rw [norm_lift]; linarith [s.norm_val_le]
      have h0 : s.val ≠ 0 := fun e => by simp [e] at h; linarith
      refine Or.inl ⟨strand, (lift s.val).arg, radius ‖lift s.val‖, radius_mem ⟨h.le, hc⟩, ?_⟩
      rw [coe_tube, ← param_circle h.le, ← eq_circle h0]
      rfl
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨-, w, hw, rfl⟩)
    · obtain rfl := strand_eq a
      obtain ⟨c, hc, rfl⟩ := exists_radius_eq hρ
      have hn : ‖circle c t‖ ≤ 1 := by
        rw [norm_circle (zero_le_one.trans hc.1)]
        linarith [hc.2]
      refine ⟨Disc.mk _ hn, ?_⟩
      rw [coreDisc, Disc.val_mk, param_circle hc.1, coe_tube]
    · have e : lift !₂[w.re / 2, -(w.im / 2)] = w := by
        rw [lift_apply]
        apply Complex.ext <;> simp <;> ring
      have hn : ‖(!₂[w.re / 2, -(w.im / 2)] : R2)‖ ≤ 1 := by
        have h := norm_lift !₂[w.re / 2, -(w.im / 2)]
        rw [e] at h
        linarith [mem_closedBall_zero_iff.1 hw]
      refine ⟨Disc.mk _ hn, ?_⟩
      rw [coreDisc, Disc.val_mk, param_eq_coreMap, e, coreMap]

/-- The cable with one copy has a filling of `S² × D²` by cores, for every orientation with
which the standard maps are handle maps. -/
theorem exists_isCoreFilling (o : Manifold.Orientation Model Space)
    (h : IsHandleMaps o (Knot.SphereTube.tube 0) ballMap (fun _ => handleMap)) :
    ∃ F : Filling o (OrientedFramedLink.empty Model Space) (fun _ : Fin 1 => oneCable),
      IsCoreFilling ballMap (fun _ => handleMap) (Knot.SphereTube.tube 0) F ∧
        F.surface.carrier.Nonempty := by
  obtain ⟨b, hb⟩ := exists_ball_smul h radius_two_pos radius_two_lt_one
  have hb' : b.toFun = innerMap := funext hb
  have hs : b.sphereMap = fun q : sphere (0 : R4) 1 => innerMap q := funext fun q => by
    rw [Ball.sphereMap, hb']
  have hi : b.image = innerMap '' closedBall 0 1 := by rw [Ball.image, hb']
  have he : (OrientedFramedLink.empty Model Space).carrier = ∅ := by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  refine ⟨{
    ball := fun _ => b
    surface := coreSurface
    disjoint' := fun i j hij => absurd (Subsingleton.elim i j) hij
    inter_image' := fun _ => by rw [hi, carrier_inter_innerBall, hs, image_oneCable]
    crosses' := fun _ => crosses b hb'
    inter_boundary' := by rw [carrier_inter_boundary, he]
    crosses_boundary' := fun v hv => hv.elim
    framing_boundary' := Set.empty_subset _
    boundary_eq' := by
      rw [he, Set.empty_union, Set.iUnion_const, hs, image_oneCable]
      exact coreDisc_image_boundary },
    isCoreFilling_iff_of_empty.2 ⟨h, radius 2, ⟨radius_two_pos, radius_two_lt_one⟩, fun p _ => hb p,
      fun _ w => (profile w : ℂ), ?_, carrier_coreSurface⟩,
    ⟨_, Disc.mk 0 (by simp), rfl⟩⟩
  refine ⟨1 / 2, ⟨by norm_num, fun a => ?_, fun a b _ hab =>
      absurd ((strand_eq a).trans (strand_eq b).symm) hab⟩,
    fun a => ⟨(Complex.continuous_ofReal.comp contDiff_profile.continuous).continuousOn,
      (Complex.ofRealCLM.contDiff.comp contDiff_profile).contDiffOn⟩,
    fun a w hw => ?_, fun a w _ => ?_⟩
  · rw [strand_eq a, point_strand]
    norm_num
  · change (profile w : ℂ) = a.point
    rw [strand_eq a, point_strand, profile_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hw)]
    norm_num
  · rw [strand_eq a, point_strand, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [profile_pos w, profile_lt_one w]

end Lasagna.GreatCircleCore

end
