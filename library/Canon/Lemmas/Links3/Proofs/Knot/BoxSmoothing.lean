/-
The oriented smoothing of a link at a box of a crossing is surgery along a band.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidSmoothing
import Canon.Published3.Knot.BandSurgery
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The oriented smoothing at a crossing

A box of a link is a cylinder in which the link runs along the segments `z = 1` and `z = -1`, in
opposite directions. The square `|u| ≤ 1`, `|z| ≤ 1` of real `z` is an oriented band, and the
oriented smoothing at the box is surgery along this band.

## Main results

* `Published3.Links.BoxSmoothing.isOrientedBand_boxBand`: the square is an oriented band.
* `Published3.Links.BoxSmoothing.isSmoothing_iff`: the smoothings are the results of the surgery
  with the arcs and the parametrisation of the model.
-/

noncomputable section

open Set Function Filter Kirby.CrossingCircle SeibergWitten.TorsionSide
open scoped Manifold ContDiff Topology

namespace Published3.Links.BoxSmoothing

/-- A smooth function with values between `-2` and `2`, the identity near `[-1, 1]`. -/
def bend (x : ℝ) : ℝ :=
  (⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) x * x

/-- It is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (ContDiffBump.contDiff _).mul contDiff_id

/-- Near `[-1, 1]` it is the identity. -/
theorem bend_of_abs_le {x : ℝ} (hx : |x| ≤ 5 / 4) : bend x = x := by
  rw [bend, ContDiffBump.one_of_mem_closedBall _ (by simpa using hx), one_mul]

/-- Its values lie between `-2` and `2`. -/
theorem abs_bend_lt (x : ℝ) : |bend x| < 2 := by
  rw [bend]
  set f : ContDiffBump (0 : ℝ) := ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩
  rcases le_or_gt (3 / 2) |x| with h | h
  · rw [f.zero_of_le_dist (by simpa using h)]
    simp
  · rw [abs_mul, abs_of_nonneg f.nonneg]
    nlinarith [f.le_one (x := x), f.nonneg (x := x), abs_nonneg x]

/-- The square in the window, spread over the plane. -/
def boxSquare (p : ℝ × ℝ) : ℝ × ℂ :=
  (bend (2 * p.2 - 1), ((bend (2 * p.1 - 1) : ℝ) : ℂ))

/-- The map of the plane is smooth. -/
theorem contDiff_boxSquare : ContDiff ℝ ∞ boxSquare :=
  (contDiff_bend.comp (by fun_prop)).prodMk
    (Complex.ofRealCLM.contDiff.comp (contDiff_bend.comp (by fun_prop)))

/-- Its values lie in the window. -/
theorem boxSquare_mem_window (p : ℝ × ℝ) : boxSquare p ∈ window := by
  refine ⟨abs_bend_lt _, ?_⟩
  simp only [boxSquare, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_bend_lt (2 * p.1 - 1)]

/-- Near the unit square the map is affine. -/
theorem boxSquare_eventuallyEq {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    boxSquare =ᶠ[𝓝 p] fun q => (2 * q.2 - 1, ((2 * q.1 - 1 : ℝ) : ℂ)) := by
  have h : ∀ f : ℝ × ℝ → ℝ, Continuous f → f p ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ q in 𝓝 p, |2 * f q - 1| ≤ 5 / 4 := fun f hf hfp => by
    have hc : Continuous fun q => |2 * f q - 1| := by fun_prop
    refine (hc.continuousAt.eventually (gt_mem_nhds ?_)).mono fun q hq => le_of_lt hq
    exact (abs_le.2 ⟨by linarith [hfp.1], by linarith [hfp.2]⟩).trans_lt
      (by norm_num : (1 : ℝ) < 5 / 4)
  filter_upwards [h _ continuous_fst ⟨hp.1.1, hp.2.1⟩, h _ continuous_snd ⟨hp.1.2, hp.2.2⟩]
    with q h1 h2
  rw [boxSquare, bend_of_abs_le h1, bend_of_abs_le h2]

/-- On the unit square the map is affine. -/
theorem boxSquare_apply {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    boxSquare p = (2 * p.2 - 1, ((2 * p.1 - 1 : ℝ) : ℂ)) :=
  (boxSquare_eventuallyEq hp).self_of_nhds

/-- The differential of the map on the unit square. -/
theorem hasFDerivAt_boxSquare {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    HasFDerivAt boxSquare (((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (boxSquare_eventuallyEq hp)
  exact (((hasFDerivAt_snd.const_mul (2 : ℝ)).sub_const 1).prodMk
    (Complex.ofRealCLM.hasFDerivAt.comp p ((hasFDerivAt_fst.const_mul (2 : ℝ)).sub_const 1)))

/-- The band of a box. -/
def boxBand {M : Type*} (Φ : ℝ × ℂ → M) : ℝ × ℝ → M :=
  Φ ∘ boxSquare

/-- The band of a box is its square `|u| ≤ 1`, `|z| ≤ 1`, `z` real. -/
theorem boxBand_apply {M : Type*} {Φ : ℝ × ℂ → M} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    boxBand Φ p = Φ (2 * p.2 - 1, ((2 * p.1 - 1 : ℝ) : ℂ)) :=
  congrArg Φ (boxSquare_apply hp)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {m m₀ : ℕ} {L : Knot.Link (𝓡 3) M m} {a b : Fin m} {Φ : ℝ × ℂ → M}
  {L₀ : Knot.Link (𝓡 3) M m₀}

/-- In the window the link has the points of the two segments. -/
theorem mem_carrier_iff (h : IsBox L a b Φ) {p : ℝ × ℂ} (hp : p ∈ window) :
    Φ p ∈ L.carrier ↔ p.2 = 1 ∨ p.2 = -1 := by
  obtain ⟨u, z⟩ := p
  constructor
  · intro hL
    obtain ⟨k, t, e⟩ := mem_iUnion.1 hL
    exact (h.inter k t _ hp e).imp And.right And.right
  · rintro (rfl | rfl)
    · obtain ⟨s, r, -, e⟩ := h.segment_one
      exact mem_iUnion.2 ⟨b, _, (e u hp.1).symm⟩
    · obtain ⟨s, r, -, e⟩ := h.segment_neg_one
      exact mem_iUnion.2 ⟨a, _, (e u hp.1).symm⟩

/-- The velocity of a curve. -/
def velocity (f : ℝ → M) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)

/-- The differential of a map of the window. -/
def push (Φ : ℝ × ℂ → M) (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p

/-- Curves that agree near a parameter have the same velocity. -/
theorem velocity_congr {f g : ℝ → M} {t : ℝ} (h : f =ᶠ[𝓝 t] g) : velocity f t = velocity g t :=
  congrArg (fun F : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => F 1) h.mfderiv_eq

/-- The velocity of a curve after a change of the parameter. -/
theorem velocity_comp {f : ℝ → M} {c : ℝ → ℝ} {c' u : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f (c u)) (hc : HasDerivAt c c' u) :
    velocity (f ∘ c) u = c' • velocity f (c u) := by
  rw [velocity, mfderiv_comp u hf hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hc.hasFDerivAt.fderiv]
  refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f (c u)) ?_)
    ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f (c u)).map_smul c' (1 : ℝ))
  exact mul_comm (1 : ℝ) c'

/-- The velocity of a curve in the window, carried along by the box. -/
theorem velocity_box_comp (h : IsBox L a b Φ) {q : ℝ → ℝ × ℂ} {q' : ℝ × ℂ} {u : ℝ}
    (hq : HasDerivAt q q' u) (hu : q u ∈ window) : velocity (Φ ∘ q) u = push Φ (q u) q' := by
  rw [velocity, mfderiv_comp u
    ((h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hu)).mdifferentiableAt (by simp))
    hq.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hq.hasFDerivAt.fderiv]
  exact congrArg (push Φ (q u)) (one_smul ℝ q')

/-- **Direction of the link in a box**: backwards on `z = 1` and forwards on `z = -1`. -/
theorem exists_velocity_eq (h : IsBox L a b Φ) {p : ℝ × ℂ} (hp : p ∈ window) {k : Fin m} {t : ℝ}
    (e : L k t = Φ p) : ∃ r : ℝ, 0 < r ∧ velocity (L k) t = r • push Φ p (-p.2.re, 0) := by
  obtain ⟨u, z⟩ := p
  obtain ⟨s, r, hr, hz, hseg⟩ : ∃ s r : ℝ, 0 < r ∧ (z = 1 ∨ z = -1) ∧
      ∀ v : ℝ, |v| < 2 → Φ (v, z) = L k (s - z.re * r * v) := by
    rcases h.inter k t _ hp e with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
    · obtain rfl : z = 1 := hz
      obtain ⟨s, r, hr, h1⟩ := h.segment_one
      exact ⟨s, r, hr, .inl rfl, fun v hv => by simpa using h1 v hv⟩
    · obtain rfl : z = -1 := hz
      obtain ⟨s, r, hr, h1⟩ := h.segment_neg_one
      exact ⟨s, r, hr, .inr rfl, fun v hv => by simpa using h1 v hv⟩
  have hz2 : z.re * z.re = 1 := by rcases hz with rfl | rfl <;> simp
  obtain ⟨-, j, hj⟩ := L.injective (e.trans (hseg u hp.1))
  have hc : HasDerivAt (fun v => t - z.re * r * (v - u)) (-(z.re * r)) u := by
    simpa using (((hasDerivAt_id u).sub_const u).const_mul (z.re * r)).const_sub t
  have he : (L k ∘ fun v => t - z.re * r * (v - u)) =ᶠ[𝓝 u] Φ ∘ fun v => (v, z) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hp.1)] with v hv
    rw [comp_apply, comp_apply, hseg v hv, ← (L.periodic k).sub_int_mul_eq j]
    congr 1
    linarith
  have h1 := velocity_comp (f := L k) (u := u)
    ((L.contMDiff k _).mdifferentiableAt (by simp)) hc
  rw [velocity_congr he, velocity_box_comp h (q := fun v => (v, z))
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u z)) hp, sub_self, mul_zero, sub_zero] at h1
  refine ⟨1 / r, by positivity, ?_⟩
  rw [show ((-z.re, 0) : ℝ × ℂ) = (-z.re) • ((1, 0) : ℝ × ℂ) by simp, map_smul, h1,
    smul_smul, smul_smul, show 1 / r * -z.re * -(z.re * r) = 1 by field_simp; linarith, one_smul]

/-- The differential of the band of a box. -/
theorem mfderiv_boxBand (h : IsBox L a b Φ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (boxBand Φ) p v : EuclideanSpace ℝ (Fin 3)) =
      push Φ (boxSquare p) (2 * v.2, ((2 * v.1 : ℝ) : ℂ)) := by
  rw [boxBand, mfderiv_comp p ((h.contMDiffOn.contMDiffAt
    (isOpen_window.mem_nhds (boxSquare_mem_window p))).mdifferentiableAt (by simp))
    (hasFDerivAt_boxSquare hp).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    (hasFDerivAt_boxSquare hp).fderiv]
  rfl

/-- **The square of a box is an oriented band.** -/
theorem isOrientedBand_boxBand (h : IsBox L a b Φ) : IsOrientedBand (boxBand Φ) L := by
  refine ⟨h.contMDiffOn.comp_contMDiff contDiff_boxSquare.contMDiff boxSquare_mem_window,
    fun p hp q hq e => ?_, fun p hp v w e => ?_, fun p hp => ?_, fun p hp k u e => ?_⟩
  · have e' := h.injOn (boxSquare_mem_window p) (boxSquare_mem_window q) e
    rw [boxSquare_apply hp, boxSquare_apply hq, Prod.mk.injEq, Complex.ofReal_inj] at e'
    exact Prod.ext (by linarith [e'.2]) (by linarith [e'.1])
  · have e' := (h.bijective _ (boxSquare_mem_window p)).1
      ((mfderiv_boxBand h hp v).symm.trans (e.trans (mfderiv_boxBand h hp w)))
    have h1 := congrArg Prod.fst e'
    have h2 := Complex.ofReal_injective (congrArg Prod.snd e')
    exact Prod.ext (mul_left_cancel₀ two_ne_zero h2) (mul_left_cancel₀ two_ne_zero h1)
  · rw [boxBand, comp_apply, mem_carrier_iff h (boxSquare_mem_window p), boxSquare_apply hp,
      Complex.ofReal_eq_one, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, Complex.ofReal_inj, or_comm]
    exact or_congr ⟨fun e => by linarith, fun e => by rw [e]; norm_num⟩
      ⟨fun e => by linarith, fun e => by rw [e]; norm_num⟩
  · obtain ⟨r, hr, hv⟩ := exists_velocity_eq h (boxSquare_mem_window p) e
    have hz : (boxSquare p).2.re = 2 * p.1 - 1 := by rw [boxSquare_apply hp, Complex.ofReal_re]
    refine ⟨r * (1 - 2 * p.1) / 2, fun e => by rw [e]; linarith, fun e => by rw [e]; linarith,
      hv.trans ?_⟩
    refine Eq.trans ?_ (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (r * (1 - 2 * p.1) / 2) • x)
      (mfderiv_boxBand h hp (0, 1)).symm)
    dsimp only
    rw [← map_smul, ← map_smul, hz]
    congr 1
    ext <;> simp

/-- The velocity of a link at a point does not depend on the parameter. -/
theorem velocity_eq_of_eq {k l : Fin m} {s t : ℝ} (e : L k s = L l t) :
    velocity (L k) s = velocity (L l) t := by
  obtain ⟨rfl, j, hj⟩ := L.injective e
  have hc : HasDerivAt (fun τ => τ - j * (2 * Real.pi)) 1 s := (hasDerivAt_id s).sub_const _
  have h := velocity_comp (f := L k) ((L.contMDiff k _).mdifferentiableAt (by simp)) hc
  rw [one_smul, show s - j * (2 * Real.pi) = t by linarith] at h
  exact (congrArg (velocity · s) (funext fun τ => ((L.periodic k).sub_int_mul_eq j).symm)).trans h

/-- Off the moved part a smoothing has the direction of the link. -/
theorem exists_velocity_of_notMem (h₀ : IsSmoothing L Φ L₀) {k : Fin m₀} {u : ℝ}
    (hu : L₀ k u ∉ Φ '' core) {l : Fin m} {v : ℝ} (e : L₀ k u = L l v) :
    ∃ r : ℝ, 0 < r ∧ velocity (L₀ k) u = r • velocity (L l) v := by
  obtain ⟨k', s, r, hr, he⟩ := h₀.locally k u hu
  have hc : HasDerivAt (fun τ => s + r * (τ - u)) r u := by
    simpa using (((hasDerivAt_id u).sub_const u).const_mul r).const_add s
  have h := velocity_comp (f := L k') ((L.contMDiff k' _).mdifferentiableAt (by simp)) hc
  have hs := he.self_of_nhds
  refine ⟨r, hr, (velocity_congr he).trans (h.trans (congrArg (r • ·) (velocity_eq_of_eq ?_)))⟩
  exact hs.symm.trans e

/-- Between the strands the turns keep off them. -/
theorem abs_clampProfile_lt {v : ℝ} (hv : |v| < 1) : |clampProfile v| < 1 := by
  have hv2 : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).2 hv
  have hs := Real.smoothTransition.lt_one_of_lt_one (x := (v ^ 2 - 1 / 4) / (3 / 4))
    (by rw [div_lt_one (by norm_num)]; linarith)
  rw [clampProfile_eq_div, abs_div, abs_of_pos (bandWidth_pos v), div_lt_one (bandWidth_pos v),
    bandWidth, Real.lt_sqrt (abs_nonneg v), sq_abs]
  nlinarith

/-- Facts about the points of the turns. -/
theorem bandTurns_facts {p : ℝ × ℂ} (hp : p ∈ bandTurns) : p.2.im = 0 ∧ |p.2.re| ≤ 1 ∧
    (1 < |p.1 * p.2.re| → p ∉ core ∧ (p.2 = 1 ∨ p.2 = -1)) ∧
      (p ∈ core → |p.2.re| = 1 → |p.1 * p.2.re| = 1) := by
  obtain ⟨-, σ, v, hσ, rfl⟩ := hp
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hv : σ * bandWidth v * (σ * clampProfile v) = v := by
    rw [mul_mul_mul_comm, ← sq, ← sq_abs, hσ', one_pow, one_mul, clampProfile_eq_div,
      mul_div_cancel₀ _ (bandWidth_pos v).ne']
  simp only [Complex.ofReal_im, Complex.ofReal_re, hv, true_and]
  refine ⟨?_, fun h => ⟨fun hc => ?_, ?_⟩, fun hc h => ?_⟩
  · rw [abs_mul, hσ', one_mul]
    exact abs_clampProfile_le_one v
  · have h1 : |σ * bandWidth v| ≤ 1 := abs_le.2 hc.1
    rw [abs_mul, hσ', one_mul, bandWidth_of_one_le h.le, abs_abs] at h1
    linarith
  · have hs : σ * clampProfile v = 1 ∨ σ * clampProfile v = -1 := by
      rw [clampProfile_of_one_le h.le, ← abs_eq zero_le_one, abs_mul, hσ', abs_div, abs_abs,
        div_self (by linarith), one_mul]
    exact hs.imp (fun e => by rw [e]; simp) fun e => by rw [e]; simp
  · have h1 : |σ * bandWidth v| ≤ 1 := abs_le.2 hc.1
    rw [abs_mul, hσ', one_mul, abs_of_pos (bandWidth_pos v)] at h1
    rw [abs_mul, hσ', one_mul] at h
    exact le_antisymm ((abs_le_bandWidth v).trans h1)
      (not_lt.1 fun hv => (abs_clampProfile_lt hv).ne h)

/-- A function that reaches `1` or `-1` but does not pass it has derivative zero there. -/
theorem eq_zero_of_abs_le {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) (hu : |f u| = 1)
    (h : ∀ᶠ τ in 𝓝 u, |f τ| ≤ 1) : f' = 0 := by
  have h1 : IsLocalMax (fun τ => f τ ^ 2) u := h.mono fun τ hτ => by
    show f τ ^ 2 ≤ f u ^ 2
    rw [← sq_abs, ← sq_abs (f u), hu]
    exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  have h2 := h1.hasDerivAt_eq_zero (hf.pow 2)
  have h3 : f u ≠ 0 := fun e => by simp [e] at hu
  simpa [h3] using h2

/-- **A smoothing has the direction of the link** at every common point. -/
theorem exists_velocity_eq_smul (h : IsBox L a b Φ) (h₀ : IsSmoothing L Φ L₀) {k : Fin m₀} {u : ℝ}
    {l : Fin m} {v : ℝ} (e : L₀ k u = L l v) :
    ∃ r : ℝ, 0 < r ∧ velocity (L₀ k) u = r • velocity (L l) v := by
  by_cases hu : L₀ k u ∉ Φ '' core
  · exact exists_velocity_of_notMem h₀ hu e
  obtain ⟨p, hpc, hp⟩ := not_not.1 hu
  have hpw := core_subset_window hpc
  -- the component in the window
  set W : Set ℝ := L₀ k ⁻¹' (Φ '' window)
  have hW : IsOpen W := (isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    exact (h.exists_contMDiffAt_invFunOn hp).2)).preimage (L₀.contMDiff k).continuous
  have huW : u ∈ W := ⟨p, hpw, hp⟩
  set q : ℝ → ℝ × ℂ := invFunOn Φ window ∘ L₀ k
  have hqW : ∀ τ ∈ W, q τ ∈ window ∧ Φ (q τ) = L₀ k τ := fun τ hτ =>
    ⟨invFunOn_mem hτ, invFunOn_eq hτ⟩
  have hqs : ContDiffOn ℝ ∞ q W := fun τ hτ => by
    refine (ContMDiffAt.comp (I' := 𝓡 3) τ ?_ (L₀.contMDiff k τ)).contDiffAt.contDiffWithinAt
    rw [← (hqW τ hτ).2]
    exact (h.exists_contMDiffAt_invFunOn (hqW τ hτ).1).1
  have hqd : ∀ τ ∈ W, HasDerivAt q (deriv q τ) τ := fun τ hτ =>
    ((hqs.contDiffAt (hW.mem_nhds hτ)).differentiableAt (by simp)).hasDerivAt
  have hqv : ∀ τ ∈ W, velocity (L₀ k) τ = push Φ (q τ) (deriv q τ) := fun τ hτ => by
    rw [← velocity_box_comp h (hqd τ hτ) (hqW τ hτ).1]
    refine velocity_congr ?_
    filter_upwards [hW.mem_nhds hτ] with τ' hτ'
    exact (hqW τ' hτ').2.symm
  have hqt : ∀ τ ∈ W, q τ ∈ bandTurns := fun τ hτ =>
    (h₀.inside _ (hqW τ hτ).1).1 ((hqW τ hτ).2 ▸ mem_iUnion.2 ⟨k, τ, rfl⟩)
  have hqu : q u = p := h.injOn (hqW u huW).1 hpw ((hqW u huW).2.trans hp.symm)
  have hpz : p.2.re * p.2.re = 1 := by
    rcases (mem_carrier_iff h hpw).1 (hp ▸ e ▸ mem_iUnion.2 ⟨l, v, rfl⟩) with hz | hz <;> simp [hz]
  have hpz' : |p.2.re| = 1 := by rw [← Real.sqrt_mul_self_eq_abs, hpz, Real.sqrt_one]
  -- the parameter along the turns
  have hre : ∀ τ ∈ W, HasDerivAt (fun τ => (q τ).2.re) (deriv q τ).2.re τ := fun τ hτ =>
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt τ (hqd τ hτ)
  have him : ∀ τ ∈ W, HasDerivAt (fun τ => (q τ).2.im) (deriv q τ).2.im τ := fun τ hτ =>
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt τ (hqd τ hτ)
  set w : ℝ → ℝ := fun τ => (q τ).1 * (q τ).2.re
  have hwd : ∀ τ ∈ W, HasDerivAt w
      ((deriv q τ).1 * (q τ).2.re + (q τ).1 * (deriv q τ).2.re) τ := fun τ hτ =>
    HasDerivAt.mul ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt τ (hqd τ hτ))
      (hre τ hτ)
  have hwc : ContinuousAt (deriv w) u := by
    have hws : ContDiffOn ℝ ∞ w W := hqs.fst.mul (Complex.reCLM.contDiff.comp_contDiffOn hqs.snd)
    exact (hws.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds huW)
  have hwu : |w u| = 1 := by
    have := (bandTurns_facts (hqt u huW)).2.2.2
    rw [hqu] at this
    simpa [w, hqu] using this hpc hpz'
  have hnear := hW.mem_nhds huW
  have hd2 : (deriv q u).2 = 0 := Complex.ext
    (eq_zero_of_abs_le (hre u huW) (by rwa [hqu]) (by
      filter_upwards [hnear] with τ hτ using (bandTurns_facts (hqt τ hτ)).2.1))
    ((him u huW).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hnear] with τ hτ using (bandTurns_facts (hqt τ hτ)).1)))
  have hdw : deriv w u = (deriv q u).1 * p.2.re := by
    rw [(hwd u huW).deriv, hd2, hqu, Complex.zero_re, mul_zero, add_zero]
  have hne : deriv w u ≠ 0 := fun h0 => L₀.mfderiv_ne_zero k u <| by
    rw [hdw] at h0
    have h1 : deriv q u = 0 := Prod.ext
      ((mul_eq_zero.1 h0).resolve_right fun e => by simp [e] at hpz) hd2
    have h2 := hqv u huW
    rw [h1, map_zero] at h2
    exact ContinuousLinearMap.ext_ring h2
  -- outside the moved part the parameter decreases
  have hA : ∀ τ ∈ W, 1 < |w τ| → deriv w τ < 0 := fun τ hτ hwτ => by
    obtain ⟨hn, hz⟩ := (bandTurns_facts (hqt τ hτ)).2.2.1 hwτ
    obtain ⟨l', v', e'⟩ := mem_iUnion.1 ((mem_carrier_iff h (hqW τ hτ).1).2 hz)
    obtain ⟨r, hr, h1⟩ := exists_velocity_of_notMem h₀ (k := k) (u := τ)
      (by
        rintro ⟨x, hx, ex⟩
        refine hn ?_
        rwa [← h.injOn (core_subset_window hx) (hqW τ hτ).1 (ex.trans (hqW τ hτ).2.symm)])
      ((hqW τ hτ).2.symm.trans e'.symm)
    obtain ⟨r', hr', h2⟩ := exists_velocity_eq h (hqW τ hτ).1 e'
    rw [hqv τ hτ, h2, smul_smul, ← map_smul] at h1
    rw [(hwd τ hτ).deriv, (h.bijective _ (hqW τ hτ).1).1 h1]
    have hrr := mul_pos hr hr'
    rcases hz with hz | hz <;> simp [hz, hrr]
  have hneg : deriv w u < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hne
    have h1 : ∃ᶠ τ in 𝓝 u, 1 < |w τ| := fun hf => hne <| by
      rw [(hwd u huW).deriv]
      exact eq_zero_of_abs_le (hwd u huW) hwu (hf.mono fun τ hτ => not_lt.1 hτ)
    obtain ⟨τ, h1, h2, h3⟩ :=
      (h1.and_eventually ((hwc.eventually (lt_mem_nhds hpos)).and hnear)).exists
    exact lt_asymm h2 (hA τ h3 h1)
  obtain ⟨r', hr', h2⟩ := exists_velocity_eq h hpw (e.symm.trans hp.symm)
  refine ⟨-deriv w u / r', div_pos (by linarith) hr', ?_⟩
  rw [hqv u huW, h2, smul_smul, div_mul_cancel₀ _ hr'.ne', ← map_smul, hqu]
  refine congrArg _ (Prod.ext ?_ ?_)
  · rw [hdw]
    simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination -(deriv q u).1 * hpz
  · rw [hd2, Prod.smul_snd, smul_zero]

/-- **The turns as arcs in the band.** -/
theorem exists_arcs : ∃ (c : Path ((0, 0) : ℝ × ℝ) (1, 0)) (d : Path ((0, 1) : ℝ × ℝ) (1, 1)),
    {p ∈ Icc (0 : ℝ × ℝ) 1 | boxSquare p ∈ bandTurns} = range c ∪ range d ∧
      Disjoint (range c) (range d) ∧ ∀ u ∈ Ioo 0 1, (c u).1 ∈ Ioo 0 1 ∧ (d u).1 ∈ Ioo 0 1 := by
  have hc1 : clampProfile 1 = 1 := by rw [clampProfile_of_one_le (by simp)]; simp
  have hw1 : bandWidth 1 = 1 := by rw [bandWidth_of_one_le (by simp)]; simp
  have hC := contDiff_clampProfile.continuous
  have hB := contDiff_bandWidth.continuous
  have hb : ∀ x : unitInterval, |2 * (x : ℝ) - 1| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  have hs : ∀ x : unitInterval, |clampProfile (2 * x - 1)| ≤ 1 ∧ 0 < bandWidth (2 * x - 1) ∧
      bandWidth (2 * x - 1) ≤ 1 := fun x =>
    ⟨abs_clampProfile_le_one _, bandWidth_pos _, bandWidth_le_one (hb x)⟩
  refine ⟨⟨⟨fun x => ((1 + clampProfile (2 * x - 1)) / 2, (1 - bandWidth (2 * x - 1)) / 2),
      by fun_prop⟩, ?_, ?_⟩,
    ⟨⟨fun x => ((1 + clampProfile (2 * x - 1)) / 2, (1 + bandWidth (2 * x - 1)) / 2),
      by fun_prop⟩, ?_, ?_⟩, ?_, ?_, fun u hu => ?_⟩
  · norm_num [clampProfile_neg, bandWidth_neg, hc1, hw1]
  · norm_num [hc1, hw1]
  · norm_num [clampProfile_neg, bandWidth_neg, hc1, hw1]
  · norm_num [hc1, hw1]
  · ext p
    constructor
    · rintro ⟨hp, -, σ, v, hσ, e⟩
      rw [boxSquare_apply hp, Prod.mk.injEq, Complex.ofReal_inj] at e
      obtain ⟨e2, e1⟩ := e
      have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      have hv : |σ * bandWidth v| ≤ 1 := by
        rw [← e2, abs_le]
        exact ⟨by linarith [show 0 ≤ p.2 from hp.1.2], by linarith [show p.2 ≤ 1 from hp.2.2]⟩
      rw [abs_mul, hσ', one_mul, abs_of_pos (bandWidth_pos v)] at hv
      obtain ⟨hv1, hv2⟩ := abs_le.1 ((abs_le_bandWidth v).trans hv)
      rcases hσ with rfl | rfl
      · refine .inr ⟨⟨(1 + v) / 2, by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
        · show (1 + clampProfile (2 * ((1 + v) / 2) - 1)) / 2 = p.1
          rw [show 2 * ((1 + v) / 2) - 1 = v by ring]
          linarith
        · show (1 + bandWidth (2 * ((1 + v) / 2) - 1)) / 2 = p.2
          rw [show 2 * ((1 + v) / 2) - 1 = v by ring]
          linarith
      · refine .inl ⟨⟨(1 - v) / 2, by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
        · show (1 + clampProfile (2 * ((1 - v) / 2) - 1)) / 2 = p.1
          rw [show 2 * ((1 - v) / 2) - 1 = -v by ring, clampProfile_neg]
          linarith
        · show (1 - bandWidth (2 * ((1 - v) / 2) - 1)) / 2 = p.2
          rw [show 2 * ((1 - v) / 2) - 1 = -v by ring, bandWidth_neg]
          linarith
    · have key : ∀ (σ : ℝ) (x : unitInterval), (σ = 1 ∨ σ = -1) →
          ((1 + clampProfile (2 * x - 1)) / 2, (1 + σ * bandWidth (2 * x - 1)) / 2) ∈
            {p ∈ Icc (0 : ℝ × ℝ) 1 | boxSquare p ∈ bandTurns} := fun σ x hσ => by
        obtain ⟨h1, h2, h3⟩ := hs x
        obtain ⟨h4, h5⟩ := abs_le.1 h1
        have hp : ((1 + clampProfile (2 * x - 1)) / 2, (1 + σ * bandWidth (2 * x - 1)) / 2) ∈
            Icc (0 : ℝ × ℝ) 1 := by
          rcases hσ with rfl | rfl <;> constructor <;> constructor <;> dsimp <;> linarith
        refine ⟨hp, boxSquare_mem_window _, σ, σ * (2 * x - 1), hσ, ?_⟩
        rw [boxSquare_apply hp]
        rcases hσ with rfl | rfl
        · ext <;> simp <;> ring
        · rw [neg_one_mul (2 * (x : ℝ) - 1), clampProfile_neg, bandWidth_neg]
          ext <;> simp <;> ring
      rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · simpa [sub_eq_add_neg] using key (-1) x (.inr rfl)
      · simpa using key 1 x (.inl rfl)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    have e' : (1 + bandWidth (2 * y - 1)) / 2 = (1 - bandWidth (2 * x - 1)) / 2 :=
      congrArg Prod.snd e
    linarith [(hs x).2.1, (hs y).2.1]
  · have h1 := abs_lt.1 (abs_clampProfile_lt (v := 2 * (u : ℝ) - 1) (abs_lt.2
      ⟨by linarith [show (0 : ℝ) < u from hu.1], by linarith [show (u : ℝ) < 1 from hu.2]⟩))
    have h2 : (1 + clampProfile (2 * (u : ℝ) - 1)) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    exact ⟨h2, h2⟩

/-- Off the band the turns have the points of the strands. -/
theorem mem_bandTurns_iff {p : ℝ × ℂ} (hp : p ∈ window) (hn : p ∉ boxSquare '' Icc 0 1) :
    p ∈ bandTurns ↔ p.2 = 1 ∨ p.2 = -1 := by
  have hsq : ∀ u x : ℝ, |u| ≤ 1 → |x| ≤ 1 → (u, (x : ℂ)) ∈ boxSquare '' Icc 0 1 := by
    intro u x hu hx
    rw [abs_le] at hu hx
    have hm : ((x + 1) / 2, (u + 1) / 2) ∈ Icc (0 : ℝ × ℝ) 1 := by
      constructor <;> constructor <;> dsimp <;> linarith
    refine ⟨_, hm, ?_⟩
    rw [boxSquare_apply hm]
    ext <;> simp <;> ring
  constructor
  · rintro ⟨-, σ, v, hσ, rfl⟩
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rcases le_or_gt |v| 1 with hv | hv
    · refine absurd (hsq _ _ ?_ ?_) hn
      · rw [abs_mul, hσ', one_mul, abs_of_pos (bandWidth_pos v)]
        exact bandWidth_le_one hv
      · rw [abs_mul, hσ', one_mul]
        exact abs_clampProfile_le_one v
    · have hs : σ * clampProfile v = 1 ∨ σ * clampProfile v = -1 := by
        rw [clampProfile_of_one_le hv.le, ← abs_eq zero_le_one, abs_mul, hσ', abs_div, abs_abs,
          div_self (by linarith), one_mul]
      exact hs.imp (fun e => by rw [e]; simp) fun e => by rw [e]; simp
  · obtain ⟨u, z⟩ := p
    intro hz
    obtain ⟨x, rfl, hx⟩ : ∃ x : ℝ, (x : ℂ) = z ∧ (x = 1 ∨ x = -1) := by
      rcases hz with e | e
      exacts [⟨1, by simp [show z = 1 from e]⟩, ⟨-1, by simp [show z = -1 from e]⟩]
    have hu : 1 < |u| := not_le.1 fun h =>
      hn (hsq u x h (by rcases hx with rfl | rfl <;> simp))
    have hxu : |x * u| = |u| := by rw [abs_mul]; rcases hx with rfl | rfl <;> simp
    have hu0 : |u| ≠ 0 := by linarith
    have hσ : abs (u / |u|) = 1 := by rw [abs_div, abs_abs, div_self hu0]
    refine ⟨hp, u / |u|, x * u, (abs_eq zero_le_one).1 hσ, ?_⟩
    rw [bandWidth_of_one_le (hxu ▸ hu.le), clampProfile_of_one_le (hxu ▸ hu.le), hxu,
      div_mul_cancel₀ u hu0, mul_div_assoc, mul_left_comm, ← sq, ← sq_abs, hσ, one_pow, mul_one]

/-- **The oriented smoothing at a box is surgery along its band.** The smoothings of a link at a box
are the links that are obtained by surgery along the square of the box, whose points in the window
are those of the two turns of the model, and which off the moved part are parametrised as the given
link, up to an affine change of the parameter. -/
theorem isSmoothing_iff (h : IsBox L a b Φ) : IsSmoothing L Φ L₀ ↔
    IsBandSurgery (fun _ : Unit => boxBand Φ) L L₀ ∧
      (∀ p ∈ window, Φ p ∈ L₀.carrier ↔ p ∈ bandTurns) ∧
      ∀ c t, L₀ c t ∉ Φ '' core →
        ∃ k, ∃ s r : ℝ, 0 < r ∧ ∀ᶠ τ in 𝓝 t, L₀ c τ = L k (s + r * (τ - t)) := by
  have hwin : (⋃ _ : Unit, boxBand Φ '' Icc 0 1) ⊆ Φ '' window := iUnion_subset fun _ => by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨_, boxSquare_mem_window p, rfl⟩
  constructor
  · intro h₀
    refine ⟨⟨fun _ => isOrientedBand_boxBand h, fun i j hij => absurd (Subsingleton.elim i j) hij,
      ?_, fun _ => ?_, fun k u l v e => exists_velocity_eq_smul h h₀ e⟩, h₀.inside, h₀.locally⟩
    · ext x
      refine and_congr_left fun hx => ?_
      by_cases hw : x ∈ Φ '' window
      · obtain ⟨p, hp, rfl⟩ := hw
        rw [h₀.inside p hp, mem_carrier_iff h hp]
        exact mem_bandTurns_iff hp fun ⟨q, hq, e⟩ => hx (mem_iUnion.2 ⟨(), q, hq, congrArg Φ e⟩)
      · have := Set.ext_iff.1 h₀.outside x
        exact ⟨fun hk => (this.1 ⟨hk, hw⟩).1, fun hl => (this.2 ⟨hl, hw⟩).1⟩
    · obtain ⟨c, d, h1, h2, h3⟩ := exists_arcs
      refine ⟨c, d, Eq.trans ?_ h1, h2, h3⟩
      ext p
      exact and_comm.trans (and_congr_right fun _ => h₀.inside _ (boxSquare_mem_window p))
  · rintro ⟨⟨-, -, hK, -, -⟩, hin, hloc⟩
    refine ⟨hin, ?_, hloc⟩
    ext x
    refine and_congr_left fun hx => ?_
    have hx' := fun hU => hx (hwin hU)
    have := Set.ext_iff.1 hK x
    exact ⟨fun hk => (this.1 ⟨hk, hx'⟩).1, fun hl => (this.2 ⟨hl, hx'⟩).1⟩

end Published3.Links.BoxSmoothing
