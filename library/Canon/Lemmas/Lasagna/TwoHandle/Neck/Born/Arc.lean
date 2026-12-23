/-
The arc of a born annulus, its thickening in the disc, and a motion of two new points along it.
-/
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Lemmas.Manifold.PlaneBraidMotion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The thickened arc

The arc from the new positive to the new negative point of a component, thickened along the rays
of the disc, is a coordinate box which misses the old points.  A motion of the disc which is the
identity near the old points moves the two new points along the arc from its ends up to the
height `3/4`.

## Main definitions and results

* `Lasagna.BornSphere.arcTube k i`: the coordinates.
* `Lasagna.BornSphere.IsArcBox k i δ η`, `Lasagna.BornSphere.exists_arcBox`: the box.
* `Lasagna.BornSphere.exists_bornMotion`: the motion.
-/

open scoped ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.BornSphere

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The distance of the arc from the origin. -/
def arcHeight (s : ℝ) : ℝ :=
  (1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i)

/-- The coordinates along the arc and the rays. -/
def arcTube (ζ : ℂ) : ℂ :=
  ((arcHeight k i ζ.re + ζ.im : ℝ) : ℂ) * Complex.exp ((Real.pi * ζ.re : ℝ) * Complex.I)

theorem bornArc_eq (s : ℝ) :
    bornArc k i s = (arcHeight k i s : ℂ) * Complex.exp ((Real.pi * s : ℝ) * Complex.I) := rfl

theorem arcTube_ofReal (s : ℝ) : arcTube k i s = bornArc k i s := by
  simp [arcTube, bornArc_eq]

theorem contDiff_arcTube : ContDiff ℝ ∞ (arcTube k i) := by
  have hre : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun ζ : ℂ => ζ.im := Complex.imCLM.contDiff
  unfold arcTube arcHeight
  exact (Complex.ofRealCLM.contDiff.comp ((((contDiff_const.sub hre).mul contDiff_const).add
    (hre.mul contDiff_const)).add him)).mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hre)).mul contDiff_const))

theorem copyRadius_mem_Ioo (j : ℕ) : copyRadius j ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Strand.copyRadius_pos j, ?_⟩
  unfold copyRadius
  rw [div_lt_one (by positivity)]
  linarith

theorem arcHeight_mem_Ioo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : arcHeight k i s ∈ Ioo (0 : ℝ) 1 :=
  (convex_Ioo (0 : ℝ) 1) (copyRadius_mem_Ioo (k.1 i)) (copyRadius_mem_Ioo (k.2 i))
    (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)

theorem norm_arcTube (ζ : ℂ) : ‖arcTube k i ζ‖ = |arcHeight k i ζ.re + ζ.im| := by
  rw [arcTube, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem bornArc_zero : bornArc k i 0 = (copyRadius (k.1 i) : ℂ) := by
  simp [bornArc]

theorem bornArc_one : bornArc k i 1 = -(copyRadius (k.2 i) : ℂ) := by
  simp [bornArc]

theorem norm_bornArc_lt_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖bornArc k i s‖ < 1 := by
  rw [← arcTube_ofReal, norm_arcTube]
  simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero]
  rw [abs_of_pos (arcHeight_mem_Ioo k i hs).1]
  exact (arcHeight_mem_Ioo k i hs).2

/-- On the arc there is no old point of the component. -/
theorem bornArc_ne_point {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a : Strand k} (ha : a.1 = i) :
    bornArc k i s ≠ a.point := by
  intro e
  have him := congrArg Complex.im e
  have hh := (arcHeight_mem_Ioo k i hs).1
  have hreal : a.point.im = 0 := by
    obtain ⟨j, x | x⟩ := a <;> simp [Strand.point]
  rw [hreal, bornArc_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_eq_zero,
    or_iff_right hh.ne'] at him
  have hs01 : s = 0 ∨ s = 1 := by
    by_contra h
    rw [not_or] at h
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hs.1.lt_of_ne (Ne.symm h.1)))
      (mul_lt_of_lt_one_right Real.pi_pos (hs.2.lt_of_ne h.2))).ne' him
  obtain ⟨j, x⟩ := a
  subst ha
  rcases hs01 with rfl | rfl
  · rw [bornArc_zero] at e
    rcases x with x | x <;> simp only [Strand.point, Sum.elim_inl, Sum.elim_inr] at e
    · exact x.2.ne (Strand.copyRadius_injective (Complex.ofReal_injective e)).symm
    · have := congrArg Complex.re e
      simp at this
      linarith [Strand.copyRadius_pos (k.1 j), Strand.copyRadius_pos (x : ℕ)]
  · rw [bornArc_one] at e
    rcases x with x | x <;> simp only [Strand.point, Sum.elim_inl, Sum.elim_inr] at e
    · have := congrArg Complex.re e
      simp at this
      linarith [Strand.copyRadius_pos (k.2 j), Strand.copyRadius_pos (x : ℕ)]
    · exact x.2.ne (Strand.copyRadius_injective
        (Complex.ofReal_injective (neg_injective e))).symm

/-- The box `-δ < re < 1 + δ`, `|im| < η`. -/
def arcBox (δ η : ℝ) : Set ℂ :=
  Ioo (-δ) (1 + δ) ×ℂ Ioo (-η) η

theorem isOpen_arcBox (δ η : ℝ) : IsOpen (arcBox δ η) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The thickened arc misses the old points and the origin and stays in the open disc. -/
structure IsArcBox (δ η : ℝ) : Prop where
  /-- Beyond the ends. -/
  pos : 0 < δ
  /-- Less than half a turn is added. -/
  lt_quarter : δ < 1 / 4
  /-- A positive thickness. -/
  thick_pos : 0 < η
  /-- The distance from the origin. -/
  height : ∀ ζ ∈ arcBox δ η, arcHeight k i ζ.re + ζ.im ∈ Ioo (0 : ℝ) 1
  /-- No old point. -/
  ne_point : ∀ ζ ∈ arcBox δ η, ∀ a : Strand k, a.1 = i → arcTube k i ζ ≠ a.point

theorem exists_arcBox : ∃ δ η, IsArcBox k i δ η := by
  let O : Set ℂ := {ζ | arcHeight k i ζ.re + ζ.im ∈ Ioo (0 : ℝ) 1} ∩
    arcTube k i ⁻¹' (Strand.point '' {a : Strand k | a.1 = i})ᶜ
  have hc : Continuous fun ζ : ℂ => arcHeight k i ζ.re + ζ.im := by
    unfold arcHeight
    fun_prop
  have hO : IsOpen O := (isOpen_Ioo.preimage hc).inter
    (((Set.toFinite _).image _).isClosed.isOpen_compl.preimage (contDiff_arcTube k i).continuous)
  have hK : IsCompact (Complex.ofReal '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨ε, hε, hεO⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using arcHeight_mem_Ioo k i hs
    · rintro ⟨a, ha, e⟩
      exact bornArc_ne_point k i hs ha ((arcTube_ofReal k i s).symm.trans e.symm))
  have hbox : arcBox (min (ε / 3) (1 / 8)) (ε / 3) ⊆ O := fun ζ hζ => hεO (by
    have h1 : min (ε / 3) (1 / 8) ≤ ε / 3 := min_le_left _ _
    have hre : ζ.re ∈ Ioo (-min (ε / 3) (1 / 8)) (1 + min (ε / 3) (1 / 8)) := hζ.1
    have him : ζ.im ∈ Ioo (-(ε / 3)) (ε / 3) := hζ.2
    set s := max 0 (min 1 ζ.re)
    refine mem_thickening_iff.2 ⟨s, ⟨s, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have hi : |ζ.im| < ε / 3 := abs_lt.2 him
    have hr : |ζ.re - s| ≤ ε / 3 := by
      simp only [s]
      rcases le_or_gt ζ.re 0 with h | h
      · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, sub_zero, abs_of_nonpos h]
        linarith [hre.1]
      · rw [max_eq_right (le_min zero_le_one h.le)]
        rcases le_or_gt ζ.re 1 with h' | h'
        · rw [min_eq_right h', sub_self, abs_zero]; positivity
        · rw [min_eq_left h'.le, abs_of_pos (by linarith)]
          linarith [hre.2]
    linarith)
  exact ⟨_, _, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    by positivity, fun ζ hζ => (hbox hζ).1, fun ζ hζ a ha e => (hbox hζ).2 ⟨a, ha, e.symm⟩⟩

variable {k i} {δ η : ℝ}

theorem IsArcBox.norm_lt (h : IsArcBox k i δ η) {ζ : ℂ} (hζ : ζ ∈ arcBox δ η) :
    ‖arcTube k i ζ‖ < 1 := by
  rw [norm_arcTube, abs_of_pos (h.height ζ hζ).1]
  exact (h.height ζ hζ).2

/-- The coordinates are injective on the box. -/
theorem IsArcBox.injOn (h : IsArcBox k i δ η) : InjOn (arcTube k i) (arcBox δ η) := by
  intro ζ hζ ξ hξ e
  have hn := congrArg (‖·‖) e
  simp only [norm_arcTube, abs_of_pos (h.height ζ hζ).1, abs_of_pos (h.height ξ hξ).1] at hn
  rw [arcTube, arcTube, hn] at e
  have e' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h.height ξ hξ).1.ne') e
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
  have h2 := congrArg Complex.im hn'
  simp at h2
  have h3 : ζ.re = ξ.re + 2 * n :=
    mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hlt : |(2 * n : ℝ)| < 2 := abs_lt.2 ⟨by linarith [hζ.1.1, hξ.1.2, h.lt_quarter],
    by linarith [hζ.1.2, hξ.1.1, h.lt_quarter]⟩
  have hn0 : n = 0 := by
    rw [abs_lt] at hlt
    have h4 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h5 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  simp only [hn0, Int.cast_zero, mul_zero, add_zero] at h3
  refine Complex.ext h3 ?_
  rw [h3] at hn
  linarith

/-- The differential is bijective on the box. -/
theorem IsArcBox.bijective_fderiv (h : IsArcBox k i δ η) {ζ : ℂ} (hζ : ζ ∈ arcBox δ η) :
    Function.Bijective (fderiv ℝ (arcTube k i) ζ) := by
  have hd : HasFDerivAt (arcTube k i) (fderiv ℝ (arcTube k i) ζ) ζ :=
    ((contDiff_arcTube k i).differentiable (by simp) ζ).hasFDerivAt
  set e := Complex.exp ((Real.pi * ζ.re : ℝ) * Complex.I)
  set q := arcHeight k i ζ.re + ζ.im
  have him : fderiv ℝ (arcTube k i) ζ Complex.I = e := by
    have hl : HasDerivAt (fun t : ℝ => ζ + (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add ζ
    refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
    have h2 : HasDerivAt (fun t : ℝ => ((q + t : ℝ) : ℂ) * e) e 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add q).ofReal_comp).mul_const e
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [arcTube, q, e, add_assoc]
  have hre : fderiv ℝ (arcTube k i) ζ 1 =
      (((copyRadius (k.2 i) - copyRadius (k.1 i) : ℝ) : ℂ) + (Real.pi * q : ℝ) * Complex.I) * e := by
    have hl : HasDerivAt (fun t : ℝ => ζ + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add ζ
    refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
    have h1 : HasDerivAt (fun t : ℝ => ((q + t * (copyRadius (k.2 i) - copyRadius (k.1 i)) : ℝ) : ℂ))
        ((copyRadius (k.2 i) - copyRadius (k.1 i) : ℝ) : ℂ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
        (copyRadius (k.2 i) - copyRadius (k.1 i))).const_add q).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((Real.pi * (ζ.re + t) : ℝ) * Complex.I))
        (e * ((Real.pi : ℝ) * Complex.I)) 0 := by
      simpa [e] using ((((hasDerivAt_id (0 : ℝ)).const_add ζ.re).const_mul
        Real.pi).ofReal_comp.mul_const Complex.I).cexp
    refine ((h1.mul h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [zero_mul, add_zero, e]
      push_cast
      ring
    · simp only [Function.comp_apply, Pi.mul_apply, arcTube, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero]
      congr 2
      simp only [q, arcHeight]
      ring
  have hinj : Function.Injective (fderiv ℝ (arcTube k i) ζ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [hv', map_add, map_smul, map_smul, him, hre, Complex.real_smul, Complex.real_smul,
      ← mul_assoc, ← add_mul, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)] at hv
    have h1 := congrArg Complex.im hv
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, zero_mul, add_zero,
      zero_add, mul_one] at h1
    have h0 : v.re = 0 := by
      rcases mul_eq_zero.1 h1 with h' | h'
      · exact h'
      · exact absurd h' (mul_pos Real.pi_pos (h.height ζ hζ).1).ne'
    rw [h0] at hv
    simp at hv
    exact Complex.ext h0 (by simpa using hv)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (arcTube k i) ζ).toLinearMap) hinj⟩

/-- The time at which the arc is at the height `3/4`. -/
def bornStop : ℝ :=
  Real.arcsin (3 / 4) / Real.pi

theorem bornStop_mem_Ioo : bornStop ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨div_pos (Real.arcsin_pos.2 (by norm_num)) Real.pi_pos, ?_⟩
  rw [bornStop, div_lt_iff₀ Real.pi_pos]
  linarith [(Real.arcsin_lt_pi_div_two).2 (show (3 / 4 : ℝ) < 1 by norm_num)]

variable (k i)

/-- **The motion of the new points**: the identity near the old points, translations along the
arc near the two new ones. -/
theorem exists_bornMotion :
    ∃ Φ : Fin m → ℝ → ℂ → ℂ, (∀ j, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Φ j)) ∧
      (∀ (a : Strand k) (τ : ℝ), ∀ᶠ z in 𝓝 a.point, Φ a.1 τ z = z) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        (∀ᶠ z in 𝓝 (bornArc k i 0),
          Φ i τ z = z + (bornArc k i (τ * bornStop) - bornArc k i 0)) ∧
        ∀ᶠ z in 𝓝 (bornArc k i 1),
          Φ i τ z = z + (bornArc k i (1 - τ * bornStop) - bornArc k i 1) := by
  classical
  obtain ⟨hq0, hq1⟩ := bornStop_mem_Ioo
  let γ : Bool → ℝ → ℂ := fun b τ => bornArc k i (bif b then τ * bornStop else 1 - τ * bornStop)
  have hmem : ∀ b, ∀ τ ∈ Icc (0 : ℝ) 1,
      (bif b then τ * bornStop else 1 - τ * bornStop) ∈ Icc (0 : ℝ) 1 := fun b τ hτ => by
    have h1 : τ * bornStop ≤ bornStop := mul_le_of_le_one_left hq0.le hτ.2
    cases b
    · exact ⟨by simp; linarith, by simp; exact mul_nonneg hτ.1 hq0.le⟩
    · exact ⟨by simp; exact mul_nonneg hτ.1 hq0.le, by simp; linarith⟩
  set U : Set ℂ := ball 0 1 \ Strand.point '' {a : Strand k | a.1 = i}
  have hU : IsOpen U := isOpen_ball.sdiff ((Set.toFinite _).image _).isClosed
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1,
      bornArc k i (τ * bornStop) ≠ bornArc k i (1 - τ * bornStop) := fun τ hτ e => by
    have h1 : τ * bornStop < 1 / 2 := lt_of_le_of_lt (mul_le_of_le_one_left hq0.le hτ.2) hq1
    have h2 := congrArg Complex.re e
    have hc : 0 < Real.cos (Real.pi * (τ * bornStop)) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, mul_nonneg hτ.1 hq0.le], by nlinarith [Real.pi_pos]⟩
    simp only [bornArc_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      show Real.pi * (1 - τ * bornStop) = Real.pi - Real.pi * (τ * bornStop) by ring,
      Real.cos_pi_sub] at h2
    have hp := mul_pos (arcHeight_mem_Ioo k i (hmem true τ hτ)).1 hc
    have hn := mul_pos (arcHeight_mem_Ioo k i (hmem false τ hτ)).1 hc
    simp only [cond_true, cond_false] at hp hn
    linarith
  obtain ⟨Ψ, ε, hε, hΨ, hgerm⟩ := Manifold.exists_isSupportedFamily_braid hU (γ := γ)
    (fun b => by
      cases b
      · exact (contDiff_bornArc k i).comp (contDiff_const.sub (contDiff_id.mul contDiff_const))
      · exact (contDiff_bornArc k i).comp (contDiff_id.mul contDiff_const))
    (fun b τ hτ => ⟨mem_ball_zero_iff.2 (norm_bornArc_lt_one k i (hmem b τ hτ)),
      fun ⟨a, ha, e⟩ => bornArc_ne_point k i (hmem b τ hτ) ha e.symm⟩)
    fun τ hτ b b' e => by
      cases b <;> cases b' <;> first
        | rfl
        | exact absurd e (hne τ hτ)
        | exact absurd e.symm (hne τ hτ)
  refine ⟨fun j => if j = i then Ψ else fun _ z => z, fun j => ?_, fun a τ => ?_, fun τ hτ => ?_⟩
  · by_cases hj : j = i
    · simp only [hj, if_pos]
      exact hΨ.mono sdiff_subset
    · simp only [hj, if_false]
      exact Manifold.IsSupportedFamily.refl _
  · by_cases ha : a.1 = i
    · simp only [ha, if_pos]
      obtain ⟨-, -, -, C, hC, hCU, hid⟩ := id hΨ
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
        (fun h => (hCU h).2 ⟨a, ha, rfl⟩)] with z hz using hid τ z hz
    · simp [ha]
  · simp only [if_pos]
    have h0 : γ true 0 = bornArc k i 0 := by simp [γ]
    have h1 : γ false 0 = bornArc k i 1 := by simp [γ]
    constructor
    · filter_upwards [ball_mem_nhds (bornArc k i 0) hε] with z hz
      simpa [γ] using hgerm true τ hτ z (by rwa [h0, ← dist_eq_norm])
    · filter_upwards [ball_mem_nhds (bornArc k i 1) hε] with z hz
      simpa [γ] using hgerm false τ hτ z (by rwa [h1, ← dist_eq_norm])

end Lasagna.BornSphere

end
