/-
Disjoint lines of the plane that are pairs of rays far out.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.LongCurveIsotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Systems of lines in the plane

A smooth line of the plane that consists of two rays far out is determined by their directions up
to isotopies with compact support, and so is every finite system of disjoint lines.  The line with
the closest ends is pushed far out, off the other lines; then the other lines are moved, and the
first one is drawn back to its new place.

## Main definitions

* `FurtherNotions.AnnularCobordism.IsRadialLine`: the lines, with the arguments of their ends.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isSupportedFamily_radialLines`: two systems of disjoint lines
  with the same ends are isotopic.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

open PlaneCurve (IsCurveAt)
open FurtherProofs.BorderedSlides (IsLongCurve)
open Manifold (IsSupportedFamily)

/-- The preimage of a smooth curve under a smooth map of an open set, with surjective differential
at the point. -/
theorem isCurveAt_preimage_of_isOpen {X V : Set ℂ} {T : ℂ → ℂ} {p : ℂ} (h : IsCurveAt X (T p))
    (hV : IsOpen V) (hp : p ∈ V) (hT : ContDiffOn ℝ ∞ T V) (hs : Surjective (fderiv ℝ T p)) :
    IsCurveAt (T ⁻¹' X) p := by
  obtain ⟨U, f, hU, hpU, hf, hdf, hX⟩ := h
  refine ⟨V ∩ T ⁻¹' U, f ∘ T, hT.continuousOn.isOpen_inter_preimage hV hU, ⟨hp, hpU⟩,
    hf.comp (hT.mono inter_subset_left) fun _ h => h.2,
    fun h0 => hdf (ContinuousLinearMap.ext fun v => ?_), ?_⟩
  · obtain ⟨u, rfl⟩ := hs v
    rw [fderiv_comp p ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp))
      ((hT.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp))] at h0
    exact congrArg (fun A : ℂ →L[ℝ] ℝ => A u) h0
  · ext z
    have := Set.ext_iff.1 hX (T z)
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, comp_apply] at this ⊢
    tauto

/-- The preimage of a smooth curve under a smooth map with surjective differential. -/
theorem isCurveAt_preimage {X : Set ℂ} {T : ℂ → ℂ} {p : ℂ} (h : IsCurveAt X (T p))
    (hT : ContDiff ℝ ∞ T) (hs : Surjective (fderiv ℝ T p)) : IsCurveAt (T ⁻¹' X) p :=
  isCurveAt_preimage_of_isOpen h isOpen_univ (mem_univ p) hT.contDiffOn hs

/-- A supported family of the space seen through a diffeomorphism. -/
theorem isSupportedFamily_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : ℝ → E → E} (h : IsSupportedFamily univ Θ) {S T : E → E} (hS : ContDiff ℝ ∞ S)
    (hT : ContDiff ℝ ∞ T) (hTS : LeftInverse T S) (hST : RightInverse T S) :
    IsSupportedFamily univ fun t x => S (Θ t (T x)) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, -, h5⟩ := h
  refine ⟨hS.comp (h1.comp (contDiff_fst.prodMk (hT.comp contDiff_snd))),
    fun x => by simp only [h2, hST _], ⟨fun t x => S (Θ' t (T x)),
      hS.comp (h3.comp (contDiff_fst.prodMk (hT.comp contDiff_snd))), fun t x => ?_⟩,
    S '' C, hC.image hS.continuous, subset_univ _, fun t x hx => ?_⟩
  · simp only [hTS _, (h4 t _).1, (h4 t _).2, hST _, and_self]
  · simp only [h5 t _ fun hC => hx ⟨_, hC, hST x⟩, hST _]

/-- **One line is moved past the others.**  The isotopy between the other lines is made while the
first line is far out. -/
theorem exists_isSupportedFamily_insert {ι : Type*} {M M' : ι → Set ℂ} {i : ι} {s : Set ι}
    (hs : s.Finite) (h : IsLongCurve (M i)) (h' : IsLongCurve (M' i)) (hi : ∀ z ∈ M i, z.im < 1)
    (hi' : ∀ z ∈ M' i, z.im < 1)
    (hM : ∀ j ∈ s, IsClosed (M j) ∧ IsPreconnected (M j) ∧ Disjoint (M i) (M j) ∧
      ∃ z ∈ M j, 1 ≤ z.im)
    (hM' : ∀ j ∈ s, IsClosed (M' j) ∧ IsPreconnected (M' j) ∧ Disjoint (M' i) (M' j) ∧
      ∃ z ∈ M' j, 1 ≤ z.im)
    {Θ : ℝ → ℂ → ℂ} (hΘ : IsSupportedFamily univ Θ) (hΘM : ∀ j ∈ s, Θ 1 '' M j = M' j) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsSupportedFamily univ Ψ ∧ Ψ 1 '' M i = M' i ∧
      ∀ j ∈ s, Ψ 1 '' M j = M' j := by
  -- the other lines and the upper half plane form a closed connected obstacle
  have key : ∀ N : ι → Set ℂ, IsLongCurve (N i) → (∀ z ∈ N i, z.im < 1) →
      (∀ j ∈ s, IsClosed (N j) ∧ IsPreconnected (N j) ∧ Disjoint (N i) (N j) ∧
        ∃ z ∈ N j, 1 ≤ z.im) →
      ∃ ρ : ℝ, ∀ P : ℝ → ℝ, ContDiff ℝ ∞ P → HasCompactSupport P → (∀ x, 0 ≤ P x) →
        (∀ x, |x| ≤ ρ → ρ < P x) → ∃ R : ℝ → ℂ → ℂ, IsSupportedFamily univ R ∧
          R 1 '' N i = {z | z.im = -P z.re} ∧ ∀ j ∈ s, ∀ z ∈ N j, R 1 z = z := by
    intro N hN hNi hNs
    set H : Set ℂ := {z | 1 ≤ z.im}
    have hH : IsPreconnected H := (convex_halfSpace_im_ge 1).isPreconnected
    set E : Set ℂ := H ∪ ⋃ j ∈ s, N j
    have hEc : IsClosed E := (isClosed_le continuous_const Complex.continuous_im).union
      (hs.isClosed_biUnion fun j hj => (hNs j hj).1)
    have hE : IsPreconnected E := by
      refine isPreconnected_of_forall Complex.I ?_
      rintro y (hy | hy)
      · exact ⟨H, subset_union_left, by simp [H], hy, hH⟩
      · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
        obtain ⟨-, h2, -, z, hz, hz1⟩ := hNs j hj
        exact ⟨H ∪ N j, union_subset_union_right _ (subset_biUnion_of_mem hj),
          Or.inl (by simp [H]), Or.inr hy, hH.union z hz1 hz h2⟩
    have hd : Disjoint (N i) E := by
      refine disjoint_union_right.2 ⟨disjoint_left.2 fun z hz h1 => (hNi z hz).not_ge h1, ?_⟩
      simp only [disjoint_iUnion_right]
      exact fun j hj => (hNs j hj).2.2.1
    obtain ⟨ρ, hρ⟩ := hN.exists_push hE hEc hd fun y hy => Or.inl (by simpa [H] using hy)
    refine ⟨ρ, fun P h1 h2 h3 h4 => ?_⟩
    obtain ⟨R, hR, hRN⟩ := hρ P h1 h2 h3 h4
    exact ⟨R, hR.mono (subset_univ _), hRN, fun j hj z hz => hR.eq_of_notMem 1 fun h5 =>
      h5 (Or.inr (mem_biUnion hj hz))⟩
  obtain ⟨ρ, hρ⟩ := key M h hi hM
  obtain ⟨ρ', hρ'⟩ := key M' h' hi' hM'
  obtain ⟨-, -, -, C, hC, -, hΘC⟩ := id hΘ
  obtain ⟨κ, hκ⟩ := hC.isBounded.subset_closedBall (0 : ℂ)
  set r : ℝ := max (max ρ ρ') (max κ 0) + 1
  have hr : ρ < r ∧ ρ' < r ∧ κ < r ∧ 0 < r := by
    have h1 := le_max_left (max ρ ρ') (max κ 0)
    have h2 := le_max_right (max ρ ρ') (max κ 0)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left ρ ρ', le_max_right ρ ρ', le_max_left κ 0, le_max_right κ 0]
  let χ : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hr.2.2.2, by linarith⟩
  have hχ : ∀ x, |x| ≤ r → r * χ x = r := fun x hx => by
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), mul_one]
  have hP : ContDiff ℝ ∞ fun x => r * χ x := contDiff_const.mul χ.contDiff
  have hPc : HasCompactSupport fun x => r * χ x := χ.hasCompactSupport.mul_left
  have hP0 : ∀ x, 0 ≤ r * χ x := fun x => mul_nonneg hr.2.2.2.le χ.nonneg
  obtain ⟨R, hR, hRi, hRs⟩ := hρ _ hP hPc hP0 fun x hx => by
    rw [hχ x (hx.trans hr.1.le)]
    exact hr.1
  obtain ⟨R', hR', hRi', hRs'⟩ := hρ' _ hP hPc hP0 fun x hx => by
    rw [hχ x (hx.trans hr.2.1.le)]
    exact hr.2.1
  obtain ⟨S, hS, hinv⟩ := hR'.exists_inverse
  -- the graph lies off the support of the isotopy between the other lines
  have hfix : ∀ z ∈ {z : ℂ | z.im = -(r * χ z.re)}, Θ 1 z = z := fun z hz => by
    refine hΘC 1 z fun hzC => ?_
    have h1 : ‖z‖ ≤ κ := mem_closedBall_zero_iff.1 (hκ hzC)
    have h2 : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans (h1.trans hr.2.2.1.le)
    have h3 : z.im = -r := by rw [show z.im = -(r * χ z.re) from hz, hχ _ h2]
    have h4 := Complex.abs_im_le_norm z
    rw [h3, abs_neg, abs_of_pos hr.2.2.2] at h4
    linarith [hr.2.2.1]
  refine ⟨fun t z => S t (Θ t (R t z)), hS.comp (hΘ.comp hR), ?_, fun j hj => ?_⟩
  · have h1 : (fun z => S 1 (Θ 1 (R 1 z))) '' M i = S 1 '' (Θ 1 '' (R 1 '' M i)) := by
      simp only [image_image]
    rw [h1, hRi, image_congr hfix, image_id', ← hRi', image_image]
    simp only [hinv, image_id']
  · have h1 : (fun z => S 1 (Θ 1 (R 1 z))) '' M j = S 1 '' (Θ 1 '' (R 1 '' M j)) := by
      simp only [image_image]
    rw [h1, image_congr (hRs j hj), image_id', hΘM j hj]
    refine (image_congr fun z hz => ?_).trans (image_id' _)
    conv_lhs => rw [← hRs' j hj z hz]
    exact (hinv 1 z).1

/-- A smooth function that is the absolute value off the interval `(-1, 1)`. -/
def softAbs (x : ℝ) : ℝ := x * (2 * Real.smoothTransition ((x + 1) / 2) - 1)

/-- The soft absolute value is smooth. -/
theorem contDiff_softAbs : ContDiff ℝ ∞ softAbs :=
  contDiff_id.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const)

/-- Off the interval it is the absolute value. -/
theorem softAbs_of_one_le {x : ℝ} (h : 1 ≤ |x|) : softAbs x = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    rw [softAbs, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · rw [abs_of_nonpos hx] at h ⊢
    rw [softAbs, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

/-- It is not larger than the absolute value. -/
theorem abs_softAbs_le (x : ℝ) : |softAbs x| ≤ |x| := by
  rw [softAbs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 ?_)
  constructor <;> linarith [Real.smoothTransition.nonneg ((x + 1) / 2),
    Real.smoothTransition.le_one ((x + 1) / 2)]

/-- It stays at a bounded distance from the absolute value. -/
theorem dist_softAbs_le (x : ℝ) : dist (softAbs x) |x| ≤ 2 := by
  rcases le_total 1 |x| with h | h
  · rw [softAbs_of_one_le h, dist_self]
    norm_num
  · have h1 := abs_le.1 (abs_softAbs_le x)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [abs_nonneg x]

/-- The plane turned so that the direction of argument `μ` points down, bent up along the real
axis, and scaled. -/
def bend (μ c δ : ℝ) (z : ℂ) : ℂ :=
  δ * (Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * z +
    (c * softAbs (Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * z).re : ℝ) * Complex.I)

/-- The inverse of the bending map. -/
def unbend (μ c δ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((μ + Real.pi / 2 : ℝ) * Complex.I) *
    ((δ : ℂ)⁻¹ * z - (c * softAbs ((δ : ℂ)⁻¹ * z).re : ℝ) * Complex.I)

variable {μ c δ : ℝ}

/-- The bending map is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ (bend μ c δ) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ =>
      Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * z := contDiff_const.mul contDiff_id
  exact contDiff_const.mul (h1.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_softAbs.comp (Complex.reCLM.contDiff.comp h1)))).mul contDiff_const))

/-- The inverse of the bending map is smooth. -/
theorem contDiff_unbend : ContDiff ℝ ∞ (unbend μ c δ) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (δ : ℂ)⁻¹ * z := contDiff_const.mul contDiff_id
  exact contDiff_const.mul (h1.sub ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_softAbs.comp (Complex.reCLM.contDiff.comp h1)))).mul contDiff_const))

/-- A turn undoes the opposite turn. -/
theorem exp_mul_exp_neg (x : ℝ) (z : ℂ) :
    Complex.exp (x * Complex.I) * (Complex.exp (-x * Complex.I) * z) = z := by
  rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The inverse map is a right inverse. -/
theorem bend_unbend (hδ : δ ≠ 0) (z : ℂ) : bend μ c δ (unbend μ c δ z) = z := by
  have h0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
  have h1 : Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * unbend μ c δ z =
      (δ : ℂ)⁻¹ * z - (c * softAbs ((δ : ℂ)⁻¹ * z).re : ℝ) * Complex.I := by
    have := exp_mul_exp_neg (-(μ + Real.pi / 2)) ((δ : ℂ)⁻¹ * z -
      (c * softAbs ((δ : ℂ)⁻¹ * z).re : ℝ) * Complex.I)
    rwa [Complex.ofReal_neg, neg_neg] at this
  have h2 : ((δ : ℂ)⁻¹ * z - (c * softAbs ((δ : ℂ)⁻¹ * z).re : ℝ) * Complex.I).re =
      ((δ : ℂ)⁻¹ * z).re := by
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero]
  rw [bend, h1, h2, sub_add_cancel, mul_inv_cancel_left₀ h0]

/-- The inverse map is a left inverse. -/
theorem unbend_bend (hδ : δ ≠ 0) (z : ℂ) : unbend μ c δ (bend μ c δ z) = z := by
  have h0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
  have h2 : ∀ w : ℂ, (w + (c * softAbs w.re : ℝ) * Complex.I).re = w.re := fun w => by
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [unbend, bend, inv_mul_cancel_left₀ h0, h2, add_sub_cancel_right, exp_mul_exp_neg]

/-- The bending map in polar coordinates. -/
theorem bend_apply (z : ℂ) : bend μ c δ z = δ * ((‖z‖ * Real.sin (z.arg - μ) : ℝ) +
    (c * softAbs (‖z‖ * Real.sin (z.arg - μ)) - ‖z‖ * Real.cos (z.arg - μ) : ℝ) * Complex.I) := by
  have h1 : Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * z =
      (‖z‖ * Real.sin (z.arg - μ) : ℝ) - (‖z‖ * Real.cos (z.arg - μ) : ℝ) * Complex.I := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    have h2 : (-(μ + Real.pi / 2 : ℝ) * Complex.I) + z.arg * Complex.I =
        (z.arg - μ - Real.pi / 2 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [mul_left_comm, ← Complex.exp_add, h2, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    push_cast
    ring
  rw [bend, h1]
  have h3 : (((‖z‖ * Real.sin (z.arg - μ) : ℝ) : ℂ) -
      (‖z‖ * Real.cos (z.arg - μ) : ℝ) * Complex.I).re = ‖z‖ * Real.sin (z.arg - μ) := by
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero,
      sub_zero]
  rw [h3]
  push_cast
  ring

/-- The size of the sine does not depend on the sign of the angle. -/
theorem abs_sin_abs (x : ℝ) : |Real.sin (|x|)| = |Real.sin x| := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  rw [Real.sin_neg, abs_neg]

/-- The directions below two rays, on them, and above them. -/
theorem slope_cases {β η : ℝ} (hβ : 0 < β) (hβ' : β < Real.pi) (hη : |η| < 2 * Real.pi - β) :
    (|η| < β → Real.cos β * |Real.sin η| - Real.sin β * Real.cos η < 0) ∧
      (|η| = β → Real.cos β * |Real.sin η| - Real.sin β * Real.cos η = 0) ∧
        (β < |η| → 0 < Real.cos β * |Real.sin η| - Real.sin β * Real.cos η) := by
  have h0 := abs_nonneg η
  rw [← abs_sin_abs, ← Real.cos_abs η]
  set t := |η|
  rcases le_or_gt t Real.pi with h | h
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h)]
    have e : Real.cos β * Real.sin t - Real.sin β * Real.cos t = Real.sin (t - β) := by
      rw [Real.sin_sub]
      ring
    rw [e]
    refine ⟨fun h1 => Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith),
      fun h1 => by rw [h1, sub_self, Real.sin_zero],
      fun h1 => Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  · have h1 : Real.sin t < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    rw [abs_of_neg h1]
    refine ⟨fun h2 => by linarith, fun h2 => by linarith, fun _ => ?_⟩
    have := Real.sin_pos_of_pos_of_lt_pi (x := t + β - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi, Real.sin_add] at this
    linarith

/-- A smooth line of the plane which consists far out of the points of argument `a` or `b`. -/
structure IsRadialLine (L : Set ℂ) (a b : ℝ) : Prop where
  isClosed : IsClosed L
  isPreconnected : IsPreconnected L
  isCurveAt : ∀ p ∈ L, IsCurveAt L p
  exists_radius : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → (z ∈ L ↔ z.arg = a ∨ z.arg = b)

variable {a b : ℝ}

/-- The angle from the middle of two directions. -/
theorem abs_arg_sub_lt (ha : -Real.pi < a) (hb : b ≤ Real.pi) (z : ℂ) :
    |z.arg - (a + b) / 2| < 2 * Real.pi - (b - a) / 2 := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  rw [abs_lt]
  constructor <;> linarith

/-- The real part after bending. -/
theorem re_bend (z : ℂ) : (bend μ c δ z).re = δ * (‖z‖ * Real.sin (z.arg - μ)) := by
  rw [bend_apply, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero, Complex.ofReal_re]

/-- The imaginary part after bending. -/
theorem im_bend (z : ℂ) : (bend μ c δ z).im =
    δ * (c * softAbs (‖z‖ * Real.sin (z.arg - μ)) - ‖z‖ * Real.cos (z.arg - μ)) := by
  rw [bend_apply, Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im,
    mul_one, Complex.ofReal_im, zero_add]

/-- The bending map grows at most linearly. -/
theorem norm_bend_le (hδ : 0 < δ) (z : ℂ) : ‖bend μ c δ z‖ ≤ δ * (1 + |c|) * ‖z‖ := by
  have h1 : ‖Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * z‖ = ‖z‖ := by
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [bend, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hδ.le
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h2 := (abs_softAbs_le (Complex.exp (-(μ + Real.pi / 2 : ℝ) * Complex.I) * z).re).trans
    (Complex.abs_re_le_norm _)
  rw [h1] at h2
  nlinarith [abs_nonneg c]

/-- **The bending map makes a line with two rays a long curve.** -/
theorem IsRadialLine.isLongCurve_bend {L : Set ℂ} (h : IsRadialLine L a b) (ha : -Real.pi < a)
    (hab : a < b) (hb : b ≤ Real.pi) (hc : c * Real.sin ((b - a) / 2) = Real.cos ((b - a) / 2))
    (hδ : 0 < δ) : IsLongCurve (bend ((a + b) / 2) c δ '' L) := by
  have hne := hδ.ne'
  have e : bend ((a + b) / 2) c δ '' L = unbend ((a + b) / 2) c δ ⁻¹' L :=
    congrFun (image_eq_preimage_of_inverse (unbend_bend hne) (bend_unbend hne)) L
  obtain ⟨R, hR⟩ := h.exists_radius
  set β := (b - a) / 2
  have hβ : 0 < β := by simp only [β]; linarith
  have hβ' : β < Real.pi := by simp only [β]; linarith
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ hβ'
  refine ⟨e ▸ h.isClosed.preimage contDiff_unbend.continuous,
    h.isPreconnected.image _ contDiff_bend.continuous.continuousOn, fun p hp => ?_, ?_⟩
  · rw [e] at hp ⊢
    refine isCurveAt_preimage (h.isCurveAt _ hp) contDiff_unbend fun v => ?_
    have h1 : HasFDerivAt (unbend ((a + b) / 2) c δ ∘ bend ((a + b) / 2) c δ) _
        (unbend ((a + b) / 2) c δ p) :=
      (contDiff_unbend.differentiable (by simp) _).hasFDerivAt.comp _
        (contDiff_bend.differentiable (by simp) _).hasFDerivAt
    rw [bend_unbend hne, show unbend ((a + b) / 2) c δ ∘ bend ((a + b) / 2) c δ = id from
      funext (unbend_bend hne)] at h1
    exact ⟨_, congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (h1.unique (hasFDerivAt_id _))⟩
  · refine ⟨δ * (1 + |c|) * max |R| (max 1 (Real.sin β)⁻¹), fun p hp => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, bend ((a + b) / 2) c δ z = p := ⟨_, bend_unbend hne p⟩
    have hz : max |R| (max 1 (Real.sin β)⁻¹) < ‖z‖ :=
      lt_of_mul_lt_mul_left (hp.trans_le (norm_bend_le hδ z)) (by positivity)
    have hz1 : R < ‖z‖ := (le_abs_self R).trans_lt ((le_max_left _ _).trans_lt hz)
    have hz2 : 1 < ‖z‖ * Real.sin β := by
      rw [← inv_mul_lt_iff₀' hsin, mul_one]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz
    have h1 : bend ((a + b) / 2) c δ z ∈ bend ((a + b) / 2) c δ '' L ↔ z ∈ L := by
      rw [e, mem_preimage, unbend_bend hne]
    have h2 : z.arg = a ∨ z.arg = b ↔ |z.arg - (a + b) / 2| = β := by
      simp only [β, abs_eq (show (0 : ℝ) ≤ (b - a) / 2 by linarith)]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    obtain ⟨c1, c2, c3⟩ := slope_cases hβ hβ' (abs_arg_sub_lt ha hb z)
    -- where the soft absolute value is the absolute value
    have h3 : 1 ≤ |‖z‖ * Real.sin (z.arg - (a + b) / 2)| →
        (bend ((a + b) / 2) c δ z).im * Real.sin β = δ * ‖z‖ * (Real.cos β *
          |Real.sin (z.arg - (a + b) / 2)| - Real.sin β * Real.cos (z.arg - (a + b) / 2)) := by
      intro h4
      rw [im_bend, softAbs_of_one_le h4, abs_mul, abs_norm, ← hc]
      ring
    rw [h1, hR z hz1, h2]
    constructor
    · intro h4
      have h5 : |Real.sin (z.arg - (a + b) / 2)| = Real.sin β := by
        rw [← abs_sin_abs, h4, abs_of_pos hsin]
      have h6 := h3 (by rw [abs_mul, abs_norm, h5]; exact hz2.le)
      rw [c2 h4, mul_zero] at h6
      exact (mul_eq_zero.1 h6).resolve_right hsin.ne'
    · intro h4
      have h5 : δ * 1 < ‖bend ((a + b) / 2) c δ z‖ := by
        refine lt_of_le_of_lt ?_ hp
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hδ.le
        have h6 : 1 ≤ max |R| (max 1 (Real.sin β)⁻¹) :=
          (le_max_left _ _).trans (le_max_right _ _)
        nlinarith [abs_nonneg c]
      have h6 : ‖bend ((a + b) / 2) c δ z‖ = |(bend ((a + b) / 2) c δ z).re| := by
        rw [← Complex.re_add_im (bend ((a + b) / 2) c δ z), h4]
        simp
      rw [h6, re_bend, abs_mul, abs_of_pos hδ] at h5
      have h7 := h3 (lt_of_mul_lt_mul_left h5 hδ.le).le
      rw [h4, zero_mul, eq_comm, mul_eq_zero] at h7
      have h8 := h7.resolve_left (by
        have : 0 < ‖z‖ := by
          rcases (norm_nonneg z).lt_or_eq with h | h
          · exact h
          · rw [← h] at hz2
            linarith
        positivity)
      rcases lt_trichotomy |z.arg - (a + b) / 2| β with h | h | h
      · exact absurd h8 (c1 h).ne
      · exact h
      · exact absurd h8 (c3 h).ne'

/-- The height of a point after bending, up to a bounded error. -/
theorem dist_im_bend_le {β : ℝ} (hc : c * Real.sin β = Real.cos β) (hδ : 0 < δ) (z : ℂ) :
    dist ((bend μ c δ z).im * Real.sin β) (δ * ‖z‖ * (Real.cos β * |Real.sin (z.arg - μ)| -
      Real.sin β * Real.cos (z.arg - μ))) ≤ 2 * δ * |c| := by
  have h1 := dist_softAbs_le (‖z‖ * Real.sin (z.arg - μ))
  rw [abs_mul, abs_norm, Real.dist_eq] at h1
  have h2 : (bend μ c δ z).im * Real.sin β - δ * ‖z‖ * (Real.cos β * |Real.sin (z.arg - μ)| -
      Real.sin β * Real.cos (z.arg - μ)) = δ * c * Real.sin β *
        (softAbs (‖z‖ * Real.sin (z.arg - μ)) - ‖z‖ * |Real.sin (z.arg - μ)|) := by
    rw [im_bend, ← hc]
    ring
  rw [Real.dist_eq, h2, abs_mul, abs_mul, abs_mul, abs_of_pos hδ]
  have h3 : δ * |c| * |Real.sin β| ≤ δ * |c| :=
    mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one β)
  calc _ ≤ δ * |c| * 2 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A line contains points far out on each of its rays. -/
theorem IsRadialLine.exists_mem {L : Set ℂ} {θ : ℝ} (h : IsRadialLine L a b) (hθ : θ = a ∨ θ = b)
    (hθ' : θ ∈ Ioc (-Real.pi) Real.pi) (r : ℝ) : ∃ z ∈ L, r ≤ ‖z‖ ∧ z.arg = θ := by
  obtain ⟨R, hR⟩ := h.exists_radius
  set s : ℝ := max |R| |r| + 1
  have hs : 0 < s := by positivity
  have hn : ‖(s * (Complex.cos θ + Complex.sin θ * Complex.I) : ℂ)‖ = s := by
    rw [← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have ha := Complex.arg_mul_cos_add_sin_mul_I hs hθ'
  refine ⟨_, (hR _ ?_).2 (ha.symm ▸ hθ), ?_, ha⟩
  · rw [hn]
    linarith [le_abs_self R, le_max_left |R| |r|]
  · rw [hn]
    linarith [le_abs_self r, le_max_right |R| |r|]

section Ends

variable {L : Set ℂ} {a' b' θ : ℝ} (h : IsRadialLine L a' b') (hθ : θ = a' ∨ θ = b')
  (hθ' : θ ∈ Ioc (-Real.pi) Real.pi) (ha : -Real.pi < a) (hab : a < b) (hb : b ≤ Real.pi)
  (hc : c * Real.sin ((b - a) / 2) = Real.cos ((b - a) / 2)) (hδ : 0 < δ)

include h hθ hθ' ha hab hb hc hδ

/-- A ray above the two bent rays rises beyond all bounds. -/
theorem IsRadialLine.exists_le_im_bend (hn : θ ∉ Icc a b) (κ : ℝ) :
    ∃ p ∈ bend ((a + b) / 2) c δ '' L, κ ≤ p.im := by
  have hsin : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : (b - a) / 2 < |θ - (a + b) / 2| := by
    rw [lt_abs]
    rcases lt_or_ge θ a with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith [lt_of_not_ge fun h' => hn ⟨h, h'⟩])
  obtain ⟨z₀, -, -, hz₀⟩ := h.exists_mem hθ hθ' 0
  have hv := (slope_cases (η := θ - (a + b) / 2) (by linarith) (by linarith)
    (hz₀ ▸ abs_arg_sub_lt ha hb z₀)).2.2 h1
  set v := Real.cos ((b - a) / 2) * |Real.sin (θ - (a + b) / 2)| -
    Real.sin ((b - a) / 2) * Real.cos (θ - (a + b) / 2)
  obtain ⟨z, hz, hzn, hza⟩ := h.exists_mem hθ hθ' ((κ * Real.sin ((b - a) / 2) + 2 * δ * |c|) /
    (δ * v))
  refine ⟨_, mem_image_of_mem _ hz, ?_⟩
  have h2 := dist_im_bend_le (μ := (a + b) / 2) hc hδ z
  rw [hza, Real.dist_eq] at h2
  rw [div_le_iff₀ (by positivity)] at hzn
  refine le_of_mul_le_mul_right ?_ hsin
  have h3 := (abs_le.1 h2).1
  have h4 : ‖z‖ * (δ * v) = δ * ‖z‖ * v := by ring
  linarith

/-- A ray between the two bent rays falls beyond all bounds. -/
theorem IsRadialLine.exists_im_bend_le (hn : θ ∈ Ioo a b) (κ : ℝ) :
    ∃ p ∈ bend ((a + b) / 2) c δ '' L, p.im ≤ κ := by
  have hsin : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : |θ - (a + b) / 2| < (b - a) / 2 := by
    rw [abs_lt]
    constructor <;> linarith [hn.1, hn.2]
  obtain ⟨z₀, -, -, hz₀⟩ := h.exists_mem hθ hθ' 0
  have hv := (slope_cases (η := θ - (a + b) / 2) (by linarith) (by linarith)
    (hz₀ ▸ abs_arg_sub_lt ha hb z₀)).1 h1
  set v := Real.cos ((b - a) / 2) * |Real.sin (θ - (a + b) / 2)| -
    Real.sin ((b - a) / 2) * Real.cos (θ - (a + b) / 2)
  obtain ⟨z, hz, hzn, hza⟩ := h.exists_mem hθ hθ' ((κ * Real.sin ((b - a) / 2) - 2 * δ * |c|) /
    (δ * v))
  refine ⟨_, mem_image_of_mem _ hz, ?_⟩
  have h2 := dist_im_bend_le (μ := (a + b) / 2) hc hδ z
  rw [hza, Real.dist_eq] at h2
  rw [div_le_iff_of_neg (mul_neg_of_pos_of_neg hδ hv)] at hzn
  refine le_of_mul_le_mul_right ?_ hsin
  have h3 := (abs_le.1 h2).2
  have h4 : ‖z‖ * (δ * v) = δ * ‖z‖ * v := by ring
  linarith

end Ends

/-- After scaling, a bent line lies below the level `1`. -/
theorem IsRadialLine.exists_scale {L : Set ℂ} (h : IsRadialLine L a b) (ha : -Real.pi < a)
    (hab : a < b) (hb : b ≤ Real.pi) (hc : c * Real.sin ((b - a) / 2) = Real.cos ((b - a) / 2)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ p ∈ bend ((a + b) / 2) c δ '' L, p.im < 1 := by
  obtain ⟨R, hR⟩ := (h.isLongCurve_bend ha hab hb hc one_pos).exists_radius
  refine ⟨(|R| + 1)⁻¹, by positivity, fun δ hδ hδR => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 : (bend ((a + b) / 2) c 1 z).im ≤ |R| := by
    rcases lt_or_ge R ‖bend ((a + b) / 2) c 1 z‖ with h | h
    · rw [(hR _ h).1 (mem_image_of_mem _ hz)]
      exact abs_nonneg R
    · exact (Complex.im_le_norm _).trans (h.trans (le_abs_self R))
  have h2 : (bend ((a + b) / 2) c δ z).im = δ * (bend ((a + b) / 2) c 1 z).im := by
    rw [im_bend, im_bend, one_mul]
  have h3 : δ * (|R| + 1) ≤ 1 := by
    rwa [← le_inv_mul_iff₀' (by positivity), mul_one]
  rw [h2]
  nlinarith

/-- **Ends of disjoint lines do not cross.**  If one ray of a line lies between the two rays of
another one, so does its other ray. -/
theorem IsRadialLine.mem_Icc_of_mem_Ioo {L L' : Set ℂ} {a' b' θ θ' : ℝ} (h : IsRadialLine L a b)
    (h' : IsRadialLine L' a' b') (hd : Disjoint L L') (ha : -Real.pi < a) (hab : a < b)
    (hb : b ≤ Real.pi) (hθ : θ = a' ∨ θ = b') (hθI : θ ∈ Ioc (-Real.pi) Real.pi)
    (hθ' : θ' = a' ∨ θ' = b') (hθI' : θ' ∈ Ioc (-Real.pi) Real.pi) (hθab : θ ∈ Ioo a b) :
    θ' ∈ Icc a b := by
  by_contra hn
  have hsin : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : Real.cos ((b - a) / 2) / Real.sin ((b - a) / 2) * Real.sin ((b - a) / 2) =
      Real.cos ((b - a) / 2) := div_mul_cancel₀ _ hsin.ne'
  set c := Real.cos ((b - a) / 2) / Real.sin ((b - a) / 2)
  obtain ⟨δ, hδ, hlt⟩ := h.exists_scale ha hab hb hc
  set B := bend ((a + b) / 2) c δ
  set H : Set ℂ := {z | 1 ≤ z.im}
  obtain ⟨q, hq, hq1⟩ := h'.exists_le_im_bend hθ' hθI' ha hab hb hc hδ hn 1
  have hE : IsPreconnected (H ∪ B '' L') :=
    (convex_halfSpace_im_ge 1).isPreconnected.union q hq1 hq
      (h'.isPreconnected.image _ contDiff_bend.continuous.continuousOn)
  have hdE : Disjoint (B '' L) (H ∪ B '' L') := disjoint_union_right.2
    ⟨disjoint_left.2 fun z hz h1 => (hlt δ hδ le_rfl z hz).not_ge h1,
      (disjoint_image_iff (LeftInverse.injective (unbend_bend hδ.ne'))).2 hd⟩
  obtain ⟨Φ, O, ρ, -, -, -, -, -, -, hΦ, hρ⟩ :=
    (h.isLongCurve_bend ha hab hb hc hδ).exists_lowerChart hE hdE fun y hy =>
      Or.inl (by simpa [H] using hy)
  obtain ⟨p, hp, hp1⟩ := h'.exists_im_bend_le hθ hθI ha hab hb hc hδ hθab (-|ρ| - 1)
  have h1 : Φ p = p := hρ p (by
    have := (neg_le_abs p.im).trans (Complex.abs_im_le_norm p)
    linarith [le_abs_self ρ])
  exact hΦ.le_bot ⟨⟨p, mem_ofPred.2 (by linarith [abs_nonneg ρ]), h1⟩, Or.inr hp⟩

/-- **Systems of lines are classified by their ends.**  Two finite systems of disjoint smooth lines
of the plane, each of which consists of two rays far out, are isotopic by an isotopy with compact
support if the rays are the same. -/
theorem exists_isSupportedFamily_radialLines {ι : Type*} {L L' : ι → Set ℂ} {a b : ι → ℝ}
    (hL : ∀ i, IsRadialLine (L i) (a i) (b i)) (hL' : ∀ i, IsRadialLine (L' i) (a i) (b i))
    (hd : Pairwise (Disjoint on L)) (hd' : Pairwise (Disjoint on L')) (ha : ∀ i, -Real.pi < a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ Real.pi) (s : Finset ι) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily univ Θ ∧ ∀ i ∈ s, Θ 1 '' L i = L' i := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨_, IsSupportedFamily.refl univ, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  -- the line with the closest ends
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i => b i - a i) hs
  obtain ⟨Θ, hΘ, hΘL⟩ := ih _ (Finset.erase_ssubset hi)
  have hend : ∀ j ∈ s.erase i, ∃ θ, (θ = a j ∨ θ = b j) ∧ θ ∈ Ioc (-Real.pi) Real.pi ∧
      θ ∉ Icc (a i) (b i) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have h1 := hmin j hjs
    have h2 := hab j
    by_contra! h3
    have h4 := h3 (a j) (Or.inl rfl) ⟨ha j, h2.le.trans (hb j)⟩
    have h5 := h3 (b j) (Or.inr rfl) ⟨(ha j).trans h2, hb j⟩
    have h6 : a j = a i := by linarith [h4.1, h5.2]
    obtain ⟨R, hR⟩ := (hL i).exists_radius
    obtain ⟨z, hz, hzn, hza⟩ := (hL j).exists_mem (Or.inl rfl) ⟨ha j, h2.le.trans (hb j)⟩ (R + 1)
    exact (hd hji).le_bot ⟨hz, (hR z (by linarith)).2 (Or.inl (hza.trans h6))⟩
  -- bend the plane so that this line is the real axis far out, and scale it
  set μ := (a i + b i) / 2
  set c := Real.cos ((b i - a i) / 2) / Real.sin ((b i - a i) / 2)
  have hsin : 0 < Real.sin ((b i - a i) / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hab i]) (by linarith [ha i, hb i])
  have hc : c * Real.sin ((b i - a i) / 2) = Real.cos ((b i - a i) / 2) :=
    div_mul_cancel₀ _ hsin.ne'
  obtain ⟨δ₁, hδ₁, hlt⟩ := (hL i).exists_scale (ha i) (hab i) (hb i) hc
  obtain ⟨δ₂, hδ₂, hlt'⟩ := (hL' i).exists_scale (ha i) (hab i) (hb i) hc
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hinj : Injective (bend μ c δ) := LeftInverse.injective (unbend_bend hδ.ne')
  have hB : Continuous (bend μ c δ) := contDiff_bend.continuous
  have hcl : ∀ K : Set ℂ, IsClosed K → IsClosed (bend μ c δ '' K) := fun K hK => by
    rw [congrFun (image_eq_preimage_of_inverse (unbend_bend hδ.ne') (bend_unbend hδ.ne')) K]
    exact hK.preimage contDiff_unbend.continuous
  obtain ⟨Ψ, hΨ, hΨi, hΨs⟩ := exists_isSupportedFamily_insert (M := fun j => bend μ c δ '' L j)
    (M' := fun j => bend μ c δ '' L' j) (i := i) (s.erase i).finite_toSet
    ((hL i).isLongCurve_bend (ha i) (hab i) (hb i) hc hδ)
    ((hL' i).isLongCurve_bend (ha i) (hab i) (hb i) hc hδ)
    (hlt δ hδ (min_le_left _ _)) (hlt' δ hδ (min_le_right _ _))
    (fun j hj => by
      obtain ⟨θ, h1, h2, h3⟩ := hend j hj
      exact ⟨hcl _ (hL j).isClosed, (hL j).isPreconnected.image _ hB.continuousOn,
        (disjoint_image_iff hinj).2 (hd (Finset.ne_of_mem_erase hj).symm),
        (hL j).exists_le_im_bend h1 h2 (ha i) (hab i) (hb i) hc hδ h3 1⟩)
    (fun j hj => by
      obtain ⟨θ, h1, h2, h3⟩ := hend j hj
      exact ⟨hcl _ (hL' j).isClosed, (hL' j).isPreconnected.image _ hB.continuousOn,
        (disjoint_image_iff hinj).2 (hd' (Finset.ne_of_mem_erase hj).symm),
        (hL' j).exists_le_im_bend h1 h2 (ha i) (hab i) (hb i) hc hδ h3 1⟩)
    (isSupportedFamily_conj hΘ (S := bend μ c δ) contDiff_bend contDiff_unbend
      (unbend_bend hδ.ne') (bend_unbend hδ.ne')) fun j hj => by
        simp only [image_image, unbend_bend hδ.ne']
        rw [← hΘL j hj, image_image]
  refine ⟨_, isSupportedFamily_conj hΨ (S := unbend μ c δ) (T := bend μ c δ) contDiff_unbend
    contDiff_bend (bend_unbend hδ.ne') (unbend_bend hδ.ne'), fun j hj => ?_⟩
  have h1 : Ψ 1 '' (bend μ c δ '' L j) = bend μ c δ '' L' j := by
    rcases eq_or_ne j i with rfl | h
    · exact hΨi
    · exact hΨs j (Finset.mem_erase.2 ⟨h, hj⟩)
  have h2 := congrArg (image (unbend μ c δ)) h1
  simpa only [image_image, unbend_bend hδ.ne', image_id'] using h2

end FurtherNotions.AnnularCobordism
