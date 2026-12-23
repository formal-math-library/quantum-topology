/-
Isotopies of the plane which move every point along a vertical or a horizontal line.
-/
import Canon.Lemmas.Analysis.ContractingDisplacement
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.InverseAdd

/-!
# Isotopies along the vertical lines

An isotopy of the plane which moves every point along the vertical line through it does not change
the crossings of a curve with the vertical lines.  It can turn the curve into any direction at
finitely many of them.

## Main definitions

* `FurtherProofs.KuperbergHennings.verticalShift g t`: the plane moved upwards by the part `t` of
  the function `g`.
* `FurtherProofs.KuperbergHennings.sideShift h t`: the plane moved to the right by the part `t` of
  the function `h`.

## Main results

* `exists_contDiff_inverse_verticalShift`, `exists_contDiff_inverse_sideShift`: these isotopies
  consist of diffeomorphisms.
* `exists_verticalProfile`: a function `g` with given slopes at finitely many points.
-/

open scoped ContDiff Topology NNReal
open Complex (I)
open Filter Set

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The plane moved upwards by the part `t` of the function `g`. -/
def verticalShift (g : ℂ → ℝ) (t : ℝ) (p : ℂ) : ℂ :=
  p + (Real.smoothTransition t * g p : ℝ) * I

variable {g : ℂ → ℝ}

theorem verticalShift_of_nonpos {t : ℝ} (ht : t ≤ 0) (p : ℂ) : verticalShift g t p = p := by
  simp [verticalShift, Real.smoothTransition.zero_of_nonpos ht]

theorem verticalShift_one (p : ℂ) : verticalShift g 1 p = p + g p * I := by
  simp [verticalShift]

theorem verticalShift_of_eq_zero {p : ℂ} (h : g p = 0) (t : ℝ) : verticalShift g t p = p := by
  simp [verticalShift, h]

/-- Every point stays on its vertical line. -/
theorem re_verticalShift (t : ℝ) (p : ℂ) : (verticalShift g t p).re = p.re := by
  simp [verticalShift]

theorem im_verticalShift (t : ℝ) (p : ℂ) :
    (verticalShift g t p).im = p.im + Real.smoothTransition t * g p := by
  simp [verticalShift]

/-- The isotopy is smooth in the time and the point together. -/
theorem contDiff_verticalShift (hg : ContDiff ℝ ∞ g) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : E → ℝ} {f : E → ℂ} (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => verticalShift g (s x) (f x) :=
  hf.add ((Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp hs).mul (hg.comp hf))).mul contDiff_const)

/-- **The isotopy consists of diffeomorphisms**, with an inverse which is smooth in the time and the
point together. -/
theorem exists_contDiff_inverse_verticalShift (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I)) :
    ∃ S : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun z : ℝ × ℂ => S z.1 z.2) ∧
      (∀ t p, S t (verticalShift g t p) = p) ∧ ∀ t p, verticalShift g t (S t p) = p := by
  have hδ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ =>
      Real.smoothTransition z.1.1 * g (z.1.2 + z.2 * I) := by
    refine (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul (hg.comp ?_)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  obtain ⟨h, hh, h1, h2⟩ := Topology.exists_contDiff_inverse_add hδ fun p => by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    have h3 := (hg' p.2).dist_le_mul y y'
    rw [Real.dist_eq] at h3 ⊢
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h3
  refine ⟨fun t p => p.re + h ((t, p.re), p.im) * I, ?_, fun t p => ?_, fun t p => ?_⟩
  · have hre : ContDiff ℝ ∞ fun z : ℝ × ℂ => z.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ fun z : ℝ × ℂ => z.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    exact (Complex.ofRealCLM.contDiff.comp hre).add ((Complex.ofRealCLM.contDiff.comp
      (hh.comp ((contDiff_fst.prodMk hre).prodMk him))).mul contDiff_const)
  · refine Complex.ext (by simp [re_verticalShift]) ?_
    have := h2 (t, p.re) p.im
    simp only [Complex.re_add_im] at this
    simp [re_verticalShift, im_verticalShift, this]
  · refine Complex.ext (by simp [re_verticalShift]) ?_
    have := h1 (t, p.re) p.im
    simp [im_verticalShift, this]

/-! ### Shifts to the right -/

/-- The plane moved to the right by the part `t` of the function `h`. -/
def sideShift (h : ℂ → ℝ) (t : ℝ) (p : ℂ) : ℂ :=
  p + (Real.smoothTransition t * h p : ℝ)

section SideShift

variable {h : ℂ → ℝ}

theorem sideShift_of_nonpos {t : ℝ} (ht : t ≤ 0) (p : ℂ) : sideShift h t p = p := by
  simp [sideShift, Real.smoothTransition.zero_of_nonpos ht]

theorem sideShift_of_one_le {t : ℝ} (ht : 1 ≤ t) (p : ℂ) : sideShift h t p = p + h p := by
  simp [sideShift, Real.smoothTransition.one_of_one_le ht]

theorem sideShift_of_eq_zero {p : ℂ} (hp : h p = 0) (t : ℝ) : sideShift h t p = p := by
  simp [sideShift, hp]

theorem contDiff_sideShift (hh : ContDiff ℝ ∞ h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : E → ℝ} {f : E → ℂ} (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => sideShift h (s x) (f x) :=
  hf.add (Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp hs).mul (hh.comp hf)))

/-- The shifts to the right by a function which varies slowly are diffeomorphisms. -/
theorem exists_contDiff_inverse_sideShift (hh : ContDiff ℝ ∞ h) (hh' : LipschitzWith (1 / 2) h) :
    ∃ S : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun z : ℝ × ℂ => S z.1 z.2) ∧
      (∀ t p, S t (sideShift h t p) = p) ∧ ∀ t p, sideShift h t (S t p) = p := by
  have hδ : ContDiff ℝ ∞ fun z : ℝ × ℂ => ((Real.smoothTransition z.1 * h z.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hh.comp contDiff_snd))
  obtain ⟨S, hS, h1, h2⟩ := Topology.exists_contDiff_inverse_add hδ fun t => by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h3 := hh'.dist_le_mul p q
    rw [Real.dist_eq] at h3
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _), Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h3
  exact ⟨fun t p => S (t, p), hS, fun t p => h2 t p, fun t p => h1 t p⟩

end SideShift

/-- A function with a given slope at one point, which varies slowly along the vertical lines. -/
theorem exists_verticalProfile_single (z : ℂ) (c : ℝ) {U : Set ℂ} (hU : U ∈ 𝓝 z) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x : ℝ, LipschitzWith ε fun y : ℝ => g (x + y * I)) ∧
      (∀ p ∉ U, g p = 0) ∧ g z = 0 ∧ HasFDerivAt g (c • Complex.reCLM) z := by
  let η : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := (η.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport η.hasCompactSupport
    one_ne_zero
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set δ := r / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set δ' := min δ (ε * δ / (2 * |c| * C + 1)) with hδ'
  have hpos : 0 < 2 * |c| * C + 1 := by positivity
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  have hzero : ∀ t : ℝ, 2 ≤ |t| → η t = 0 := fun t ht => by
    refine η.zero_of_le_dist ?_
    simpa [Real.dist_eq] using ht
  have hone : ∀ t : ℝ, |t| ≤ 1 → η t = 1 := fun t ht => by
    refine η.one_of_mem_closedBall ?_
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  refine ⟨fun p => c * (p.re - z.re) * η ((p.re - z.re) / δ') * η ((p.im - z.im) / δ), ?_,
    fun x => ?_, fun p hp => ?_, by simp, ?_⟩
  · have hre : ContDiff ℝ ∞ fun p : ℂ => p.re - z.re := Complex.reCLM.contDiff.sub contDiff_const
    have him : ContDiff ℝ ∞ fun p : ℂ => p.im - z.im := Complex.imCLM.contDiff.sub contDiff_const
    exact ((contDiff_const.mul hre).mul (η.contDiff.comp (hre.div_const _))).mul
      (η.contDiff.comp (him.div_const _))
  · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    have h1 : |c * (x - z.re) * η ((x - z.re) / δ')| ≤ |c| * (2 * δ') := by
      rcases le_or_gt (2 * δ') |x - z.re| with h | h
      · rw [hzero _ (by rwa [abs_div, abs_of_pos hδ'0, le_div_iff₀ hδ'0]), mul_zero, abs_zero]
        positivity
      · rw [abs_mul, abs_mul, abs_of_nonneg η.nonneg]
        exact (mul_le_of_le_one_right (by positivity) η.le_one).trans
          (mul_le_mul_of_nonneg_left h.le (abs_nonneg c))
    have h2 : |η ((y - z.im) / δ) - η ((y' - z.im) / δ)| ≤ C * (|y - y'| / δ) := by
      have := hC.dist_le_mul ((y - z.im) / δ) ((y' - z.im) / δ)
      rwa [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div,
        abs_of_pos hδ0] at this
    have h3 : |c| * (2 * δ') * C ≤ ε * δ := by
      have h4 : δ' * (2 * |c| * C + 1) ≤ ε * δ := by
        have := min_le_right δ (ε * δ / (2 * |c| * C + 1))
        rwa [← hδ', le_div_iff₀ hpos] at this
      nlinarith
    simp only [Real.dist_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add]
    rw [← mul_sub, abs_mul]
    calc _ ≤ |c| * (2 * δ') * (C * (|y - y'| / δ)) := by gcongr
      _ = |c| * (2 * δ') * C * (|y - y'| / δ) := by ring
      _ ≤ ε * δ * (|y - y'| / δ) := by gcongr
      _ = ε * |y - y'| := by field_simp
  · have h1 : r ≤ ‖p - z‖ := not_lt.1 fun h => hp (hrU (by rwa [Metric.mem_ball, dist_eq_norm]))
    have h2 := h1.trans (Complex.norm_le_abs_re_add_abs_im (p - z))
    rw [Complex.sub_re, Complex.sub_im] at h2
    beta_reduce
    rcases le_or_gt (2 * δ) |p.re - z.re| with h | h
    · have h3 := min_le_left δ (ε * δ / (2 * |c| * C + 1))
      rw [hzero ((p.re - z.re) / δ') (by
        rw [abs_div, abs_of_pos hδ'0, le_div_iff₀ hδ'0]
        linarith), mul_zero, zero_mul]
    · rw [hzero ((p.im - z.im) / δ) (by
        rw [abs_div, abs_of_pos hδ0, le_div_iff₀ hδ0]
        linarith), mul_zero]
  · have h1 : HasFDerivAt (fun p : ℂ => c * (p.re - z.re)) (c • Complex.reCLM) z :=
      (Complex.reCLM.hasFDerivAt.sub_const z.re).const_mul c
    refine h1.congr_of_eventuallyEq ?_
    have hre : ∀ᶠ p : ℂ in 𝓝 z, |p.re - z.re| < δ' := by
      have hc : ContinuousAt (fun p : ℂ => |p.re - z.re|) z := by fun_prop
      exact hc.eventually_lt_const (by simpa using hδ'0)
    have him : ∀ᶠ p : ℂ in 𝓝 z, |p.im - z.im| < δ := by
      have hc : ContinuousAt (fun p : ℂ => |p.im - z.im|) z := by fun_prop
      exact hc.eventually_lt_const (by simpa using hδ0)
    filter_upwards [hre, him] with p h2 h3
    rw [hone ((p.re - z.re) / δ') (by rw [abs_div, abs_of_pos hδ'0, div_le_one hδ'0]; exact h2.le),
      hone ((p.im - z.im) / δ) (by rw [abs_div, abs_of_pos hδ0, div_le_one hδ0]; exact h3.le),
      mul_one, mul_one]

/-- **A function with given slopes at finitely many points**, which varies slowly along the vertical
lines and vanishes outside a given neighbourhood of the points. -/
theorem exists_verticalProfile {ι : Type*} [Fintype ι] {z : ι → ℂ} (hz : Function.Injective z)
    (c : ι → ℝ) {U : Set ℂ} (hU : IsOpen U) (hzU : ∀ i, z i ∈ U) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I)) ∧
      (∀ p ∉ U, g p = 0) ∧ ∀ i, g (z i) = 0 ∧ HasFDerivAt g (c i • Complex.reCLM) (z i) := by
  obtain ⟨V, hV, hdis⟩ := (Set.finite_range z).t2_separation
  have hε : (0 : ℝ≥0) < 1 / (2 * (Fintype.card ι + 1)) := by positivity
  choose g hg hg' hgU hgz hgd using fun i => exists_verticalProfile_single (z i) (c i)
    (Filter.inter_mem (hU.mem_nhds (hzU i)) ((hV (z i)).2.mem_nhds (hV (z i)).1)) hε
  have hfar : ∀ i j, j ≠ i → ∀ p ∈ V (z i), g j p = 0 := fun i j hij p hp => hgU j p fun h =>
    (hdis (mem_range_self j) (mem_range_self i) (hz.ne hij)).le_bot ⟨h.2, hp⟩
  refine ⟨fun p => ∑ i, g i p, ContDiff.sum fun i _ => hg i, fun x => ?_, fun p hp => ?_,
    fun i => ⟨?_, ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hg' i x).dist_le_mul y y').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · exact Finset.sum_eq_zero fun i _ => hgU i p fun h => hp h.1
  · exact Finset.sum_eq_zero fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · exact hgz j
      · exact hfar i j h _ (hV (z i)).1
  · refine (hgd i).congr_of_eventuallyEq ?_
    filter_upwards [(hV (z i)).2.mem_nhds (hV (z i)).1] with p hp
    exact Finset.sum_eq_single i (fun j _ h => hfar i j h p hp) fun h =>
      absurd (Finset.mem_univ i) h

section Angle

variable {f : ℝ → ℂ} {α : ℝ → ℝ}

theorem hasDerivAt_verticalShift_comp (hg : ContDiff ℝ ∞ g) {s : ℝ} {v : ℂ}
    (hf : HasDerivAt f v s) :
    HasDerivAt (fun s => verticalShift g 1 (f s)) (v + fderiv ℝ g (f s) v * I) s := by
  have h := ((hg.differentiable (by simp)) (f s)).hasFDerivAt.comp_hasDerivAt s hf
  rw [show (fun s => verticalShift g 1 (f s)) = f + fun s => ((g ∘ f) s : ℂ) * I from
    funext fun s => verticalShift_one _]
  exact hf.add (h.ofReal_comp.mul_const I)

/-- The vertical direction keeps its sense. -/
theorem abs_fderiv_I_le (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I)) (p : ℂ) :
    |fderiv ℝ g p I| ≤ 1 / 2 := by
  have h1 : HasDerivAt (fun y : ℝ => (p.re : ℂ) + y * I) I p.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := p.im)).mul_const I).const_add (p.re : ℂ)
  have h2 : HasDerivAt (fun y : ℝ => g (p.re + y * I)) (fderiv ℝ g p I) p.im := by
    have h3 : HasFDerivAt g (fderiv ℝ g p) ((p.re : ℂ) + p.im * I) := by
      rw [Complex.re_add_im]
      exact ((hg.differentiable (by simp)) p).hasFDerivAt
    exact h3.comp_hasDerivAt p.im h1
  have := norm_deriv_le_of_lipschitz (hg' p.re) (x₀ := p.im)
  rw [h2.deriv] at this
  simpa using this

/-- **The angle of a curve after the isotopy.**  Where the new curve is horizontal, the angle is the
multiple of `π` next to the old one. -/
theorem exists_angle_verticalShift (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I)) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ s, deriv f s ≠ 0) (hα : Continuous α)
    (hα' : ∀ s, deriv f s = ‖deriv f s‖ * Complex.exp (α s * I)) :
    ∃ β : ℝ → ℝ, Continuous β ∧
      (∀ s, deriv (fun s => verticalShift g 1 (f s)) s =
        ‖deriv (fun s => verticalShift g 1 (f s)) s‖ * Complex.exp (β s * I)) ∧
      (∀ s, fderiv ℝ g (f s) = 0 → β s = α s) ∧
      ∀ s, (deriv f s).re ≠ 0 → (deriv (fun s => verticalShift g 1 (f s)) s).im = 0 →
        β s = -(Real.pi * ⌊1 / 2 - α s / Real.pi⌋) := by
  have hd : ∀ s, deriv (fun s => verticalShift g 1 (f s)) s =
      deriv f s + fderiv ℝ g (f s) (deriv f s) * I := fun s =>
    (hasDerivAt_verticalShift_comp hg ((hf.differentiable (by simp)) s).hasDerivAt).deriv
  set v : ℝ → ℂ := fun s => deriv f s + fderiv ℝ g (f s) (deriv f s) * I with hv
  have hre : ∀ s, (v s).re = (deriv f s).re := fun s => by simp [hv]
  have hslit : ∀ s, v s / deriv f s ∈ Complex.slitPlane := fun s => by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨r, hr, he⟩ : ∃ r : ℝ, r ≤ 0 ∧ v s = r * deriv f s := by
      rw [Complex.le_def] at hle
      refine ⟨(v s / deriv f s).re, hle.1, ?_⟩
      have : v s / deriv f s = ((v s / deriv f s).re : ℂ) := Complex.ext rfl (by simpa using hle.2)
      rw [← this, div_mul_cancel₀ _ (hf0 s)]
    have h1 : (deriv f s).re = 0 := by
      have := congrArg Complex.re he
      rw [hre, Complex.re_ofReal_mul] at this
      nlinarith [mul_self_nonneg (deriv f s).re]
    have h2 : deriv f s = (deriv f s).im • I := Complex.ext (by simp [h1]) (by simp)
    have h3 : (deriv f s).im ≠ 0 := fun h => hf0 s (by rw [h2, h, zero_smul])
    have h4 := congrArg Complex.im he
    have h5 : fderiv ℝ g (f s) (deriv f s) = (deriv f s).im * fderiv ℝ g (f s) I := by
      conv_lhs => rw [h2]
      rw [map_smul, smul_eq_mul]
    simp only [hv, h5, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h4
    have h6 := (abs_le.1 (abs_fderiv_I_le hg hg' (f s))).1
    have h7 : 1 + fderiv ℝ g (f s) I = r := mul_left_cancel₀ h3 (by linarith)
    linarith
  have hangle : ∀ s, v s = ‖v s‖ * Complex.exp ((α s + (v s / deriv f s).arg : ℝ) * I) :=
      fun s => by
    have h1 : ((‖deriv f s‖ : ℝ) : ℂ) ≠ 0 := by simpa using hf0 s
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    calc v s = v s / deriv f s * deriv f s := (div_mul_cancel₀ _ (hf0 s)).symm
      _ = ‖v s / deriv f s‖ * Complex.exp ((v s / deriv f s).arg * I) *
          (‖deriv f s‖ * Complex.exp (α s * I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I, ← hα' s]
      _ = _ := by
        rw [norm_div]
        push_cast
        field_simp
  refine ⟨fun s => α s + (v s / deriv f s).arg, ?_, fun s => ?_, fun s hs => ?_,
    fun s h1 h2 => ?_⟩
  · have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
    have hg1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    refine hα.add (continuous_iff_continuousAt.2 fun s => ?_)
    refine (Complex.continuousAt_arg (hslit s)).comp (f := fun s => v s / deriv f s) ?_
    refine ContinuousAt.div ?_ hc.continuousAt (hf0 s)
    exact (hc.add ((Complex.continuous_ofReal.comp
      ((hg1.comp hf.continuous).clm_apply hc)).mul continuous_const)).continuousAt
  · rw [hd]
    exact hangle s
  · simp [hv, hs, hf0 s]
  · rw [hd] at h2
    have hvs : v s = ((deriv f s).re : ℂ) := Complex.ext (by simp [hre]) h2
    have hv0 : ‖v s‖ ≠ 0 := by simpa [hvs] using h1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k * Real.pi = α s + (v s / deriv f s).arg := by
      refine Real.sin_eq_zero_iff.1 ?_
      have := congrArg Complex.im (hangle s)
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hvs, Complex.ofReal_im] at this
      exact (mul_eq_zero.1 (by rw [hvs] at hv0 ⊢; exact this.symm)).resolve_left hv0
    have harg : |(v s / deriv f s).arg| < Real.pi / 2 := by
      refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
      rw [hvs, Complex.div_re]
      have h3 : 0 < Complex.normSq (deriv f s) := Complex.normSq_pos.2 (hf0 s)
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_self_pos.2 h1) h3
    have hpi := Real.pi_pos
    rw [abs_lt] at harg
    have hfl : ⌊1 / 2 - α s / Real.pi⌋ = -k := by
      rw [Int.floor_eq_iff]
      have h3 : α s / Real.pi * Real.pi = α s := div_mul_cancel₀ _ hpi.ne'
      push_cast
      constructor <;> nlinarith
    rw [hfl]
    push_cast
    linarith

end Angle

end FurtherProofs.KuperbergHennings

end
