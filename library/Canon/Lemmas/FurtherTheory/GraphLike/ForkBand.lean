/-
The flat band through the fork between the two points of the forked stick.
-/
import Canon.Lemmas.Skein.ForkGraph
import Canon.Lemmas.Skein.Relative.TransverseToBoundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A band through the fork

In the parameters of the right half ring, a band runs from the middle of the end of one prong of
the fork down through the trapezoid and up to the middle of the end of the other prong.  Its
cross-sections are the pieces of rays from the point between the two ends, so that it is embedded.

## Main results

* `FurtherTheory.ForkBand.isRelFramingOf_band`: the band is a relative framing of its middle line
  in the thickened neighbourhood of the graph cut off at the two tips.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RingGraph Skein.ForkGraph

noncomputable section

namespace FurtherTheory.ForkBand

/-- The horizontal shape of the middle line: `cos (π s) (1 + 25/36 sin² (π s))`. -/
def shape (s : ℝ) : ℝ :=
  Real.cos (Real.pi * s) * (1 + 25 / 36 * Real.sin (Real.pi * s) ^ 2)

/-- The parameters of the band: `q.1` runs along it and `q.2` across. -/
def bandParam (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 - (1 + q.2 / 8) * shape q.1 / 16,
    4 - (1 + q.2 / 8) * (5 / 3 * Real.sin (Real.pi * q.1)))

/-- The band in the thickened annulus, at height zero. -/
def band (q : ℝ × ℝ) : region × ℝ := (half true (bandParam q), 0)

/-- The middle line of the band. -/
def line (s : ℝ) : region := half true (bandParam (s, 0))

/-- The two points: the middles of the ends of the prongs, of width one half. -/
def points (i : Fin 2) (t : ℝ) : region × ℝ :=
  (graph.strip (if i = 0 then 2 else 3) (1, t / 2), 0)

/-- The band is smooth. -/
theorem contDiff_bandParam : ContDiff ℝ ∞ bandParam := by
  unfold bandParam shape
  fun_prop

/-- The band is smooth in the annulus. -/
theorem contMDiff_band : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ band :=
  ((contMDiff_half true).comp contDiff_bandParam.contMDiff).prodMk contMDiff_const

/-- The middle line is continuous. -/
theorem continuous_line : Continuous line :=
  (contMDiff_half true).continuous.comp
    (contDiff_bandParam.continuous.comp (continuous_id.prodMk continuous_const))

/-- The differential of the parameters is injective. -/
theorem fderiv_bandParam_injective {q : ℝ × ℝ} (hq : q ∈ ForkGraph.rect) :
    Function.Injective (fderiv ℝ bandParam q) := by
  obtain ⟨s, t⟩ := q
  obtain ⟨-, ht : t ∈ Icc (-1 : ℝ) 1⟩ := hq
  set S := Real.sin (Real.pi * s) with hS
  set C := Real.cos (Real.pi * s) with hC
  have hl : HasFDerivAt (fun p : ℝ × ℝ => Real.pi * p.1)
      (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := hasFDerivAt_fst.const_mul _
  have hr : HasFDerivAt (fun p : ℝ × ℝ => 1 + p.2 / 8)
      ((8⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
    simp only [div_eq_inv_mul]
    exact (hasFDerivAt_snd.const_mul _).const_add 1
  have hg : HasFDerivAt (fun p : ℝ × ℝ => shape p.1) _ (s, t) :=
    hl.cos.mul (((hl.sin.pow 2).const_mul (25 / 36 : ℝ)).const_add 1)
  have hd := (((hr.mul hg).mul_const (1 / 16 : ℝ)).const_sub (1 / 2)).prodMk
    ((hr.mul (hl.sin.const_mul (5 / 3 : ℝ))).const_sub 4)
  have heq : bandParam = fun p => (1 / 2 - ((fun p : ℝ × ℝ => 1 + p.2 / 8) *
      fun p : ℝ × ℝ => shape p.1) p * (1 / 16),
      4 - ((fun p : ℝ × ℝ => 1 + p.2 / 8) *
        fun p : ℝ × ℝ => 5 / 3 * Real.sin (Real.pi * p.1)) p) := by
    funext p
    simp only [bandParam, Pi.mul_apply]
    ring_nf
  rw [heq, hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj hv
  simp [shape, ← hS, ← hC] at e₁ e₂
  have hsc : C ^ 2 = 1 - S ^ 2 := by rw [hC, hS, Real.cos_sq']
  have hπ := Real.pi_pos
  have hr0 : 0 < 1 + t / 8 := by linarith [ht.1]
  set K := 1 + 25 / 36 * S ^ 2 - 50 / 36 * S ^ 2 * C ^ 2 with hK
  have hKpos : 0 < K := by
    rw [hK, hsc]
    nlinarith [sq_nonneg S, sq_nonneg (S ^ 2)]
  have k₁ : (1 + t / 8) * (Real.pi * K) * v.1 = 0 := by
    rw [hK]
    linear_combination 16 * S * e₁ - 3 / 5 * (C * (1 + 25 / 36 * S ^ 2)) * e₂ -
      (1 + t / 8) * Real.pi * v.1 * (1 + 25 / 36 * S ^ 2) * hsc
  have hv1 : v.1 = 0 := (mul_eq_zero.1 k₁).resolve_left (by positivity)
  rw [hv1] at e₁ e₂
  refine Prod.ext hv1 ?_
  show v.2 = (0 : ℝ)
  by_contra hv2
  have hS0 : S = 0 := by simpa [hv2] using e₂
  have hC0 : C ≠ 0 := fun h => by rw [h, hS0] at hsc; norm_num at hsc
  simp [hv2, hS0, hC0] at e₁

/-- Two rays through the shape with the same slope are equal. -/
theorem sq_eq_of_cross {z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1)
    (h : z' * ((1 - z) * (1 + 25 / 36 * z) ^ 2) = z * ((1 - z') * (1 + 25 / 36 * z') ^ 2)) :
    z = z' := by
  have hb : 0 < 1 + (50 / 36 - (25 / 36) ^ 2) * (z * z') + (25 / 36) ^ 2 * (z * z') * (z + z') := by
    have := mul_nonneg hz.1 hz'.1
    have := add_nonneg hz.1 hz'.1
    positivity
  have h0 : (z' - z) * (1 + (50 / 36 - (25 / 36) ^ 2) * (z * z') +
      (25 / 36) ^ 2 * (z * z') * (z + z')) = 0 := by
    linear_combination h
  linarith [(mul_eq_zero.1 h0).resolve_right hb.ne']

/-- The band is embedded. -/
theorem injOn_bandParam : InjOn bandParam ForkGraph.rect := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ he
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
  simp only [shape] at e₁ e₂
  set S := Real.sin (Real.pi * s) with hS
  set S' := Real.sin (Real.pi * s') with hS'
  set C := Real.cos (Real.pi * s) with hC
  set C' := Real.cos (Real.pi * s') with hC'
  set r := 1 + t / 8 with hr
  set r' := 1 + t' / 8 with hr'
  have hr0 : 0 < r := by linarith [ht.1]
  have hr0' : 0 < r' := by linarith [ht'.1]
  have hπ := Real.pi_pos
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, Real.pi * u ∈ Icc (0 : ℝ) Real.pi := fun u hu =>
    ⟨mul_nonneg hπ.le hu.1, mul_le_of_le_one_right hπ.le hu.2⟩
  have hS0 : 0 ≤ S := Real.sin_nonneg_of_nonneg_of_le_pi (hmem s hs).1 (hmem s hs).2
  have hS0' : 0 ≤ S' := Real.sin_nonneg_of_nonneg_of_le_pi (hmem s' hs').1 (hmem s' hs').2
  have hsc : C ^ 2 = 1 - S ^ 2 := by rw [hC, hS, Real.cos_sq']
  have hsc' : C' ^ 2 = 1 - S' ^ 2 := by rw [hC', hS', Real.cos_sq']
  set P := 1 + 25 / 36 * S ^ 2 with hP
  set P' := 1 + 25 / 36 * S' ^ 2 with hP'
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP0' : 0 < P' := by rw [hP']; positivity
  have hu : r * (C * P) = r' * (C' * P') := by linarith
  have hσ : r * S = r' * S' := by linarith
  have hcross : C * P * S' = C' * P' * S := by
    refine mul_left_cancel₀ (mul_pos hr0 hr0').ne' ?_
    linear_combination (r' * S') * hu - (r' * (C' * P')) * hσ
  have hz : S ^ 2 = S' ^ 2 := by
    refine sq_eq_of_cross ⟨sq_nonneg _, by linarith [sq_nonneg C]⟩
      ⟨sq_nonneg _, by linarith [sq_nonneg C']⟩ ?_
    rw [← hP, ← hP', ← hsc, ← hsc']
    linear_combination (C * P * S' + C' * P' * S) * hcross
  have hSS : S = S' := by nlinarith
  have hPP : P = P' := by rw [hP, hP', hz]
  have hCC : C = C' := by
    have h2 : C ^ 2 = C' ^ 2 := by rw [hsc, hsc', hz]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact h
    · rw [h, hPP] at hu
      have : C' * (P' * (r + r')) = 0 := by linear_combination -hu
      rw [h, (mul_eq_zero.1 this).resolve_right (by positivity), neg_zero]
  have hss : s = s' := mul_left_cancel₀ hπ.ne'
    (Real.injOn_cos (hmem s hs) (hmem s' hs') hCC)
  refine Prod.ext hss ?_
  have hrr : r = r' := by
    rw [← hSS] at hσ
    rw [← hCC, ← hPP] at hu
    rcases eq_or_ne S 0 with h | h
    · have hC0 : C ≠ 0 := fun hc => by rw [h, hc] at hsc; norm_num at hsc
      exact mul_right_cancel₀ (mul_ne_zero hC0 hP0.ne') hu
    · exact mul_right_cancel₀ h hσ
  show t = t'
  linarith

/-- The square of the shape is at most `121/100`. -/
theorem shape_sq_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    (1 - z) * (1 + 25 / 36 * z) ^ 2 ≤ 121 / 100 := by
  nlinarith [sq_nonneg (z - 1 / 5), pow_nonneg h0 3]

/-- The square of the shape above the prongs is more than `36/49`. -/
theorem lt_shape_sq {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 576 / 1225) :
    (6 / 7) ^ 2 < (1 - z) * (1 + 25 / 36 * z) ^ 2 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0 h0) (show (0 : ℝ) ≤ 1 - z by linarith)]

/-- Where the band lies in the parameters. -/
theorem bandParam_mem {q : ℝ × ℝ} (hq : q ∈ ForkGraph.rect) :
    (bandParam q).2 ∈ Icc (17 / 8 : ℝ) 4 ∧ |(bandParam q).1 - 1 / 2| ≤ 99 / 1280 ∧
      (3 ≤ (bandParam q).2 → ∃ b,
        |(bandParam q).1 - 1 / 2 - prong b| < (5 - (bandParam q).2) / 64 ∧
          (b = false ↔ q.1 ≤ 1 / 2)) ∧
      ((bandParam q).2 = 4 ↔ q.1 = 0 ∨ q.1 = 1) := by
  obtain ⟨s, t⟩ := q
  obtain ⟨hs : s ∈ Icc (0 : ℝ) 1, ht : t ∈ Icc (-1 : ℝ) 1⟩ := hq
  simp only [bandParam, shape]
  set S := Real.sin (Real.pi * s) with hS
  set C := Real.cos (Real.pi * s) with hC
  set r := 1 + t / 8 with hr
  have hπ := Real.pi_pos
  have hsc : C ^ 2 = 1 - S ^ 2 := by rw [hC, hS, Real.cos_sq']
  have hS0 : 0 ≤ S := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le hs.1)
    (mul_le_of_le_one_right hπ.le hs.2)
  have hS1 : S ≤ 1 := Real.sin_le_one _
  have hr0 : 7 / 8 ≤ r := by linarith [ht.1]
  have hr1 : r ≤ 9 / 8 := by linarith [ht.2]
  have hz1 : S ^ 2 ≤ 1 := pow_le_one₀ hS0 hS1
  have hsq : (C * (1 + 25 / 36 * S ^ 2)) ^ 2 = (1 - S ^ 2) * (1 + 25 / 36 * S ^ 2) ^ 2 := by
    rw [mul_pow, hsc]
  have hG : |C * (1 + 25 / 36 * S ^ 2)| ≤ 11 / 10 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    rw [hsq]
    exact (shape_sq_le (sq_nonneg S) hz1).trans (by norm_num)
  have hu : |1 / 2 - r * (C * (1 + 25 / 36 * S ^ 2)) / 16 - 1 / 2| ≤ 99 / 1280 := by
    rw [show 1 / 2 - r * (C * (1 + 25 / 36 * S ^ 2)) / 16 - 1 / 2 =
      -(r * (C * (1 + 25 / 36 * S ^ 2)) / 16) by ring, abs_neg, abs_div, abs_mul,
      abs_of_pos (by linarith : 0 < r), abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have := mul_le_mul hr1 hG (abs_nonneg _) (by norm_num)
    linarith
  have hrS : r * S ≤ 9 / 8 := le_trans (mul_le_mul hr1 hS1 hS0 (by norm_num)) (by norm_num)
  have hrS0 : 0 ≤ r * S := mul_nonneg (by linarith) hS0
  refine ⟨⟨by linarith, by linarith⟩, hu, fun h3 => ?_, ⟨fun h => ?_, ?_⟩⟩
  · have h35 : r * S ≤ 3 / 5 := by linarith
    have hS2 : S ≤ 24 / 35 := by
      linarith [mul_le_mul_of_nonneg_right hr0 hS0]
    have hz : S ^ 2 ≤ 576 / 1225 := (pow_le_pow_left₀ hS0 hS2 2).trans (by norm_num)
    have hlow : 6 / 7 < |C * (1 + 25 / 36 * S ^ 2)| := by
      refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
      rw [sq_abs, hsq]
      exact lt_shape_sq (sq_nonneg S) hz
    have h₁ : r * |C * (1 + 25 / 36 * S ^ 2)| ≤ 99 / 80 :=
      (mul_le_mul hr1 hG (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h₂ : 3 / 4 < r * |C * (1 + 25 / 36 * S ^ 2)| := by
      have := mul_lt_mul' hr0 hlow (by norm_num) (by linarith : 0 < r)
      linarith
    have hP : 0 ≤ 1 + 25 / 36 * S ^ 2 := by positivity
    rcases le_or_gt s (1 / 2) with hh | hh
    · have hC0 : 0 ≤ C := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [mul_nonneg hπ.le hs.1], by linarith [mul_le_mul_of_nonneg_left hh hπ.le]⟩
      rw [abs_of_nonneg (mul_nonneg hC0 hP)] at h₁ h₂
      refine ⟨false, ?_, iff_of_true rfl hh⟩
      rw [abs_lt]
      simp only [prong, sign, Bool.false_eq_true, if_false]
      constructor <;> linarith
    · have hC0 : C ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by linarith [mul_lt_mul_of_pos_left hh hπ])
        (by linarith [mul_le_of_le_one_right hπ.le hs.2])
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC0 hP)] at h₁ h₂
      refine ⟨true, ?_, iff_of_false (by simp) (not_le.2 hh)⟩
      rw [abs_lt]
      simp only [prong, sign, if_true]
      constructor <;> linarith
  · by_contra hne
    rw [not_or] at hne
    have hpos : 0 < S := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hπ (lt_of_le_of_ne hs.1 (Ne.symm hne.1)))
      (mul_lt_of_lt_one_right hπ (lt_of_le_of_ne hs.2 hne.2))
    linarith [mul_pos (show 0 < r by linarith) hpos]
  · rintro (h | h) <;> simp [hS, show s = _ from h]

/-- The neighbourhood of the graph cut off at the tips lies below the radial parameter `4`. -/
theorem norm_le_of_mem_pointSurface {x : region} (hx : x ∈ graph.pointSurface) :
    ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ radius 4 := by
  have key : ∀ b (q : ℝ × ℝ), q.2 ≤ 4 → ‖(half b q).1‖ ≤ radius 4 := fun b q hq => by
    show ‖halfPlane b q‖ ≤ _
    rw [norm_halfPlane]
    exact radius_strictMono.monotone hq
  rcases hx with h | h
  · obtain ⟨v, hv, y, hy, rfl⟩ := mem_iUnion₂.1 h
    refine key true _ ?_
    obtain ⟨-, ⟨rfl, h1⟩ | ⟨rfl, h1, -⟩ | ⟨b, rfl, -⟩⟩ := paramDisc_mem hy
    · linarith [h1.2]
    · linarith [h1.2]
    · refine absurd ?_ hv
      cases b <;> simp only [StripGraph.halfEdges, graph, ends] <;> decide
  · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
    rcases eq_or_ne e 0 with rfl | he
    · exact key false q (by linarith [hq.2.2])
    · rw [show graph.strip e q = half true (param e q) from strip_eq he q]
      refine key true _ ?_
      rcases (param_mem he hq).2 with ⟨-, h₁, -⟩ | ⟨b, -, h₁, -⟩ <;> linarith [hq.1.2]

/-- The trapezoid lies in the cut off neighbourhood. -/
theorem crotch_subset {τ σ : ℝ} (hσ : σ ∈ Icc (2 : ℝ) 3) (h : σ + 16 * |τ - 1 / 2| ≤ 5) :
    half true (τ, σ) ∈ graph.pointSurface := by
  refine Or.inl (mem_iUnion₂.2 ⟨1, ?_, !₂[τ, σ],
    ⟨⟨by simpa using hσ.1, by simpa using hσ.2⟩, ?_⟩, by simp⟩)
  · simp only [StripGraph.halfEdges, graph, ends]; decide
  · simpa using h

/-- The prongs lie in the cut off neighbourhood. -/
theorem prong_subset {τ σ : ℝ} {b : Bool} (hσ : σ ∈ Icc (3 : ℝ) 4)
    (h : |τ - 1 / 2 - prong b| ≤ (5 - σ) / 64) : half true (τ, σ) ∈ graph.pointSurface := by
  refine Or.inr (mem_iUnion.2 ⟨if b then 3 else 2, ?_⟩)
  have hd : 0 < 5 - σ := by linarith [hσ.2]
  have hq : (σ - 3, 64 * (τ - 1 / 2 - prong b) / (5 - σ)) ∈ ForkGraph.rect := by
    refine ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
    rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_of_pos hd, div_le_one hd]
    norm_num
    linarith
  refine ⟨_, hq, ?_⟩
  have hn : (if b then 3 else 2 : Fin 4) ≠ 0 := by cases b <;> decide
  rw [show graph.strip (if b then 3 else 2) = strip (if b then 3 else 2) from rfl, strip_eq hn]
  congr 1
  have key : prongParam b (σ - 3, 64 * (τ - 1 / 2 - prong b) / (5 - σ)) = (τ, σ) := by
    refine Prod.ext ?_ ?_
    · simp only [prongParam, radialParam]; field_simp; ring
    · simp [prongParam, radialParam]
  cases b <;> exact key

/-- The parameters of the band below its ends have an open neighbourhood in the graph. -/
def openSet : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo (2 : ℝ) 3 ∧ p.2 + 16 * |p.1 - 1 / 2| < 5} ∪
    ⋃ b, {p | p.2 ∈ Ioo (2 : ℝ) 4 ∧ |p.1 - 1 / 2 - prong b| < (5 - p.2) / 64}

/-- That set is open. -/
theorem isOpen_openSet : IsOpen openSet :=
  ((isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (f := fun p : ℝ × ℝ => p.2 + 16 * |p.1 - 1 / 2|) (g := fun _ => 5)
      (by fun_prop) continuous_const)).union
    (isOpen_iUnion fun b => (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - 1 / 2 - prong b|) (g := fun p => (5 - p.2) / 64)
        (by fun_prop) (by fun_prop)))

/-- It lies in the graph. -/
theorem half_mem_of_mem_openSet {p : ℝ × ℝ} (hp : p ∈ openSet) :
    half true p ∈ graph.pointSurface := by
  obtain ⟨τ, σ⟩ := p
  rcases hp with ⟨h1, h2⟩ | h
  · exact crotch_subset ⟨h1.1.le, h1.2.le⟩ (le_of_lt h2)
  · obtain ⟨b, h1, h2⟩ := mem_iUnion.1 h
    rcases le_total σ 3 with h3 | h3
    · refine crotch_subset ⟨h1.1.le, h3⟩ ?_
      have := abs_lt.1 (show |τ - 1 / 2 - prong b| < (5 - σ) / 64 from h2)
      have hσ : (2 : ℝ) < σ := h1.1
      suffices |τ - 1 / 2| ≤ 1 / 16 + (5 - σ) / 64 by linarith
      rw [abs_le]
      cases b <;> simp [prong, sign] at this <;> constructor <;> linarith
    · exact prong_subset ⟨h3, h1.2.le⟩ (le_of_lt h2)

/-- A half ring is an open map of the plane of parameters. -/
theorem isOpenMap_halfPlane (b : Bool) : IsOpenMap (halfPlane b) := by
  refine IsOpenMap.of_nhds_le fun q => ?_
  have hf : HasStrictFDerivAt (halfPlane b) (fderiv ℝ (halfPlane b) q) q :=
    ((contMDiff_halfPlane b).contDiff.contDiffAt).hasStrictFDerivAt (by simp)
  refine (hf.map_nhds_eq_of_surj ?_).ge
  refine LinearMap.range_eq_top.2 ?_
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (halfPlane b) q).toLinearMap) (by simp)).1 (fderiv_halfPlane_injective b q)

/-- The band below its ends is interior to the cut off neighbourhood. -/
theorem half_mem_interior {p : ℝ × ℝ} (hp : p ∈ openSet) :
    half true p ∈ interior graph.pointSurface := by
  refine interior_maximal (s := graph.pointSurface)
    (t := Subtype.val ⁻¹' (halfPlane true '' openSet)) ?_
    ((isOpenMap_halfPlane true _ isOpen_openSet).preimage continuous_subtype_val) ⟨p, hp, rfl⟩
  rintro x ⟨p', hp', he⟩
  rw [show x = half true p' from Subtype.ext he.symm]
  exact half_mem_of_mem_openSet hp'

/-- The band meets the boundary in its two ends. -/
theorem band_mem {q : ℝ × ℝ} (hq : q ∈ ForkGraph.rect) :
    band q ∈ graph.pointSurface ×ˢ Icc (-1 : ℝ) 1 ∧
      (band q ∈ regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) ↔
        q.1 = 0 ∨ q.1 = 1) := by
  obtain ⟨hσ, hu, hb, hend⟩ := bandParam_mem hq
  have hopen : (bandParam q).2 < 4 → bandParam q ∈ openSet := fun h4 => by
    rcases lt_or_ge (bandParam q).2 3 with h3 | h3
    · exact Or.inl ⟨⟨by linarith [hσ.1], h3⟩, by linarith⟩
    · obtain ⟨b, hb, -⟩ := hb h3
      exact Or.inr (mem_iUnion.2 ⟨b, ⟨by linarith, h4⟩, hb⟩)
  have hmem : (half true (bandParam q) : region) ∈ graph.pointSurface := by
    rcases hσ.2.eq_or_lt with h4 | h4
    · obtain ⟨b, hb, -⟩ := hb (by rw [h4]; norm_num)
      exact prong_subset (τ := (bandParam q).1) (σ := (bandParam q).2)
        ⟨by rw [h4]; norm_num, h4.le⟩ hb.le
    · exact half_mem_of_mem_openSet (hopen h4)
  have hmem' : band q ∈ graph.pointSurface ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hmem, by constructor <;> norm_num [band]⟩
  refine ⟨hmem', ?_⟩
  have hnb : ∀ x, x ∉ ((𝓡 2).prod 𝓘(ℝ, ℝ)).boundary (region × ℝ) := fun x => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact not_false
  rw [← hend]
  constructor
  · rintro (h | h)
    · refine hσ.2.eq_or_lt.resolve_right fun h4 => h.2 ?_
      rw [interior_prod_eq, interior_Icc]
      exact ⟨half_mem_interior (hopen h4), by constructor <;> norm_num [band]⟩
    · exact absurd h.2 (hnb _)
  · intro h4
    refine Or.inl ⟨subset_closure hmem', fun hi => ?_⟩
    rw [interior_prod_eq] at hi
    have hc : Continuous fun ε : ℝ => half true ((bandParam q).1, 4 + ε) :=
      (contMDiff_half true).continuous.comp (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((isOpen_interior.preimage hc).mem_nhds (x := (0 : ℝ)) (by
        show half true ((bandParam q).1, 4 + 0) ∈ interior graph.pointSurface
        rw [add_zero, ← h4]
        exact hi.1))
    have hin := interior_subset (s := graph.pointSurface)
      (hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos] <;> linarith))
    have := norm_le_of_mem_pointSurface hin
    change ‖halfPlane true ((bandParam q).1, 4 + ε / 2)‖ ≤ _ at this
    rw [norm_halfPlane] at this
    linarith [radius_strictMono.le_iff_le.1 this]

/-- The parameters of the band are strictly inside those of the half ring. -/
theorem bandParam_unit {q : ℝ × ℝ} (hq : q ∈ ForkGraph.rect) :
    (bandParam q).1 ∈ Icc (0 : ℝ) 1 := by
  have := abs_le.1 (bandParam_mem hq).2.1
  constructor <;> linarith

/-- The band runs from the first point against its direction to the second along it. -/
theorem band_ends (t : ℝ) : band (0, t) = points 0 (-t) ∧ band (1, t) = points 1 t := by
  refine ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩
  · show half true (bandParam (0, t)) = radial (prong false) 64 2 3 (1, -t / 2)
    rw [radial]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [bandParam, shape, radialParam, prong, sign] <;> ring
  · show half true (bandParam (1, t)) = radial (prong true) 64 2 3 (1, t / 2)
    rw [radial]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [bandParam, shape, radialParam, prong, sign] <;> ring

/-- The band and no circle parametrise a relative framed link with the two points. -/
theorem isRelLinkParam_band :
    IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) points
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => band) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, fun _ => contMDiff_band.contMDiffOn, fun _ q hq => ?_,
    fun j j' q hq q' hq' h => ?_, fun i => i.elim0, fun _ q hq => band_mem hq,
    fun _ => ⟨0, 1, fun t _ => ⟨?_, ?_⟩⟩, fun i => ⟨0, ?_⟩⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ForkGraph.rect q :=
      ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) band q :=
      (contMDiff_band q).mdifferentiableAt (by simp)
    have hπ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) 1
        fun x : region × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    rw [mfderivWithin_eq_mfderiv hu hd]
    refine Function.Injective.of_comp (f := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2)
      (fun x : region × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2))) (band q)) ?_
    rw [← ContinuousLinearMap.coe_comp,
      ← mfderiv_comp q ((hπ (band q)).mdifferentiableAt one_ne_zero) hd]
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (halfPlane true ∘ bandParam) q)
    rw [mfderiv_eq_fderiv, fderiv_comp q
      ((contMDiff_halfPlane true).contDiff.differentiable (by simp) _)
      (contDiff_bandParam.differentiable (by simp) q)]
    exact (fderiv_halfPlane_injective true _).comp (fderiv_bandParam_injective hq)
  · refine ⟨Subsingleton.elim j j', injOn_bandParam hq hq' ?_⟩
    exact (half_eq_half (bandParam_unit hq) (bandParam_unit hq') (congrArg Prod.fst h)).1
  · exact (band_ends t).1
  · exact (band_ends t).2
  · fin_cases i
    · exact Or.inl (by simpa using (band_ends 0).1)
    · exact Or.inr (by simpa using (band_ends 0).2)

/-- The band leaves the boundary transversally: at its ends it runs towards the centre. -/
theorem isTransverseToBoundary_band :
    IsTransverseToBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      fun _ : Fin 1 => band := by
  refine .of_hasDerivWithinAt (fun _ => contMDiff_band.contMDiffOn) fun _ s hs t ht => ?_
  have hs' : s = 0 ∨ s = 1 := hs
  have hsin : Real.sin (Real.pi * s) = 0 := by rcases hs' with rfl | rfl <;> simp
  have hcos : Real.cos (Real.pi * s) = 1 - 2 * s := by
    rcases hs' with rfl | rfl
    · simp
    · simp; norm_num
  have hq : (s, t) ∈ ForkGraph.rect := ⟨by rcases hs' with rfl | rfl <;> simp, ht⟩
  obtain ⟨-, -, hb, hend⟩ := bandParam_mem hq
  have h4 : (bandParam (s, t)).2 = 4 := hend.2 hs'
  obtain ⟨b, hb, -⟩ := hb (by rw [h4]; norm_num)
  -- the function is the negative square of the distance from the centre
  let f : region × ℝ → ℝ := fun x => -‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2
  have hf : ∀ q, f (band q) = -radius (bandParam q).2 ^ 2 := fun q => by
    show -‖halfPlane true (bandParam q)‖ ^ 2 = _
    rw [norm_halfPlane]
  have hend' : ∀ r ∈ Icc (-1 : ℝ) 1, f (band (s, r)) = -radius 4 ^ 2 := fun r hr => by
    rw [hf, (bandParam_mem (q := (s, r)) ⟨hq.1, hr⟩).2.2.2.2 hs']
  have hfs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
    (contDiff_norm_sq ℝ).neg.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_fst)
  have hd : HasDerivAt (fun u => f (band (u, t)))
      (2 * radius 4 * (2 / Real.pi * (1 / (1 + 4 ^ 2))) * ((1 + t / 8) * (5 / 3 * Real.pi)) *
        (1 - 2 * s)) s := by
    have h1 : HasDerivAt (fun u => 4 - (1 + t / 8) * (5 / 3 * Real.sin (Real.pi * u)))
        (-((1 + t / 8) * (5 / 3 * (Real.cos (Real.pi * s) * Real.pi)))) s := by
      have h2 : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      exact ((h2.sin.const_mul (5 / 3)).const_mul (1 + t / 8)).const_sub 4
    have h2 : HasDerivAt radius (2 / Real.pi * (1 / (1 + 4 ^ 2)))
        (4 - (1 + t / 8) * (5 / 3 * Real.sin (Real.pi * s))) := by
      rw [hsin, mul_zero, mul_zero, sub_zero]
      exact ((Real.hasDerivAt_arctan 4).const_mul (2 / Real.pi)).const_add 2
    have h3 := ((h2.comp s h1).pow 2).neg
    have h4 : (fun u => f (band (u, t))) =
        -(radius ∘ fun u => 4 - (1 + t / 8) * (5 / 3 * Real.sin (Real.pi * u))) ^ 2 :=
      funext fun u => hf (u, t)
    rw [h4]
    refine h3.congr_deriv ?_
    simp only [Function.comp_apply, hsin, hcos]
    ring_nf
  refine ⟨f, _, ?_, hfs.mdifferentiableAt (by simp),
    fun r hr => (hend' r hr).trans (hend' t ht).symm, hd.hasDerivWithinAt, ?_⟩
  · have h1 : 0 < radius 4 := zero_lt_one.trans (radius_mem_Ioo _).1
    have h2 : 0 < 1 + t / 8 := by linarith [ht.1]
    have h3 : (1 - 2 * s) * (1 - 2 * s) = 1 := by rcases hs' with rfl | rfl <;> norm_num
    rw [mul_comm, mul_assoc, h3]
    have := Real.pi_pos
    positivity
  · have hU : IsOpen {p : ℝ × ℝ | 3 < p.2 ∧ |p.1 - 1 / 2 - prong b| < (5 - p.2) / 64} :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - 1 / 2 - prong b|) (g := fun p => (5 - p.2) / 64)
          (by fun_prop) (by fun_prop))
    have h1 := (continuous_subtype_val.comp continuous_fst).continuousAt (x := band (s, t))
      ((isOpenMap_halfPlane true).image_mem_nhds (hU.mem_nhds ⟨by rw [h4]; norm_num, hb⟩))
    have h2 := continuous_snd.continuousAt (x := band (s, t))
      (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (zero_lt_one (α := ℝ)))
    filter_upwards [h1, h2] with x hx hx2 hlt
    obtain ⟨p, ⟨hp3, hp⟩, hpx⟩ := hx
    have hx1 : x.1 = half true p := Subtype.ext hpx.symm
    have hp4 : p.2 < 4 := by
      have hfx : f x = -radius p.2 ^ 2 := by
        rw [← norm_halfPlane true]
        exact congrArg (fun y => -‖y‖ ^ 2) hpx.symm
      rw [hend' t ht, hfx, neg_lt_neg_iff] at hlt
      exact radius_strictMono.lt_iff_lt.1
        (lt_of_pow_lt_pow_left₀ 2 (zero_lt_one.trans (radius_mem_Ioo _).1).le hlt)
    have hint : x ∈ interior (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) := by
      rw [interior_prod_eq, interior_Icc]
      exact ⟨hx1 ▸ half_mem_interior (Or.inr (mem_iUnion.2 ⟨b, ⟨by linarith, hp4⟩, hp⟩)), hx2⟩
    rintro (h | h)
    · exact h.2 hint
    · exact (ModelWithCorners.Boundaryless.boundary_eq_empty.subset h.2).elim

/-- The band is a relative framing of its middle line at height zero. -/
theorem isRelFramingOf_band :
    IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graph.pointSurface ×ˢ Icc (-1 : ℝ) 1) points
      (band '' ForkGraph.rect) ((line '' Icc 0 1) ×ˢ {0}) := by
  have hset : band '' ForkGraph.rect =
      bandSet (fun i : Fin 0 => i.elim0) ∪ arcSet (fun _ : Fin 1 => band) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact Or.inr ⟨0, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    · rintro (⟨i, -⟩ | ⟨_, s, t, h0', h1, ht, rfl⟩)
      · exact i.elim0
      · exact ⟨(s, t), ⟨⟨h0', h1⟩, abs_le.1 ht⟩, rfl⟩
  refine ⟨⟨0, 1, _, _, isRelLinkParam_band.isRelBandSystem isTransverseToBoundary_band, hset⟩,
    0, 1, _, _, isRelLinkParam_band, hset, ?_⟩
  ext ⟨p, h⟩
  simp only [mem_prod, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, rfl⟩
    exact Or.inr ⟨0, s, hs.1, hs.2, rfl⟩
  · rintro (⟨i, -⟩ | ⟨-, s, hs0, hs1, he⟩)
    · exact i.elim0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, rfl⟩

end FurtherTheory.ForkBand

end
