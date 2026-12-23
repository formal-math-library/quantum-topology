/-
The partition function of the two-tetrahedron complement of the trefoil.
-/
import Canon.Lemmas.FurtherNotions.TrefoilComplement.FresnelLimit
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure

/-!
# The balanced limit of the complement of the trefoil

Two positive tetrahedra with the side `i` of one glued to the side `3 - i` of the other have a
partition function that is a double integral of two weights with the kernel `exp (-2πi(u - v)²)`.
By Parseval's formula it is a line integral of two quantum dilogarithms.  When both edges tend to
be balanced the dilogarithms cancel by the inversion formula and leave a Fresnel integral: the limit
is `exp (-πi/6) / √3` for every `ℏ > 0`.

## Main results

* `FurtherNotions.TrefoilComplement.partitionFunction_eq`
* `FurtherNotions.TrefoilComplement.tendsto_partitionFunction`
-/

noncomputable section

open MeasureTheory Complex Filter StateIntegral QuantisationTheory.FiveTwo QuantumTeichmuller
open scoped Real Topology

namespace FurtherNotions.TrefoilComplement

/-- The product of the Fourier transforms of two weights, at opposite frequencies, and of a Fresnel
kernel, up to a constant. -/
def trefoilKernel (b : ℂ) (a c a' c' : ℝ) (z : ℂ) : ℂ :=
  exp (5 * π * I * z ^ 2 / 2 + 2 * π * halfWidth b * ((1 - a - c) - (1 - a' - c') : ℝ) * z) /
    (faddeevPhiC b (z + halfWidth b * (c - 1 : ℝ) * I) *
      faddeevPhiC b (-z + halfWidth b * (c' - 1 : ℝ) * I))

variable {b : ℂ} {a c a' c' : ℝ}

/-- Reflecting the variable exchanges the two weights. -/
theorem trefoilKernel_neg (z : ℂ) :
    trefoilKernel b a c a' c' (-z) = trefoilKernel b a' c' a c z := by
  rw [trefoilKernel, trefoilKernel, neg_neg, mul_comm (faddeevPhiC b _)]
  congr 2
  push_cast
  ring

/-- The arguments of the dilogarithms lie in a closed substrip. -/
theorem abs_im_trefoilKernel_le (hb : IsParameter b) {m : ℝ} (hc : c ∈ Set.Icc m 1)
    (hc' : c' ∈ Set.Icc m 1) {z : ℂ} (hz : z ∈ upperHalfStrip (halfWidth b * m / 2)) :
    |(z + halfWidth b * (c - 1 : ℝ) * I).im| ≤ halfWidth b * (1 - m / 2) ∧
      |(-z + halfWidth b * (c' - 1 : ℝ) * I).im| ≤ halfWidth b * (1 - m / 2) := by
  have h0 := hb.halfWidth_pos
  obtain ⟨-, hy, hy'⟩ := hz
  obtain ⟨hc, hc1⟩ := hc
  obtain ⟨hc', hc1'⟩ := hc'
  simp only [add_im, neg_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The kernel is holomorphic on a half strip. -/
theorem differentiableAt_trefoilKernel (hb : IsParameter b) {m : ℝ} (hm : 0 < m)
    (hc : c ∈ Set.Icc m 1) (hc' : c' ∈ Set.Icc m 1) {z : ℂ}
    (hz : z ∈ upperHalfStrip (halfWidth b * m / 2)) :
    DifferentiableAt ℂ (trefoilKernel b a c a' c') z := by
  have hY : halfWidth b * (1 - m / 2) < halfWidth b := by nlinarith [hb.halfWidth_pos]
  obtain ⟨h1, h2⟩ := abs_im_trefoilKernel_le hb hc hc' hz
  have h1 := h1.trans_lt hY
  have h2 := h2.trans_lt hY
  unfold trefoilKernel
  refine DifferentiableAt.div (by fun_prop) (DifferentiableAt.mul ?_ ?_)
    (mul_ne_zero (hb.faddeevPhiC_ne_zero h1) (hb.faddeevPhiC_ne_zero h2))
  · exact DifferentiableAt.comp (g := faddeevPhiC b) z (hb.differentiableAt_faddeevPhiC h1)
      (by fun_prop)
  · exact DifferentiableAt.comp (g := faddeevPhiC b) z (hb.differentiableAt_faddeevPhiC h2)
      (by fun_prop)

/-- The kernel decays on a half strip, with a bound uniform in the angles on its upper edge. -/
theorem exists_norm_trefoilKernel_le (hb : IsParameter b) {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ a c a' c' : ℝ, c ∈ Set.Icc m 1 → c' ∈ Set.Icc m 1 →
      ∀ z ∈ upperHalfStrip (halfWidth b * m / 2), ‖trefoilKernel b a c a' c' z‖ ≤
        C * Real.exp (-((3 * π * z.im + 2 * π * halfWidth b * (a + (1 - a' - c'))) * z.re)) := by
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC (Y := halfWidth b * (1 - m / 2))
    (by nlinarith [hb.halfWidth_pos])
  refine ⟨K * K, by positivity, fun a c a' c' hc hc' z hz => ?_⟩
  obtain ⟨h1, h2⟩ := abs_im_trefoilKernel_le hb hc hc' hz
  have b1 := (hK _ h1).2
  have b2 := (hK _ h2).2
  simp only [add_re, add_im, neg_re, neg_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_one, mul_zero, zero_mul, add_zero, sub_zero, max_eq_left hz.1,
    max_eq_right (neg_nonpos.2 hz.1), Real.exp_zero] at b1 b2
  rw [trefoilKernel, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (norm_nonneg _) (by positivity))
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [show ∀ p q k : ℝ, p * (k * q * k) = k * k * (p * q) from fun p q k => by ring,
    ← Real.exp_add]
  congr 2
  have e : (5 * π * I * z ^ 2 / 2 +
      2 * π * halfWidth b * ((1 - a - c) - (1 - a' - c') : ℝ) * z).re =
      -(5 * π * (z.re * z.im)) + 2 * π * halfWidth b * ((1 - a - c) - (1 - a' - c')) * z.re := by
    rw [show 5 * π * I * z ^ 2 / 2 + 2 * π * halfWidth b * ((1 - a - c) - (1 - a' - c') : ℝ) * z =
      ((5 * π / 2 : ℝ) : ℂ) * (I * z ^ 2) +
        ((2 * π * halfWidth b * ((1 - a - c) - (1 - a' - c')) : ℝ) : ℂ) * z by push_cast; ring,
      add_re, re_ofReal_mul, re_ofReal_mul]
    simp [pow_two]
    ring
  rw [e]
  ring

/-- The angles of a tetrahedron at two edges of a side, in units of `π`. -/
def IsAnglePair (a c : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧ a + c < 1

/-- The kernel is integrable over the right half line. -/
theorem integrableOn_trefoilKernel (hb : IsParameter b) (h : IsAnglePair a c)
    (h' : IsAnglePair a' c') :
    IntegrableOn (fun x : ℝ => trefoilKernel b a c a' c' x) (Set.Ioi 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have h0 := hb.halfWidth_pos
  set m := min c c'
  have hm : 0 < m := lt_min h2 h2'
  have hc : c ∈ Set.Icc m 1 := ⟨min_le_left _ _, by linarith⟩
  have hc' : c' ∈ Set.Icc m 1 := ⟨min_le_right _ _, by linarith⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_trefoilKernel_le hb hm
  have := integrableOn_upperHalfStrip (δ := halfWidth b * m / 2) (C := C) (y := 0)
    (a := 2 * π * halfWidth b * (a + (1 - a' - c')))
    (mul_pos (mul_pos Real.two_pi_pos h0) (by linarith))
    (fun z hz => differentiableAt_trefoilKernel (a := a) (a' := a') hb hm hc hc' hz)
    (fun z hz => (hC a c a' c' hc hc' z hz).trans ?_) ⟨le_rfl, by positivity⟩
  · simpa using this
  · gcongr
    rw [neg_mul]
    gcongr
    · exact hz.1
    · linarith [mul_nonneg (by positivity : 0 ≤ 3 * π) hz.2.1]

/-- The kernel is integrable over the line, and its integral is the sum of those over the right half
line of the kernels of the two orders of the weights. -/
theorem integral_trefoilKernel (hb : IsParameter b) (h : IsAnglePair a c)
    (h' : IsAnglePair a' c') :
    Integrable (fun x : ℝ => trefoilKernel b a c a' c' x) ∧
      ∫ x : ℝ, trefoilKernel b a c a' c' x = (∫ x in Set.Ioi (0 : ℝ), trefoilKernel b a' c' a c x) +
        ∫ x in Set.Ioi (0 : ℝ), trefoilKernel b a c a' c' x := by
  have hr := integrableOn_trefoilKernel hb h h'
  have hl : IntegrableOn (fun x : ℝ => trefoilKernel b a c a' c' x) (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio,
      ← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, trefoilKernel_neg] using integrableOn_trefoilKernel hb h' h
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hl.union hr
  · rw [← intervalIntegral.integral_Iic_add_Ioi hl hr]
    congr 1
    have := integral_comp_neg_Ioi 0 fun x : ℝ => trefoilKernel b a c a' c' x
    rw [neg_zero] at this
    rw [← this]
    simp only [ofReal_neg, trefoilKernel_neg]

/-- The weight in the variable of its dilogarithm, without its constant, is integrable. -/
theorem integrable_exp_div_dilogAt (hb : IsParameter b) (h : IsAnglePair a c) :
    Integrable fun r : ℝ => exp (2 * π * halfWidth b * c * r) / dilogAt b r (a - 1) := by
  obtain ⟨ha, hc, hac⟩ := h
  obtain ⟨K, -, hK⟩ := exists_norm_exp_div_dilogAt_le hb ha hc hac
  have ha1 : |a - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hm : 0 < 2 * π * halfWidth b * min c (1 - a - c) :=
    mul_pos (mul_pos Real.two_pi_pos hb.halfWidth_pos) (lt_min hc (by linarith))
  refine ((integrable_exp_neg_mul_abs hm).const_mul K).mono' ?_ (.of_forall hK)
  refine (continuous_iff_continuousAt.2 fun r => ContinuousAt.div (by fun_prop) ?_
    (hb.dilogAt_ne_zero ha1)).aestronglyMeasurable
  exact ContinuousAt.comp (g := faddeevPhiC b)
    (hb.differentiableAt_faddeevPhiC (hb.abs_im_lt ha1)).continuousAt (by fun_prop)

/-- The double integral of two weights with the kernel `exp (-2πi(u - v)²)` is a line integral of
two dilogarithms. -/
theorem integral_mul_positiveWeight (hb : IsParameter b) (h : IsAnglePair a c)
    (h' : IsAnglePair a' c') :
    (I * (2 : ℝ)) ^ (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, positiveWeight b a c p.1 (p.2 - p.1) *
        positiveWeight b a' c' p.2 (p.1 - p.2) ∂(volume.prod volume) =
      exp ((weightPhase (2 * halfWidth b) a c + fourierPhase b a c +
          (weightPhase (2 * halfWidth b) a' c' + fourierPhase b a' c') : ℝ) * I) *
        ∫ x : ℝ, trefoilKernel b a c a' c' x := by
  set F : ℝ → ℂ := fun ν => exp (π * I * ν ^ 2 + 2 * π * halfWidth b * ν * (1 - a - c) +
    fourierPhase b a c * I) / dilogAt b ν (c - 1) with hF
  set G : ℝ → ℂ := fun ν => exp (π * I * ν ^ 2 - 2 * π * halfWidth b * ν * (1 - a' - c') +
    fourierPhase b a' c' * I) / dilogAt b (-ν) (c' - 1) with hG
  have hFG : ∀ ν : ℝ, F ν * G ν * exp (π * I * ν ^ 2 / (2 : ℝ)) =
      exp ((fourierPhase b a c + fourierPhase b a' c' : ℝ) * I) * trefoilKernel b a c a' c' ν := by
    intro ν
    simp only [hF, hG, trefoilKernel, dilogAt]
    rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc', ← exp_add, ← exp_add, ← exp_add]
    congr 2
    · push_cast
      ring
    · push_cast
      ring_nf
  have hi := (integral_trefoilKernel hb h h').1
  have key := integral_mul_exp_fresnel two_pos (integrable_exp_div_dilogAt hb h)
    (integrable_exp_div_dilogAt hb h') (F := F) (G := G) (fun ν => ?_) (fun ν => ?_) ?_
  · rw [integral_congr_ae (.of_forall hFG), integral_const_mul] at key
    have hw : ∀ p : ℝ × ℝ, positiveWeight b a c p.1 (p.2 - p.1) *
        positiveWeight b a' c' p.2 (p.1 - p.2) =
        exp ((weightPhase (2 * halfWidth b) a c + weightPhase (2 * halfWidth b) a' c' : ℝ) * I) *
          (exp (2 * π * halfWidth b * c * p.1) / dilogAt b p.1 (a - 1) *
            (exp (2 * π * halfWidth b * c' * p.2) / dilogAt b p.2 (a' - 1)) *
              exp (-(π * I * (2 : ℝ) * (p.1 - p.2) ^ 2))) := fun p => by
      rw [positiveWeight, positiveWeight, div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
        mul_div_assoc', ← exp_add, ← exp_add, ← exp_add, ← exp_add]
      congr 2
      push_cast
      ring
    rw [integral_congr_ae (.of_forall hw), integral_const_mul, mul_left_comm, ← key, ← mul_assoc,
      ← exp_add]
    congr 2
    push_cast
    ring
  · simp only [hF]
    rw [← integral_exp_mul_exp_div_dilogAt hb h.1 h.2.1 h.2.2]
    simp only [mul_div_assoc]
  · have := integral_exp_mul_exp_div_dilogAt hb h'.1 h'.2.1 h'.2.2 (-ν)
    simp only [mul_div_assoc] at this
    refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) (this.trans ?_)
    · simp only
      congr 2
      push_cast
      ring
    · simp only [hG]
      congr 2
      push_cast
      ring
  · refine ((hi.const_mul (exp ((fourierPhase b a c + fourierPhase b a' c' : ℝ) * I))).bdd_mul
      (f := fun ν : ℝ => exp (-(π * I * ν ^ 2 / (2 : ℝ)))) (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ν => ?_)).congr
        (.of_forall fun ν => ?_)
    · rw [show -(π * I * (ν : ℂ) ^ 2 / (2 : ℝ)) = ((-(π * ν ^ 2 / 2) : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I]
    · simp only
      rw [← hFG, mul_comm, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

section Limit

variable {ι : Type*} {l : Filter ι} {α γ α' γ' : ι → ℝ}

/-- If one angle tends to `π` the other one tends to `0`. -/
theorem IsAnglePair.tendsto_zero (h : ∀ i, IsAnglePair (α i) (γ i)) (hγ : Tendsto γ l (𝓝 1)) :
    Tendsto α l (𝓝 0) :=
  squeeze_zero (fun i => (h i).1.le) (fun i => by linarith [(h i).2.2] : ∀ i, α i ≤ 1 - γ i)
    (by simpa using hγ.const_sub 1)

/-- In the balanced limit the two dilogarithms of the kernel cancel up to a Gaussian. -/
theorem tendsto_trefoilKernel (hb : IsParameter b) (hα : Tendsto α l (𝓝 0))
    (hγ : Tendsto γ l (𝓝 1)) (hα' : Tendsto α' l (𝓝 0)) (hγ' : Tendsto γ' l (𝓝 1)) {z : ℂ}
    (hz : |z.im| < halfWidth b) :
    Tendsto (fun i => trefoilKernel b (α i) (γ i) (α' i) (γ' i) z) l
      (𝓝 (exp (-(I * originPhase b)) * exp (π * I * (3 / 2 : ℝ) * z ^ 2))) := by
  have hΦ : ∀ {w : ι → ℂ} {w₀ : ℂ}, Tendsto w l (𝓝 w₀) → |w₀.im| < halfWidth b →
      Tendsto (fun i => faddeevPhiC b (w i)) l (𝓝 (faddeevPhiC b w₀)) := fun hw h =>
    (hb.differentiableAt_faddeevPhiC h).continuousAt.tendsto.comp hw
  have harg : ∀ {θ : ι → ℝ} (w : ℂ), Tendsto θ l (𝓝 1) →
      Tendsto (fun i => w + halfWidth b * (θ i - 1 : ℝ) * I) l (𝓝 w) := fun {θ} w hθ => by
    have h1 : Tendsto (fun i => ((θ i - 1 : ℝ) : ℂ)) l (𝓝 0) := by
      have := (continuous_ofReal.tendsto (1 - 1)).comp (hθ.sub_const 1)
      simpa [Function.comp_def] using this
    simpa using ((h1.const_mul (halfWidth b : ℂ)).mul_const I).const_add w
  have hnum : Tendsto (fun i => exp (5 * π * I * z ^ 2 / 2 +
      2 * π * halfWidth b * ((1 - α i - γ i) - (1 - α' i - γ' i) : ℝ) * z)) l
      (𝓝 (exp (5 * π * I * z ^ 2 / 2))) := by
    have h1 : Tendsto (fun i => (((1 - α i - γ i) - (1 - α' i - γ' i) : ℝ) : ℂ)) l (𝓝 0) := by
      have := (continuous_ofReal.tendsto _).comp
        (((hα.const_sub 1).sub hγ).sub ((hα'.const_sub 1).sub hγ'))
      simpa [Function.comp_def] using this
    simpa using (((h1.const_mul (2 * π * halfWidth b : ℂ)).mul_const z).const_add
      (5 * π * I * z ^ 2 / 2)).cexp
  have hz' : |(-z).im| < halfWidth b := by simpa using hz
  have key := hnum.div ((hΦ (harg z hγ) hz).mul (hΦ (harg (-z) hγ') hz'))
    (mul_ne_zero (hb.faddeevPhiC_ne_zero hz) (hb.faddeevPhiC_ne_zero hz'))
  refine key.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [hb.faddeevPhiC_mul_neg hz, ← exp_add, ← exp_add, ← exp_sub]
  congr 1
  push_cast
  ring

/-- In the balanced limit the integral of the kernel tends to a Fresnel integral. -/
theorem tendsto_integral_trefoilKernel [l.IsCountablyGenerated] (hb : IsParameter b)
    (h : ∀ i, IsAnglePair (α i) (γ i)) (h' : ∀ i, IsAnglePair (α' i) (γ' i))
    (hγ : Tendsto γ l (𝓝 1)) (hγ' : Tendsto γ' l (𝓝 1)) :
    Tendsto (fun i => ∫ x : ℝ, trefoilKernel b (α i) (γ i) (α' i) (γ' i) x) l
      (𝓝 (exp (-(I * originPhase b)) * (I / (3 / 2 : ℝ)) ^ (1 / 2 : ℂ))) := by
  have h0 := hb.halfWidth_pos
  obtain ⟨C, hC0, hC⟩ := exists_norm_trefoilKernel_le hb (m := 1 / 2) (by norm_num)
  have key : ∀ {α γ α' γ' : ι → ℝ}, (∀ i, IsAnglePair (α i) (γ i)) →
      (∀ i, IsAnglePair (α' i) (γ' i)) → Tendsto γ l (𝓝 1) → Tendsto γ' l (𝓝 1) →
      Tendsto (fun i => ∫ x in Set.Ioi (0 : ℝ), trefoilKernel b (α i) (γ i) (α' i) (γ' i) x) l
        (𝓝 (exp (-(I * originPhase b)) * ((I / (3 / 2 : ℝ)) ^ (1 / 2 : ℂ) / 2))) := by
    intro α γ α' γ' h h' hγ hγ'
    refine tendsto_integral_Ioi_fresnel (δ := halfWidth b * (1 / 2) / 2) (C := C) (s := 3 * π)
      (by positivity) (by positivity) (by norm_num) ?_ fun z hz =>
        tendsto_trefoilKernel hb (IsAnglePair.tendsto_zero h hγ) hγ
          (IsAnglePair.tendsto_zero h' hγ') hγ' ?_
    · filter_upwards [hγ.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1),
        hγ'.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with i hi hi'
      have hc : γ i ∈ Set.Icc (1 / 2) 1 := ⟨hi, by linarith [(h i).1, (h i).2.2]⟩
      have hc' : γ' i ∈ Set.Icc (1 / 2) 1 := ⟨hi', by linarith [(h' i).1, (h' i).2.2]⟩
      exact ⟨fun z hz => differentiableAt_trefoilKernel hb (by norm_num) hc hc' hz,
        2 * π * halfWidth b * (α i + (1 - α' i - γ' i)),
        mul_pos (mul_pos Real.two_pi_pos h0) (by linarith [(h i).1, (h' i).2.2]),
        hC _ _ _ _ hc hc'⟩
    · rw [abs_of_nonneg hz.2.1]
      linarith [hz.2.2]
  refine ((key h' h hγ' hγ).add (key h h' hγ hγ')).congr
    (fun i => (integral_trefoilKernel hb (h i) (h' i)).2.symm) |>.trans
      (le_of_eq (congrArg 𝓝 ?_))
  ring

/-- A positive factor leaves the principal square root. -/
theorem ofReal_mul_cpow_half {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = √r * z ^ (1 / 2 : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hz, log_ofReal_mul hr hz,
    add_mul, exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  push_cast
  rfl

/-- In the balanced limit the double integral of two weights tends to `exp (-πi/6) / √3`. -/
theorem tendsto_integral_mul_positiveWeight [l.IsCountablyGenerated] (hb : IsParameter b)
    (h : ∀ i, IsAnglePair (α i) (γ i)) (h' : ∀ i, IsAnglePair (α' i) (γ' i))
    (hγ : Tendsto γ l (𝓝 1)) (hγ' : Tendsto γ' l (𝓝 1)) :
    Tendsto (fun i => ∫ p : ℝ × ℝ, positiveWeight b (α i) (γ i) p.1 (p.2 - p.1) *
        positiveWeight b (α' i) (γ' i) p.2 (p.1 - p.2) ∂(volume.prod volume)) l
      (𝓝 (exp (-(π * I / 6)) / √3)) := by
  have hα := IsAnglePair.tendsto_zero h hγ
  have hα' := IsAnglePair.tendsto_zero h' hγ'
  set P : ℝ × ℝ → ℝ := fun q => weightPhase (2 * halfWidth b) q.1 q.2 + fourierPhase b q.1 q.2
    with hP
  have hPc : Continuous P := by
    simp only [hP, weightPhase, fourierPhase]
    fun_prop
  have hphase : Tendsto (fun i => exp ((P (α i, γ i) + P (α' i, γ' i) : ℝ) * I)) l
      (𝓝 (exp ((P (0, 1) + P (0, 1) : ℝ) * I))) := by
    have h1 := (hPc.tendsto (0, 1)).comp (hα.prodMk_nhds hγ)
    have h2 := (hPc.tendsto (0, 1)).comp (hα'.prodMk_nhds hγ')
    exact (((continuous_ofReal.tendsto _).comp (h1.add h2)).mul_const I).cexp
  have hne : (I * (2 : ℝ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    simp [cpow_eq_zero_iff, I_ne_zero]
  have key := (hphase.mul (tendsto_integral_trefoilKernel hb h h' hγ hγ')).div_const
    ((I * (2 : ℝ)) ^ (1 / 2 : ℂ))
  refine (key.congr fun i => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · rw [div_eq_iff hne, mul_comm _ ((I * (2 : ℝ)) ^ (1 / 2 : ℂ))]
    exact (integral_mul_positiveWeight hb (h i) (h' i)).symm
  · rw [show I / (3 / 2 : ℝ) = ((1 / 3 : ℝ) : ℂ) * (I * (2 : ℝ)) by push_cast; ring,
      ofReal_mul_cpow_half (by norm_num) (by simp [I_ne_zero]), ← mul_assoc, ← mul_assoc,
      mul_div_cancel_right₀ _ hne, ← exp_add, one_div, Real.sqrt_inv, ofReal_inv, ← div_eq_mul_inv]
    congr 2
    simp only [hP, weightPhase, fourierPhase, originPhase]
    push_cast
    ring

end Limit

section Triangulation

open QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

section Graph

variable {J P : Type*} [Fintype J] (e : J ⊕ P ≃ X.Face) (g : (J → ℝ) →ₗ[ℝ] P → ℝ)

/-- The point of the graph of a linear function over the variables of some of the faces. -/
def graphPoint (q : J → ℝ) (f : X.Face) : ℝ :=
  Sum.elim q (g q) (e.symm f)

/-- The point depends continuously on the free variables. -/
theorem continuous_graphPoint : Continuous (graphPoint e g) := continuous_pi fun f => by
  have := g.continuous_of_finiteDimensional
  unfold graphPoint
  rcases e.symm f with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

variable {e g}

/-- If the form of each tetrahedron is a variable of its own minus a linear function of the other
variables, the constraint measure is Lebesgue measure of the latter. -/
theorem constraintMeasure_eq_map_graphPoint [Fintype P] (τ : P ≃ X.Tet)
    (hL : ∀ x j, X.faceForms x (τ j) = x (e (.inr j)) - g (fun i => x (e (.inl i))) j) :
    X.constraintMeasure = Measure.map (graphPoint e g) volume := by
  classical
  have hgc := g.continuous_of_finiteDimensional
  set s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.pi fun f =>
    Sum.elim (fun _ : J => (0 : (X.Tet → ℝ) →ₗ[ℝ] ℝ)) (fun j => LinearMap.proj (τ j))
      (e.symm f) with hsdef
  have hs : X.faceForms ∘ₗ s = LinearMap.id := LinearMap.ext fun u => funext fun t => by
    obtain ⟨j, rfl⟩ := τ.surjective t
    have : (fun _ : J => (0 : ℝ)) = 0 := rfl
    simp [hL, hsdef, this]
  have hpt := continuous_graphPoint e g
  have hsurj : Function.Surjective X.faceForms := fun u => ⟨s u, LinearMap.congr_fun hs u⟩
  refine IsSliceMeasure.eq_constraintMeasure hsurj (IsSliceMeasure.of_section ?_ hs ?_)
  · refine (ae_map_iff hpt.aemeasurable (measurableSet_eq_fun
      X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2
        (.of_forall fun q => funext fun t => ?_)
    obtain ⟨j, rfl⟩ := τ.surjective t
    simp [hL, graphPoint]
  have hm : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2 :=
    measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  have hg : MeasurePreserving
      (fun q : (J → ℝ) × (X.Tet → ℝ) => (q.1, fun j => g q.1 j + q.2 (τ j)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (q : J → ℝ) (u : X.Tet → ℝ) (j : P) => g q j + u (τ j)) (by fun_prop)
      (.of_forall fun q => ((measurePreserving_add_left volume (g q)).comp
        ((volume_measurePreserving_piCongrLeft (fun _ : X.Tet => ℝ) τ).symm
          (MeasurableEquiv.piCongrLeft (fun _ : X.Tet => ℝ) τ))).map_eq)
  have hF := ((volume_measurePreserving_piCongrLeft (fun _ : X.Face => ℝ) e).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ P => ℝ)).symm
      (MeasurableEquiv.sumPiEquivProdPi fun _ : J ⊕ P => ℝ))).comp hg
  refine ⟨hm, ?_⟩
  rw [← Measure.map_id (μ := (volume : Measure (X.Tet → ℝ))),
    Measure.map_prod_map volume volume hpt.measurable measurable_id,
    Measure.map_map hm (hpt.measurable.prodMap measurable_id)]
  refine Eq.trans ?_ hF.map_eq
  congr 1
  funext q f
  obtain ⟨i, rfl⟩ := e.surjective f
  simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rcases i with i | j <;>
    simp [graphPoint, hsdef, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

end Graph

variable {τ : Fin 2 ≃ X.Tet} {e : Fin 2 ⊕ Fin 2 ≃ X.Face} {b : ℂ}

/-- The partition function of two positive tetrahedra with the side `i` of one glued to the side
`3 - i` of the other is a double integral of two weights. -/
theorem partitionFunction_eq (hε : ∀ t, X.sign t = 1)
    (he₀ : ∀ i, X.face (τ 0) i =
      e ((![.inr 0, .inl 0, .inl 1, .inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) i))
    (he₁ : ∀ i, X.face (τ 1) i =
      e ((![.inr 1, .inl 1, .inl 0, .inr 0] : Fin 4 → Fin 2 ⊕ Fin 2) i))
    (hb : IsParameter b) (α : X.Shape) (hi : Integrable (α.integrand b) X.constraintMeasure) :
    α.partitionFunction b 1 = ∫ p : ℝ × ℝ,
      positiveWeight b (α.angle (τ 0) 0 / π) (α.angle (τ 0) 2 / π) p.1 (p.2 - p.1) *
        positiveWeight b (α.angle (τ 1) 0 / π) (α.angle (τ 1) 2 / π) p.2 (p.1 - p.2)
        ∂(volume.prod volume) := by
  classical
  let π₀ : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  let g : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ := LinearMap.pi ![π₀ 0 - π₀ 1, π₀ 1 - π₀ 0]
  have hL : ∀ x j, X.faceForms x (τ j) = x (e (.inr j)) - g (fun i => x (e (.inl i))) j :=
    fun x j => by fin_cases j <;> simp [faceForms, he₀, he₁, g, π₀] <;> ring
  have hm : MeasurableEmbedding (graphPoint e g) :=
    (continuous_graphPoint e g).measurableEmbedding fun q q' h => funext fun i => by
      simpa [graphPoint] using congrFun h (e (.inl i))
  set F : ℝ × ℝ → ℂ := fun p =>
    positiveWeight b (α.angle (τ 0) 0 / π) (α.angle (τ 0) 2 / π) p.1 (p.2 - p.1) *
      positiveWeight b (α.angle (τ 1) 0 / π) (α.angle (τ 1) 2 / π) p.2 (p.1 - p.2) with hF
  have hw : ∀ q, α.integrand b (graphPoint e g q) *
      (1 : (X.BoundaryFace → ℝ) → ℂ) (X.boundaryValues (graphPoint e g q)) =
      F (MeasurableEquiv.finTwoArrow (-q)) := fun q => by
    rw [Pi.one_apply, mul_one, Shape.integrand, ← τ.prod_comp, Fin.prod_univ_two, hε, hε]
    simp only [tetrahedralFactor_eq hb, if_true, he₀, he₁, hF]
    congr 2 <;> simp [graphPoint, g, π₀, MeasurableEquiv.finTwoArrow] <;> ring
  rw [α.partitionFunction_eq_integral (φ := 1) (by simpa using hi),
    constraintMeasure_eq_map_graphPoint τ hL, hm.integral_map]
  simp only [hw]
  rw [integral_neg_eq_self (fun q : Fin 2 → ℝ => F (MeasurableEquiv.finTwoArrow q)) volume,
    (volume_preserving_finTwoArrow ℝ).integral_comp' F]
  rfl

/-- **The balanced limit of the complement of the trefoil.**  When the total angle at the edge `03`
tends to `2π` the partition function tends to `exp (-πi/6) / √3`. -/
theorem tendsto_partitionFunction (hε : ∀ t, X.sign t = 1)
    (he₀ : ∀ i, X.face (τ 0) i =
      e ((![.inr 0, .inl 0, .inl 1, .inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) i))
    (he₁ : ∀ i, X.face (τ 1) i =
      e ((![.inr 1, .inl 1, .inl 0, .inr 0] : Fin 4 → Fin 2 ⊕ Fin 2) i))
    (hb : IsParameter b)
    (hi : ∀ α : X.Shape, Integrable (α.integrand b) X.constraintMeasure) :
    Tendsto (fun α : X.Shape => α.partitionFunction b 1)
      (comap (fun α : X.Shape => α.angle (τ 0) 2 + α.angle (τ 1) 2) (𝓝 (2 * π)))
      (𝓝 (exp (-(π * I / 6)) / √3)) := by
  have hpair : ∀ (α : X.Shape) t, IsAnglePair (α.angle t 0 / π) (α.angle t 2 / π) := fun α t => by
    have h := α.sum_angle t
    rw [Fin.sum_univ_three] at h
    refine ⟨div_pos (α.angle_pos t 0) Real.pi_pos, div_pos (α.angle_pos t 2) Real.pi_pos, ?_⟩
    rw [← add_div, div_lt_one Real.pi_pos]
    linarith [α.angle_pos t 1]
  have hlim : ∀ j, Tendsto (fun α : X.Shape => α.angle (τ j) 2 / π)
      (comap (fun α : X.Shape => α.angle (τ 0) 2 + α.angle (τ 1) 2) (𝓝 (2 * π))) (𝓝 1) := by
    intro j
    have h2 : Tendsto (fun α : X.Shape => (α.angle (τ 0) 2 + α.angle (τ 1) 2) / π - 1)
        (comap (fun α : X.Shape => α.angle (τ 0) 2 + α.angle (τ 1) 2) (𝓝 (2 * π))) (𝓝 1) := by
      have := (tendsto_comap (f := fun α : X.Shape => α.angle (τ 0) 2 + α.angle (τ 1) 2)
        (x := 𝓝 (2 * π))).div_const π |>.sub_const 1
      rwa [mul_div_cancel_right₀ _ Real.pi_ne_zero, show (2 : ℝ) - 1 = 1 by norm_num] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun α => ?_)
      fun α => ?_
    · have h0 := (hpair α (τ 0)).1
      have h0' := (hpair α (τ 0)).2.2
      have h1 := (hpair α (τ 1)).1
      have h1' := (hpair α (τ 1)).2.2
      simp only [add_div]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · linarith [(hpair α (τ j)).1, (hpair α (τ j)).2.2]
  exact (tendsto_integral_mul_positiveWeight hb (fun α => hpair α _) (fun α => hpair α _)
    (hlim 0) (hlim 1)).congr fun α =>
      (partitionFunction_eq hε he₀ he₁ hb α (hi α)).symm

end Triangulation

end FurtherNotions.TrefoilComplement

end
