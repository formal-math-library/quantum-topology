/-
Scalar equations on the half plane whose edges are those of a lens.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Lens
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.StripDisc

/-!
# The scalar equation of a lens

A strip is mapped to a lens.  The inhomogeneous Cauchy-Riemann equation on the half plane can be
solved by a function that decays at both ends and whose values on the edge are real multiples of
the velocity of this map.

## Main definitions

* `KnotContact.IsSmallAtEnds`, `KnotContact.IsBoundedAtEnds`: decaying functions and bounded ones.

## Main results

* `KnotContact.lensMap_relations`: the map to the lens solves a differential equation.
* `KnotContact.exists_lens_solution`: the scalar equation.
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function decays exponentially, with all derivatives, at the origin and at infinity, in the
coordinate of a strip. -/
def IsSmallAtEnds (f : ℂ → F) : Prop :=
  IsExpBelow 0 (fun w => f (Complex.exp w)) ∧ IsExpBelow 0 fun w => f (Complex.exp (endFlip w))

/-- The function is bounded with all derivatives at the origin and at infinity, in the coordinate of
a strip. -/
def IsBoundedAtEnds (f : ℂ → F) : Prop :=
  ∀ n, IsExpBound n 0 (fun w => f (Complex.exp w)) ∧
    IsExpBound n 0 fun w => f (Complex.exp (endFlip w))

theorem IsSmallAtEnds.mul {f g : ℂ → ℂ} (hf : IsSmallAtEnds f) (hg : IsBoundedAtEnds g) :
    IsSmallAtEnds fun z => f z * g z :=
  ⟨by simpa using hf.1.mul fun n => (hg n).1, by simpa using hf.2.mul fun n => (hg n).2⟩

theorem IsSmallAtEnds.add {f g : ℂ → F} (hf : IsSmallAtEnds f) (hg : IsSmallAtEnds g) :
    IsSmallAtEnds fun z => f z + g z :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsBoundedAtEnds.mul {f g : ℂ → ℂ} (hf : IsBoundedAtEnds f) (hg : IsBoundedAtEnds g) :
    IsBoundedAtEnds fun z => f z * g z := fun n =>
  ⟨by simpa using (hf n).1.mul (hg n).1, by simpa using (hf n).2.mul (hg n).2⟩

theorem IsBoundedAtEnds.add {f g : ℂ → F} (hf : IsBoundedAtEnds f) (hg : IsBoundedAtEnds g) :
    IsBoundedAtEnds fun z => f z + g z := fun n =>
  ⟨(hf n).1.add (hg n).1, (hf n).2.add (hg n).2⟩

theorem isBoundedAtEnds_const (c : ℂ) : IsBoundedAtEnds fun _ => c := fun n =>
  ⟨isExpBound_const n c, isExpBound_const n c⟩

/-- Functions on the half plane that are equal count alike. -/
theorem IsSmallAtEnds.congr {f g : ℂ → F} (hf : IsSmallAtEnds f)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → g z = f z) : IsSmallAtEnds g :=
  ⟨hf.1.congr fun _ hw => h _ (mapsTo_exp_upperHalf hw) (Complex.exp_ne_zero _),
    hf.2.congr fun _ hw => h _ (mapsTo_exp_upperHalf (endFlip_mem hw)) (Complex.exp_ne_zero _)⟩

theorem puncturedHalf_zero : (puncturedHalf fun _ : Fin 1 => 0) = upperHalf \ {0} := by
  ext z
  exact ⟨fun h => ⟨h.1, by simpa using h.2 0⟩, fun h => ⟨h.1, fun _ => by simpa using h.2⟩⟩

theorem mapsTo_exp_sdiff : MapsTo Complex.exp endStrip (upperHalf \ {0}) := fun w hw =>
  ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩

/-- Decay at the ends of the half plane, in the coordinate of the strip. -/
theorem isSmallAtEnds_iff {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f (upperHalf \ {0})) :
    IsSmallAtEnds f ↔ IsExpDecaying 1 (fun w => f (Complex.exp w)) ∧
      IsExpDecaying (-1) fun w => f (Complex.exp w) := by
  have h : ContDiffOn ℝ ∞ (fun w => f (Complex.exp w)) endStrip :=
    hf.comp Complex.contDiff_exp.contDiffOn mapsTo_exp_sdiff
  exact ⟨fun h => ⟨(isExpBelow_zero_iff.1 h.1).2, isExpDecaying_neg_one_of_flip h.2⟩,
    fun h' => ⟨isExpBelow_zero_iff.2 ⟨h, h'.1⟩, h'.2.comp_endFlip h⟩⟩

theorem exp_halfLog {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) : Complex.exp (halfLog z) = z := by
  have h := log_mem_endStrip hz
  conv_lhs => rw [← Complex.exp_log h0, halfLog_exp h.1 h.2, Complex.exp_log h0]

/-- Multiplication by a holomorphic function. -/
theorem dbar_mul {m v : ℂ → ℂ} {m' z : ℂ} (hz : z ∈ upperHalf) (hm : HasDerivAt m m' z)
    (hv : DifferentiableWithinAt ℝ v upperHalf z) :
    fderivWithin ℝ (fun z => m z * v z) upperHalf z 1 +
        I * fderivWithin ℝ (fun z => m z * v z) upperHalf z I =
      m z * (fderivWithin ℝ v upperHalf z 1 + I * fderivWithin ℝ v upperHalf z I) := by
  have h1 : HasFDerivWithinAt m _ upperHalf z :=
    (hm.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun z => m z * v z) _ upperHalf z := h1.mul hv.hasFDerivWithinAt
  rw [h2.fderivWithin (uniqueDiffOn_upperHalf z hz)]
  simp
  linear_combination v z * m' * Complex.I_sq

section Lens

variable {ϱ a : ℝ}

/-- The map to the lens satisfies a differential equation of first order. -/
theorem lensMap_relations (ha : 0 < a) (haϱ : a < ϱ) {w : ℂ} (hw : w ∈ endStrip) :
    let κ := Real.arcsin (a / ϱ) / Real.pi
    HasDerivAt (lensMap ϱ a) (κ / (2 * a) * ((a + lensMap ϱ a w) * (a - lensMap ϱ a w))) w ∧
      a + lensMap ϱ a w = Complex.exp (κ * w) * (a - lensMap ϱ a w) := by
  intro κ
  have hc : Complex.cosh ((Real.arcsin (a / ϱ) / (2 * Real.pi) : ℝ) * w) ≠ 0 := by
    simpa using cosh_ne_zero_of_strip ha haϱ (w := w) (t := 0) (by linarith [hw.1, Real.pi_pos])
      (by linarith [hw.2])
  have h2 : ((Real.arcsin (a / ϱ) / (2 * Real.pi) : ℝ) : ℂ) = κ / 2 := by
    push_cast [κ]
    ring
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h3 : ∀ v, lensMap ϱ a v = a * Complex.tanh (κ / 2 * v) := fun v => by rw [lensMap_apply, h2]
  rw [h2] at hc
  constructor
  · refine (((hasDerivAt_tanh hc).comp w ((hasDerivAt_id w).const_mul _)).const_mul
      (a : ℂ)).congr_of_eventuallyEq (.of_forall h3) |>.congr_deriv ?_
    have h4 := Complex.cosh_sq (κ / 2 * w : ℂ)
    rw [h3, Complex.tanh_eq_sinh_div_cosh]
    generalize Complex.cosh (κ / 2 * w) = C at hc h4 ⊢
    generalize Complex.sinh (κ / 2 * w) = S at h4 ⊢
    field_simp
    linear_combination -κ * h4
  · rw [h3, Complex.tanh_eq_sinh_div_cosh]
    have h4 : (κ * w : ℂ) = κ / 2 * w + κ / 2 * w := by ring
    rw [h4, Complex.exp_add]
    set x := (κ / 2 * w : ℂ)
    have h5 := Complex.cosh_add_sinh x
    have h6 := Complex.cosh_sub_sinh x
    have h7 : Complex.exp x * Complex.exp (-x) = 1 := by rw [← Complex.exp_add]; simp
    field_simp
    rw [h5, h6]
    linear_combination (-Complex.exp x) * h7

theorem contDiffOn_lensMap (ha : 0 < a) (haϱ : a < ϱ) : ContDiffOn ℝ ∞ (lensMap ϱ a) endStrip := by
  obtain ⟨⟨U, hU, hUs, hd⟩, -⟩ := lensMap_spec ha haϱ
  exact ((hd.contDiffOn (n := ∞) hU).restrict_scalars ℝ).mono hUs

/-- The map to the lens, in the half plane, is bounded with all derivatives at the ends. -/
theorem isBoundedAtEnds_lensMap (ha : 0 < a) (haϱ : a < ϱ) :
    IsBoundedAtEnds fun z => lensMap ϱ a (halfLog z) := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := lensMap_spec ha haϱ
  have hs := contDiffOn_lensMap ha haϱ
  have h3 : IsExpBelow 0 fun w => lensMap ϱ a w - a :=
    isExpBelow_zero_iff.2 ⟨hs.sub contDiffOn_const, h1⟩
  have h4 : IsExpBelow 0 fun w => lensMap ϱ a (endFlip w) + a :=
    h2.comp_endFlip (hs.add contDiffOn_const)
  have h5 : IsBoundedAtEnds fun z => lensMap ϱ a (halfLog z) := fun n => by
    obtain ⟨δ, hδ, h5⟩ := h3 n
    obtain ⟨δ', hδ', h6⟩ := h4 n
    refine ⟨((h5.mono le_rfl (by linarith)).add (isExpBound_const n a)).congr fun w hw => ?_,
      ((h6.mono le_rfl (by linarith)).add (isExpBound_const n (-a))).congr fun w hw => ?_⟩
    · simp [halfLog_exp hw.1 hw.2]
    · simp [halfLog_exp (endFlip_mem hw).1 (endFlip_mem hw).2]
  exact h5

/-- **The scalar equation with edges on the lines of the velocity of the lens.** -/
theorem exists_lens_solution (ha : 0 < a) (haϱ : a < ϱ) {φ : ℂ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ (upperHalf \ {0})) (h : IsSmallAtEnds fun z => conj z * φ z) :
    ∃ u : ℂ → ℂ, ContDiffOn ℝ ∞ u (upperHalf \ {0}) ∧
      (∀ s : ℝ, s ≠ 0 → ∃ r : ℝ, u s = r * deriv (lensMap ϱ a) (halfLog s)) ∧
      (∀ z ∈ upperHalf, z ≠ 0 →
        fderivWithin ℝ u upperHalf z 1 + I * fderivWithin ℝ u upperHalf z I = φ z) ∧
      IsSmallAtEnds u := by
  have hα := arcsin_mem_Ioo ha haϱ
  set κ := Real.arcsin (a / ϱ) / Real.pi with hκ
  have hκ0 : 0 < κ := div_pos hα.1 Real.pi_pos
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one Real.pi_pos]
    linarith [hα.2, Real.pi_pos]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hL : ContDiffOn ℝ ∞ halfLog (upperHalf \ {0}) := fun z hz =>
    (LongAxisCapping.contDiffAt_halfLog hz.1 hz.2).contDiffWithinAt
  have hexp := mapsTo_exp_sdiff
  -- a cut-off
  let χ : ℂ → ℝ := fun z => Real.smoothTransition (‖z‖ ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hχ1 (w : ℂ) (hw : 1 ≤ w.re) : χ (Complex.exp w) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [Complex.norm_exp]
    nlinarith [Real.add_one_le_exp w.re]
  have hχ0 (w : ℂ) (hw : 0 ≤ w.re) : χ (Complex.exp (endFlip w)) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [Complex.norm_exp, sub_nonpos]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by simpa [endFlip] using hw))
  let μ (σ : ℝ) (c : ℂ → ℝ) (z : ℂ) : ℂ := c z * ((1 + Complex.exp (σ * halfLog z)) / (2 * a)) ^ 2
  have hμ (σ : ℝ) {c : ℂ → ℝ} (hc : ContDiff ℝ ∞ c) : ContDiffOn ℝ ∞ (μ σ c) (upperHalf \ {0}) :=
    (Complex.ofRealCLM.contDiff.comp hc).contDiffOn.mul (((contDiffOn_const.add
      (Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hL))).div_const _).pow 2)
  have hb (n : ℕ) {σ : ℝ} (hσ : σ < 0) (c : ℂ) :
      IsExpBound n 0 fun w => ((1 + c * Complex.exp (σ * w)) / (2 * a)) ^ 2 := by
    have h1 := ((isExpBound_const n 1).add (((isExpBound_exp σ n).const_mul c).mono le_rfl
      hσ.le)).const_mul (2 * a : ℂ)⁻¹
    refine ((h1.mul h1).mono le_rfl (by simp)).congr fun w _ => ?_
    simp only [Pi.add_apply]
    field_simp
  have h0 (n : ℕ) : IsExpBound n 0 fun _ : ℂ => (0 : ℂ) := isExpBound_const n 0
  have hμ₁ : IsBoundedAtEnds (μ (-κ) χ) := fun n =>
    ⟨(hb n (neg_lt_zero.2 hκ0) 1).congr_far (R := 1)
      (((hμ _ hχ).comp Complex.contDiff_exp.contDiffOn hexp).of_le (by exact_mod_cast le_top))
        fun w hw hr => by simp [μ, hχ1 w hr, halfLog_exp hw.1 hw.2],
    (h0 n).congr_far (R := 0) (((hμ _ hχ).comp (Complex.contDiff_exp.comp
      (contDiff_neg.add contDiff_const)).contDiffOn fun w hw => hexp (endFlip_mem hw)).of_le
        (by exact_mod_cast le_top)) fun w hw hr => by simp [μ, hχ0 w hr]⟩
  have hμ₂ : IsBoundedAtEnds (μ κ fun z => 1 - χ z) := fun n =>
    ⟨(h0 n).congr_far (R := 1) (((hμ _ (contDiff_const.sub hχ)).comp Complex.contDiff_exp.contDiffOn
      hexp).of_le (by exact_mod_cast le_top)) fun w hw hr => by simp [μ, hχ1 w hr],
    (hb n (neg_lt_zero.2 hκ0) (Complex.exp (κ * (Real.pi * I)))).congr_far (R := 0)
      (((hμ _ (contDiff_const.sub hχ)).comp (Complex.contDiff_exp.comp
      (contDiff_neg.add contDiff_const)).contDiffOn fun w hw => hexp (endFlip_mem hw)).of_le
        (by exact_mod_cast le_top)) fun w hw hr => by
          have h1 := endFlip_mem hw
          have h2 : Complex.exp (κ * endFlip w) =
              Complex.exp (κ * (Real.pi * I)) * Complex.exp ((-κ : ℝ) * w) := by
            rw [← Complex.exp_add, endFlip]
            push_cast
            ring_nf
          simp only [μ, hχ0 w hr, halfLog_exp h1.1 h1.2, h2, sub_zero, Complex.ofReal_one, one_mul]⟩
  -- the two parts of the right-hand side
  have hφμ (σ : ℝ) {c : ℂ → ℝ} (hc : ContDiff ℝ ∞ c) (hb : IsBoundedAtEnds (μ σ c)) :
      ContDiffOn ℝ ∞ (fun z => φ z * μ σ c z) (upperHalf \ {0}) ∧
        IsSmallAtEnds fun z => conj z * (φ z * μ σ c z) :=
    ⟨hφ.mul (hμ σ hc), (h.mul hb).congr fun z _ _ => (mul_assoc _ _ _).symm⟩
  obtain ⟨h1, h2⟩ := hφμ _ hχ hμ₁
  obtain ⟨h3, h4⟩ := hφμ _ (contDiff_const.sub hχ) hμ₂
  obtain ⟨v, ρ, hvs, hρ, hvb, hve, hv0, hv1⟩ := LongAxisCapping.exists_coordinate_solution
    (a := 1 - κ) (by linarith) (by linarith) one_ne_zero h1 h2.1 h2.2
  obtain ⟨v', ρ', hvs', hρ', hvb', hve', hv0', hv1'⟩ := LongAxisCapping.exists_coordinate_solution
    (a := κ) hκ0.le hκ1 one_ne_zero h3 h4.1 h4.2
  rw [hρ (by linarith)] at hv1
  rw [hρ' hκ0.ne'] at hv1'
  have hv : IsSmallAtEnds v := ⟨by simpa using hv1, hv0⟩
  have hv' : IsSmallAtEnds v' := ⟨by simpa using hv1', hv0'⟩
  set Z : ℂ → ℂ := fun z => lensMap ϱ a (halfLog z) with hZ
  have hZb := isBoundedAtEnds_lensMap ha haϱ
  have hA (σ : ℂ) : IsBoundedAtEnds fun z => (a + σ * Z z) * (a + σ * Z z) := by
    have h1 := (isBoundedAtEnds_const (a : ℂ)).add ((isBoundedAtEnds_const σ).mul hZb)
    exact h1.mul h1
  have hZs : ContDiffOn ℝ ∞ Z (upperHalf \ {0}) :=
    (contDiffOn_lensMap ha haϱ).comp hL fun z hz => halfLog_mem_endStrip hz.1
  have hAs (σ : ℂ) : ContDiffOn ℝ ∞ (fun z => (a + σ * Z z) * (a + σ * Z z)) (upperHalf \ {0}) := by
    have h1 := (contDiffOn_const (c := (a : ℂ))).add ((contDiffOn_const (c := σ)).mul hZs)
    exact h1.mul h1
  have hE (x : ℂ) : Complex.exp (-x) * Complex.exp x = 1 := by rw [← Complex.exp_add]; simp
  refine ⟨fun z => (a + 1 * Z z) * (a + 1 * Z z) * v z + (a + -1 * Z z) * (a + -1 * Z z) * v' z,
    ((hAs 1).mul hvs).add ((hAs (-1)).mul hvs'), fun s hs => ?_, fun z hz h0 => ?_,
    ((hv.mul (hA 1)).add (hv'.mul (hA (-1)))).congr fun z _ _ => by ring⟩
  · have hs' : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    obtain ⟨h5, h6⟩ := lensMap_relations ha haϱ (halfLog_mem_endStrip hs')
    rw [← hκ] at h5 h6
    obtain ⟨x, hx⟩ := hvb s hs
    obtain ⟨x', hx'⟩ := hvb' s hs
    refine ⟨2 * a / κ * (x * s + x'), ?_⟩
    have h7 : Complex.exp ((1 - κ : ℝ) * halfLog s) = s * Complex.exp (-(κ * halfLog s)) := by
      nth_rw 2 [← exp_halfLog hs' hs0]
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have h8 := hE (κ * halfLog s)
    have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0.ne'
    simp only [hx, hx', h5.deriv, h7]
    change a + Z s = _ * (a - Z s) at h6
    change _ = _ * (_ * ((a + Z s) * (a - Z s)))
    generalize Z s = y at h6 ⊢
    generalize Complex.exp (-(κ * halfLog s)) = e at h8 ⊢
    change a + y = Complex.exp (κ * halfLog s) * (a - y) at h6
    generalize Complex.exp (κ * halfLog s) = e' at h6 h8 ⊢
    have h9 : (2 * a / κ * (x * s + x') : ℝ) * (κ / (2 * a) * ((a + y) * (a - y))) =
        (x * s + x') * ((a + y) * (a - y)) := by
      push_cast
      field_simp
    rw [h9]
    linear_combination x * s * (a + y) * (e * h6 + (a - y) * h8) - x' * (a - y) * h6
  · have hm (σ : ℂ) : ∃ m', HasDerivAt (fun z => (a + σ * Z z) * (a + σ * Z z)) m' z := by
      have h1 := (((lensMap_relations ha haϱ (halfLog_mem_endStrip hz)).1.comp z
        (hasDerivAt_halfLog hz h0)).const_mul σ).const_add (a : ℂ)
      exact ⟨_, h1.mul h1⟩
    have hd {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (upperHalf \ {0})) :
        DifferentiableWithinAt ℝ f upperHalf z :=
      ((hf z ⟨hz, h0⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h0))
    obtain ⟨m, hm₁⟩ := hm 1
    obtain ⟨m', hm₂⟩ := hm (-1)
    have h5 := dbar_mul hz hm₁ (hd hvs)
    have h6 := dbar_mul hz hm₂ (hd hvs')
    rw [hve z hz h0] at h5
    rw [hve' z hz h0] at h6
    rw [fderivWithin_fun_add (uniqueDiffOn_upperHalf z hz) (hd ((hAs 1).mul hvs))
      (hd ((hAs (-1)).mul hvs'))]
    have h7 := (lensMap_relations ha haϱ (halfLog_mem_endStrip hz)).2
    rw [← hκ] at h7
    change a + Z z = _ * (a - Z z) at h7
    have h8 := hE (κ * halfLog z)
    simp only [μ, neg_mul, Complex.ofReal_neg] at h5
    simp only [μ, Complex.ofReal_sub, Complex.ofReal_one] at h6
    rw [add_apply, add_apply]
    generalize Complex.exp (-(κ * halfLog z)) = e at h5 h8
    generalize Complex.exp (κ * halfLog z) = e' at h6 h7 h8
    have h9 : (a + 1 * Z z) * (1 + e) = 2 * a := by
      linear_combination e * h7 + (a - Z z) * h8
    have h10 : (a + -1 * Z z) * (1 + e') = 2 * a := by
      linear_combination -h7
    have h13 : (2 * a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero ha')
    have h11 : (a + 1 * Z z) * (a + 1 * Z z) * ((1 + e) / (2 * a)) ^ 2 = 1 := by
      rw [div_pow, mul_div_assoc', div_eq_one_iff_eq h13, ← h9]
      ring
    have h12 : (a + -1 * Z z) * (a + -1 * Z z) * ((1 + e') / (2 * a)) ^ 2 = 1 := by
      rw [div_pow, mul_div_assoc', div_eq_one_iff_eq h13, ← h10]
      ring
    linear_combination h5 + h6 + φ z * χ z * h11 + φ z * (1 - χ z) * h12

end Lens

end KnotContact

end
