/-
One coordinate of an operator on the half plane that splits.
-/
import Canon.Lemmas.KnotContact.LongAxisCapping

/-!
# One coordinate of an operator that splits

The boundary values of one coordinate lie on a line that turns by `α π`, and its limit at infinity
is a real multiple of a number `e`.  The equation has exactly one solution if `0 < α < 1` and
`e = 0`; if `α = 0` and `e` is on the line, for every imaginary part at `0`; and if `-2 < α < -1`
and `e = 0`, for all imaginary parts at `0` and at `1`.

## Main definitions

* `KnotContact.IsLineSection`: the admitted functions.
* `KnotContact.IsLineFramed`: the equation has exactly one solution.

## Main results

* `KnotContact.isLineFramed_zero`, `KnotContact.isLineFramed_one`, `KnotContact.isLineFramed_two`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

open LongAxisCapping

/-- The functions of one coordinate with boundary values on the turning line of `c` and with a real
multiple of `e` as limit at infinity. -/
structure IsLineSection (α : ℝ) (c e : ℂ) (u : ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u upperHalf
  boundary : ∀ s : ℝ, ∃ t : ℝ, u s = t * (c * lineDir α s)
  limit : ∃ a : ℝ, IsExpBelow 0 fun w => u (Complex.exp w) - a * e

/-- The equation of one coordinate, with given imaginary parts at the first `n` natural numbers, has
exactly one solution. -/
def IsLineFramed (α : ℝ) (c e : ℂ) (n : ℕ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiffOn ℝ ∞ φ upperHalf →
    (IsExpBelow 0 fun w => conj (Complex.exp w) * φ (Complex.exp w)) → ∀ y : Fin n → ℝ,
    ∃ u, (IsLineSection α c e u ∧ (∀ z ∈ upperHalf, lineOperator α u z = φ z) ∧
      ∀ k : Fin n, (u (k : ℕ)).im = y k) ∧
      ∀ u', IsLineSection α c e u' → (∀ z ∈ upperHalf, lineOperator α u' z = φ z) →
        (∀ k : Fin n, (u' (k : ℕ)).im = y k) → EqOn u' u upperHalf

variable {α : ℝ} {c e : ℂ} {u u' : ℂ → ℂ}

theorem IsLineSection.sub (h : IsLineSection α c e u) (h' : IsLineSection α c e u') :
    IsLineSection α c e fun z => u z - u' z where
  contDiffOn := h.contDiffOn.sub h'.contDiffOn
  boundary s := by
    obtain ⟨t, ht⟩ := h.boundary s
    obtain ⟨t', ht'⟩ := h'.boundary s
    refine ⟨t - t', ?_⟩
    rw [ht, ht']
    push_cast
    ring
  limit := by
    obtain ⟨a, ha⟩ := h.limit
    obtain ⟨a', ha'⟩ := h'.limit
    refine ⟨a - a', (ha.add (ha'.clm_comp (-ContinuousLinearMap.id ℝ ℂ))).congr fun w _ => ?_⟩
    simp
    ring

theorem lineOperator_sub (hu : ContDiffOn ℝ ∞ u upperHalf) (hu' : ContDiffOn ℝ ∞ u' upperHalf)
    {z : ℂ} (hz : z ∈ upperHalf) :
    lineOperator α (fun v => u v - u' v) z = lineOperator α u z - lineOperator α u' z := by
  have := fderivWithin_fun_sub (uniqueDiffOn_upperHalf z hz)
    ((hu z hz).differentiableWithinAt (by simp)) ((hu' z hz).differentiableWithinAt (by simp))
  simp only [lineOperator]
  rw [this]
  simp only [sub_apply]
  ring

/-- For the uniqueness it is enough to have it for the homogeneous equation. -/
theorem isLineFramed_of_kernel {n : ℕ}
    (hker : ∀ u, IsLineSection α c e u → (∀ z ∈ upperHalf, lineOperator α u z = 0) →
      (∀ k : Fin n, (u (k : ℕ)).im = 0) → ∀ z ∈ upperHalf, u z = 0)
    (hex : ∀ φ : ℂ → ℂ, ContDiffOn ℝ ∞ φ upperHalf →
      (IsExpBelow 0 fun w => conj (Complex.exp w) * φ (Complex.exp w)) → ∀ y : Fin n → ℝ,
      ∃ u, IsLineSection α c e u ∧ (∀ z ∈ upperHalf, lineOperator α u z = φ z) ∧
        ∀ k : Fin n, (u (k : ℕ)).im = y k) : IsLineFramed α c e n := by
  intro φ hφ hb y
  obtain ⟨u, hu, h1, h2⟩ := hex φ hφ hb y
  refine ⟨u, ⟨hu, h1, h2⟩, fun u' hu' h1' h2' z hz =>
    sub_eq_zero.1 (hker _ (hu'.sub hu) ?_ ?_ z hz)⟩
  · intro z hz
    rw [lineOperator_sub hu'.contDiffOn hu.contDiffOn hz, h1 z hz, h1' z hz, sub_self]
  · intro k
    rw [Complex.sub_im, h2, h2', sub_self]

/-- A section without a limit at infinity stays below the turning factor. -/
theorem IsLineSection.exists_isExpBound (h : IsLineSection α c 0 u) :
    ∃ γ < -α, IsExpBound 0 γ fun w => u (Complex.exp w) * (winding α (Complex.exp w))⁻¹ := by
  obtain ⟨a, ha⟩ := h.limit
  obtain ⟨δ, hδ, hb⟩ := ha 0
  refine ⟨-α - δ, by linarith, ((hb.mul (isExpBound_winding (-α) 0)).mono le_rfl
    (by linarith)).congr fun w _ => ?_⟩
  simp [winding_neg]

/-- If the line turns by an angle between `0` and `π` there is no solution of the homogeneous
equation but zero. -/
theorem IsLineSection.eq_zero_of_pos (hc : c ≠ 0) (hα : 0 ≤ α) (h : IsLineSection α c 0 u)
    (h0 : ∀ z ∈ upperHalf, lineOperator α u z = 0) {z : ℂ} (hz : z ∈ upperHalf) : u z = 0 := by
  obtain ⟨γ, hγ, hb⟩ := h.exists_isExpBound
  obtain ⟨η, hη, h1, -⟩ := exists_eq_kernel α γ hc h.contDiffOn h0 h.boundary hb
  have hconst : IsExpBound 0 γ fun _ => c * η 0 := hb.congr fun w hw => by
    have := winding_ne_zero α (Complex.exp w)
    have hU := mapsTo_exp_upperHalf hw
    have e := hη hU
    simp only [h1 (by linarith) _ hU] at e
    simp only [e]
    field_simp
  obtain ⟨C, R, hC⟩ := hconst.norm_le
  have hlim : Tendsto (fun x : ℝ => C * Real.exp (γ * x)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)).const_mul C
  have hle : ‖c * η 0‖ ≤ C * 0 := by
    refine ge_of_tendsto hlim ((eventually_ge_atTop R).mono fun x hx => ?_)
    simpa using hC x (by simp [endStrip, Real.pi_nonneg]) (by simpa using hx)
  have hz0 : c * η 0 = 0 := norm_le_zero_iff.1 (by simpa using hle)
  rw [hη hz]
  simp only [h1 (by linarith) z hz, (mul_eq_zero.1 hz0).resolve_left hc, mul_zero]

/-- A value near the origin vanishes if its imaginary part does. -/
theorem IsLineSection.eq_zero_of_im (hc : c.im ≠ 0) (h : IsLineSection α c e u) {s : ℝ}
    (hs : |s| ≤ 1) (h0 : (u s).im = 0) : u s = 0 := by
  obtain ⟨t, ht⟩ := h.boundary s
  have e1 : lineDir α s = 1 := by
    simp [lineDir, cutLog_of_le_one (z := (s : ℂ)) (by simpa using hs)]
  rw [e1, mul_one] at ht
  rw [ht, Complex.im_ofReal_mul] at h0
  rw [ht, (mul_eq_zero.1 h0).resolve_right hc, Complex.ofReal_zero, zero_mul]

/-- If the line does not turn, a solution of the homogeneous equation is given by its value at the
origin. -/
theorem IsLineSection.eq_zero_of_value (hc : c.im ≠ 0) (h : IsLineSection 0 c e u)
    (h0 : ∀ z ∈ upperHalf, lineOperator 0 u z = 0) (h1 : (u 0).im = 0) {z : ℂ}
    (hz : z ∈ upperHalf) : u z = 0 := by
  have hc0 : c ≠ 0 := fun e => hc (by simp [e])
  obtain ⟨a, ha⟩ := h.limit
  obtain ⟨δ, hδ, hb⟩ := ha 0
  have hb0 : IsExpBound 0 0 fun w => u (Complex.exp w) * (winding 0 (Complex.exp w))⁻¹ :=
    ((hb.mono le_rfl (by linarith)).add (isExpBound_const 0 (a * e))).congr fun w _ => by
      simp [winding]
  obtain ⟨η, hη, h2, -⟩ := exists_eq_kernel 0 0 hc0 h.contDiffOn h0 h.boundary hb0
  have hU : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hu0 : u 0 = 0 := by simpa using h.eq_zero_of_im hc (s := 0) (by simp) (by simpa using h1)
  have hη0 : η 0 = 0 := by
    have := hη hU
    simpa [hu0, hc0, winding_ne_zero] using this.symm
  rw [hη hz]
  simp [h2 one_pos z hz, hη0]

/-- If the line turns by more than `-2 π`, a solution of the homogeneous equation is given by its
values at `0` and at `1`. -/
theorem IsLineSection.eq_zero_of_values (hc : c.im ≠ 0) (hα : -2 < α) (h : IsLineSection α c 0 u)
    (h0 : ∀ z ∈ upperHalf, lineOperator α u z = 0) (h1 : (u 0).im = 0) (h2 : (u 1).im = 0) {z : ℂ}
    (hz : z ∈ upperHalf) : u z = 0 := by
  have hc0 : c ≠ 0 := fun e => hc (by simp [e])
  obtain ⟨γ, hγ, hb⟩ := h.exists_isExpBound
  obtain ⟨η, hη, -, h3⟩ := exists_eq_kernel α γ hc0 h.contDiffOn h0 h.boundary hb
  have hv {s : ℝ} (hs : |s| ≤ 1) (him : (u s).im = 0) : η s = 0 := by
    have := hη (show (s : ℂ) ∈ upperHalf by simp [upperHalf])
    simpa [h.eq_zero_of_im hc hs him, hc0, winding_ne_zero] using this.symm
  have e0 : η 0 = 0 := by simpa using hv (s := 0) (by simp) (by simpa using h1)
  have e1 : η 1 = 0 := by simpa using hv (s := 1) (by simp) (by simpa using h2)
  rw [hη hz]
  simp [h3 (by linarith) z hz, e0, e1]

/-- Solutions of the equation, up to real affine functions. -/
theorem exists_isLineSection (m : ℕ) (h1 : 0 ≤ α + m) (h2 : α + m < 1) (hc : c ≠ 0) {φ : ℂ → ℂ}
    (hφ : ContDiffOn ℝ ∞ φ upperHalf)
    (hb : IsExpBelow 0 fun w => conj (Complex.exp w) * φ (Complex.exp w)) :
    ∃ ρ : ℝ → ℝ, ∀ A B : ℝ,
      (∃ a : ℝ, IsExpBelow 0 fun w =>
        c * winding α (Complex.exp w) * (A + B * Complex.exp w) - a * e) →
      ∃ u, IsLineSection α c e u ∧ (∀ z ∈ upperHalf, lineOperator α u z = φ z) ∧
        ∀ s : ℝ, |s| ≤ 1 → (u s).im = c.im * (ρ s + (A + B * s)) := by
  obtain ⟨η, hη, hre, hbη, hsol⟩ := exists_line_solution α m h1 h2 hc hφ hb
  refine ⟨fun s => (η s).re, fun A B ⟨a, ha⟩ => ?_⟩
  have hr (s : ℝ) : ∃ t : ℝ, η s = t := ⟨(η s).re, Complex.ext (by simp) (by simp [hre s])⟩
  have haff : ContDiff ℝ ∞ fun z : ℂ => (A : ℂ) + B * z :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨fun z => c * winding α z * (η z + (A + B * z)), ⟨?_, fun s => ?_, a, ?_⟩, ?_,
    fun s hs => ?_⟩
  · exact (contDiffOn_const.mul (contDiffOn_winding _)).mul (hη.add haff.contDiffOn)
  · obtain ⟨t, ht⟩ := hr s
    refine ⟨Real.exp (α * (cutLog s).re) * (t + (A + B * s)), ?_⟩
    rw [winding_eq_mul_lineDir, ht]
    push_cast
    ring
  · have hk := (hbη.mul fun n => isExpBound_winding α n).clm_comp (ContinuousLinearMap.mul ℝ ℂ c)
    rw [neg_add_cancel] at hk
    refine (hk.add ha).congr fun w _ => ?_
    simp
    ring
  · refine hsol _ _ haff.contDiffOn (fun _ _ => rfl) fun z hz => ?_
    have h : HasDerivAt (fun z : ℂ => (A : ℂ) + B * z) (B : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (B : ℂ)).const_add (A : ℂ)
    rw [(h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_upperHalf z hz)]
    simp [← mul_assoc]
  · obtain ⟨t, ht⟩ := hr s
    simp [winding_of_le_one α (z := s) (by simpa using hs), ht]

/-- **A line that turns by less than `π` needs no further equation.** -/
theorem isLineFramed_zero (hc : c ≠ 0) (h0 : 0 < α) (h1 : α < 1) : IsLineFramed α c 0 0 := by
  refine isLineFramed_of_kernel (fun u hu h _ z hz => hu.eq_zero_of_pos hc h0.le h hz)
    fun φ hφ hb y => ?_
  obtain ⟨ρ, hρ⟩ := exists_isLineSection (e := 0) 0 (by simpa using h0.le) (by simpa using h1) hc
    hφ hb
  obtain ⟨u, hu, h2, -⟩ := hρ 0 0 ⟨0, isExpBelow_of_bound (γ' := -1) (fun n => by
    simpa using (isExpBound_exp (-1) n).const_mul 0) (by norm_num)⟩
  exact ⟨u, hu, h2, fun k => k.elim0⟩

/-- **A line that does not turn needs one equation.** -/
theorem isLineFramed_one (hc : c.im ≠ 0) : IsLineFramed 0 c c 1 := by
  refine isLineFramed_of_kernel (fun u hu h h1 z hz => hu.eq_zero_of_value hc h
    (by simpa using h1 0) hz) fun φ hφ hb y => ?_
  have hc0 : c ≠ 0 := fun e => hc (by simp [e])
  obtain ⟨ρ, hρ⟩ := exists_isLineSection (α := 0) (e := c) 0 (by simp) (by simp) hc0 hφ hb
  obtain ⟨u, hu, h2, h3⟩ := hρ (y 0 / c.im - ρ 0) 0 ⟨y 0 / c.im - ρ 0,
    isExpBelow_of_bound (γ' := -1) (fun n => by
      refine ((isExpBound_exp (-1) n).const_mul 0).congr fun w _ => ?_
      simp [winding]
      ring) (by norm_num)⟩
  refine ⟨u, hu, h2, fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have := h3 0 (by simp)
  simp only [Complex.ofReal_zero] at this
  simp [this]
  field_simp

/-- **A line that turns by an angle between `-2 π` and `-π` needs two equations.** -/
theorem isLineFramed_two (hc : c.im ≠ 0) (h0 : -2 < α) (h1 : α < -1) : IsLineFramed α c 0 2 := by
  refine isLineFramed_of_kernel (fun u hu h h2 z hz => hu.eq_zero_of_values hc h0 h
    (by simpa using h2 0) (by simpa using h2 1) hz) fun φ hφ hb y => ?_
  have hc0 : c ≠ 0 := fun e => hc (by simp [e])
  obtain ⟨ρ, hρ⟩ := exists_isLineSection (e := 0) 2 (by push_cast; linarith)
    (by push_cast; linarith) hc0 hφ hb
  set A := y 0 / c.im - ρ 0
  set B := y 1 / c.im - ρ 1 - A
  obtain ⟨u, hu, h2, h3⟩ := hρ A B ⟨0, isExpBelow_of_bound (γ' := α + 1) (fun n => by
    have ha := ((isExpBound_const n (A : ℂ)).mono le_rfl zero_le_one).add
      ((isExpBound_exp 1 n).const_mul (B : ℂ))
    refine (((isExpBound_winding α n).const_mul c).mul ha).congr fun w _ => ?_
    simp) (by linarith)⟩
  refine ⟨u, hu, h2, fun k => ?_⟩
  have e0 := h3 0 (by simp)
  have e1 := h3 1 (by simp)
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at e0 e1
  fin_cases k
  · simp [e0, A]
    field_simp
  · simp [e1, B]
    field_simp

end KnotContact

end
