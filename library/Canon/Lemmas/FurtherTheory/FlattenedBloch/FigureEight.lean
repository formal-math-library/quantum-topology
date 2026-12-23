/-
The class of the figure-eight knot complement in the extended Bloch group.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Diagram
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.StateIntegral.Volume

/-!
# Two regular ideal tetrahedra

The figure-eight knot complement is glued from two regular ideal tetrahedra, of the shapes
`ω = exp (π i / 3)` and `ω⁻¹`, the second against its order of vertices. The classes
`[ω; p, q] - [ω⁻¹; -p, -q]` are all equal, lie in the extended Bloch group and have infinite order:
the extended Rogers dilogarithm takes the value `i V` there, where `V = 6 Λ (π/3)` is the volume of
the complement.

## Main results

* `FurtherTheory.FlattenedBlochGroup.figureEight_eq`: independence of the integers.
* `FurtherTheory.FlattenedBlochGroup.figureEight_mem_blochGroup`.
* `FurtherTheory.FlattenedBlochGroup.rogersHom_figureEight`.
* `FurtherTheory.FlattenedBlochGroup.zsmul_figureEight_ne_zero`.
-/

noncomputable section

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Additive Complex

open scoped Real

/-- The number `exp (π i / 3)` and its inverse add up to one. -/
theorem exp_add_exp_neg : exp (π * I / 3) + exp (-(π * I / 3)) = 1 := by
  have h : cos ((π / 3 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← ofReal_cos, Real.cos_pi_div_three]
  rw [cos] at h
  push_cast at h
  rw [show (π : ℂ) * I / 3 = π / 3 * I by ring, ← neg_mul]
  linear_combination 2 * h

/-- The shape `ω = exp (π i / 3)` of the regular ideal tetrahedron. -/
def regular : PreBloch.Shape :=
  ⟨exp (π * I / 3), exp_ne_zero _, fun h => exp_ne_zero (-(π * I / 3))
    (by linear_combination exp_add_exp_neg - h)⟩

/-- The shape `ω⁻¹ = 1 - ω` of the regular ideal tetrahedron against its orientation. -/
def regularInv : PreBloch.Shape :=
  ⟨exp (-(π * I / 3)), exp_ne_zero _, fun h => exp_ne_zero (π * I / 3)
    (by linear_combination exp_add_exp_neg - h)⟩

/-- The class `[ω; p, q] - [ω⁻¹; -p, -q]`. -/
def figureEight (p q : ℤ) : PreBlochGroup :=
  PreBlochGroup.symbol ⟨regular, p, q⟩ - PreBlochGroup.symbol ⟨regularInv, -p, -q⟩

/-- The class does not depend on the integers. -/
theorem figureEight_eq (p q : ℤ) : figureEight p q = figureEight 0 0 := by
  have h₁ : regular.units.2 = regularInv.units.1 := Additive.toMul.injective (Units.ext (by
    show 1 - exp (π * I / 3) = exp (-(π * I / 3))
    linear_combination -exp_add_exp_neg))
  have h₂ : regularInv.units.2 = regular.units.1 := Additive.toMul.injective (Units.ext (by
    show 1 - exp (-(π * I / 3)) = exp (π * I / 3)
    linear_combination -exp_add_exp_neg))
  have h₃ : regular.units.1 + regularInv.units.1 = 0 := Additive.toMul.injective (Units.ext (by
    show exp (π * I / 3) * exp (-(π * I / 3)) = 1
    rw [← exp_add, add_neg_cancel, exp_zero]))
  have h₄ : chi regular.units.1 + chi regularInv.units.1 = 0 := by rw [← map_add, h₃, map_zero]
  rw [figureEight, symbol_eq_add_chi, symbol_eq_add_chi regularInv, h₁, h₂, figureEight,
    neg_zero]
  linear_combination (norm := module) (p + q) • h₄

/-- The principal logarithms of the two shapes. -/
theorem log_regular : log regular.1 = π * I / 3 ∧ log regularInv.1 = -(π * I / 3) := by
  have hπ := Real.pi_pos
  have h : (π * I / 3 : ℂ).im = π / 3 := by simp
  constructor
  · exact log_exp (by rw [h]; linarith) (by rw [h]; linarith)
  · exact log_exp (by rw [neg_im, h]; linarith) (by rw [neg_im, h]; linarith)

/-- The principal logarithms of the complements of the two shapes. -/
theorem log_one_sub_regular :
    log (1 - regular.1) = -(π * I / 3) ∧ log (1 - regularInv.1) = π * I / 3 := by
  have h₁ : 1 - regular.1 = regularInv.1 := by
    show 1 - exp (π * I / 3) = exp (-(π * I / 3))
    linear_combination -exp_add_exp_neg
  have h₂ : 1 - regularInv.1 = regular.1 := by rw [← h₁]; ring
  rw [h₁, h₂]
  exact log_regular.symm

/-- The class lies in the extended Bloch group. -/
theorem figureEight_mem_blochGroup (p q : ℤ) : figureEight p q ∈ blochGroup := by
  have h : ∀ z : PreBloch.Shape, log (1 - z.1) = -log z.1 →
      PreBlochGroup.symbol ⟨z, 0, 0⟩ ∈ blochGroup := fun z hz => by
    show nu _ = 0
    rw [nu_symbol]
    simp [Flattening.logParam, hz, wedge_self]
  rw [figureEight_eq, figureEight, neg_zero]
  refine sub_mem (h _ ?_) (h _ ?_)
  · rw [log_one_sub_regular.1, log_regular.1]
  · rw [log_one_sub_regular.2, log_regular.2, neg_neg]

/-- The dilogarithms of the two shapes differ by `6 Λ (π/3) i`. -/
theorem dilog_regular_sub : dilog regular.1 - dilog regularInv.1 =
    6 * Hyperbolic.lobachevsky (π / 3) * I := by
  have hπ := Real.pi_pos
  have e₁ : regular.1 = exp ((π / 3 : ℝ) * I) := by
    show exp (π * I / 3) = _
    push_cast
    ring_nf
  have e₂ : regularInv.1 = exp ((-(π / 3) : ℝ) * I) := by
    show exp (-(π * I / 3)) = _
    push_cast
    ring_nf
  have e₃ : regularInv.1 = exp ((5 * π / 3 : ℝ) * I) := by
    rw [e₂, exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have r₁ := dilog_exp_mul_I_re (θ := π / 3) (by positivity) (by linarith)
  have r₃ := dilog_exp_mul_I_re (θ := 5 * π / 3) (by positivity) (by linarith)
  have i₁ := dilog_exp_mul_I_im (π / 3)
  have i₂ := dilog_exp_mul_I_im (-(π / 3))
  rw [← e₁] at r₁ i₁
  rw [← e₃] at r₃
  rw [← e₂, neg_div, Hyperbolic.lobachevsky_neg] at i₂
  rw [show π / 3 / 2 = π / 6 by ring, Hyperbolic.lobachevsky_pi_div_six] at i₁ i₂
  apply Complex.ext
  · rw [sub_re, r₁, r₃]
    simp
    ring
  · rw [sub_im, i₁, i₂]
    simp
    ring

/-- The extended Rogers dilogarithm of the class is `i` times the volume `6 Λ (π/3)` of the
figure-eight knot complement. -/
theorem rogersHom_figureEight (p q : ℤ) : ChernSimons.rogersHom (figureEight p q) =
    ((6 * Hyperbolic.lobachevsky (π / 3) * I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) := by
  rw [figureEight_eq, figureEight, neg_zero, map_sub, ChernSimons.rogersHom_symbol,
    ChernSimons.rogersHom_symbol, FiniteTypeFoundations.extendedRogers,
    FiniteTypeFoundations.extendedRogers, ← QuotientAddGroup.mk_sub, ← dilog_regular_sub]
  congr 1
  rw [log_one_sub_regular.1, log_one_sub_regular.2, log_regular.1, log_regular.2]
  push_cast
  ring

/-- The class has infinite order. -/
theorem zsmul_figureEight_ne_zero (p q : ℤ) {n : ℤ} (hn : n ≠ 0) : n • figureEight p q ≠ 0 := by
  intro h
  have h₁ := congrArg ChernSimons.rogersHom h
  rw [map_zsmul, rogersHom_figureEight, map_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h₁
  obtain ⟨k, hk⟩ := h₁
  have h₂ := congrArg im hk
  rw [zsmul_eq_mul, zsmul_eq_mul, ← ofReal_pow, ← ofReal_intCast, ← ofReal_intCast, ← ofReal_mul,
    ofReal_im, im_ofReal_mul] at h₂
  simp only [mul_im, I_im, I_re, mul_one, mul_zero, add_zero] at h₂
  have h₃ := Hyperbolic.lobachevsky_pi_div_three_bounds.1
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h₄ : (6 * Hyperbolic.lobachevsky (π / 3) : ℂ).re = 6 * Hyperbolic.lobachevsky (π / 3) := by
    simp
  rw [h₄] at h₂
  have : Hyperbolic.lobachevsky (π / 3) = 0 := by
    simpa [hn'] using h₂.symm
  linarith

end FurtherTheory.FlattenedBlochGroup

end
