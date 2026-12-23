import Canon.Lemmas.Hecke.Seminormal.Formal
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unitary seminormal coefficients at a root of unity

Let `q = exp (2 π i / l)`. A residue `a` modulo `l` has the phase `u a = q ^ a`. For two distinct
residues the diagonal coefficient of a crossing is `(q - 1) u b / (u b - u a)` and the
off-diagonal one is `exp (π i / l)` times the root of what is missing to unit length. With these
coefficients the exchange operators on words of residues satisfy the quadratic and the braid
relation at letters that are distinct, and their two-by-two blocks are unitary.

## Main results

* `HeckeAlgebraB.Bead.off_mul_off`: the square of the off-diagonal coefficient.
* `HeckeAlgebraB.Bead.conj_diag`, `HeckeAlgebraB.Bead.conj_off`: the adjoint of a block is its
  inverse.
* `HeckeAlgebraB.Bead.op_quadratic`, `HeckeAlgebraB.Bead.op_braid`: the relations on words.
-/

open scoped ComplexConjugate

namespace HeckeAlgebraB

namespace Bead

open Seminormal TensorRep

variable {l : ℕ} [NeZero l]

/-- The phase of a residue: `exp (2 π i a / l)`. -/
noncomputable def phase (a : ZMod l) : ℂ := (ZMod.toCircle a : ℂ)

/-- The parameter `exp (2 π i / l)`. -/
noncomputable def root (l : ℕ) [NeZero l] : ℂ := phase (1 : ZMod l)

/-- The square root `exp (π i / l)` of the parameter. -/
noncomputable def half (l : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / l)

/-- The diagonal coefficient of a crossing of two residues. -/
noncomputable def diag (a b : ZMod l) : ℂ := (root l - 1) * phase b / (phase b - phase a)

/-- The off-diagonal coefficient of a crossing of two residues. -/
noncomputable def off (a b : ZMod l) : ℂ :=
  half l * ((Real.sqrt (1 - ‖diag a b‖ ^ 2) : ℝ) : ℂ)

/-- The phase of a sum is the product of the phases. -/
theorem phase_add (a b : ZMod l) : phase (a + b) = phase a * phase b := by
  simp [phase, AddChar.map_add_eq_mul]

/-- The phase of `0` is `1`. -/
@[simp] theorem phase_zero : phase (0 : ZMod l) = 1 := by simp [phase]

/-- A phase has length one. -/
@[simp] theorem norm_phase (a : ZMod l) : ‖phase a‖ = 1 := Circle.norm_coe _

/-- A phase is not zero. -/
theorem phase_ne_zero (a : ZMod l) : phase a ≠ 0 := norm_pos_iff.1 (by simp)

/-- The phase of the next residue is `q` times the phase. -/
theorem phase_add_one (a : ZMod l) : phase (a + 1) = root l * phase a := by
  rw [phase_add, mul_comm, root]

/-- Distinct residues have distinct phases. -/
theorem phase_injective : Function.Injective (phase : ZMod l → ℂ) := fun _ _ h =>
  ZMod.injective_toCircle (Subtype.ext h)

/-- The difference of the phases of two distinct residues is not zero. -/
theorem phase_sub_ne_zero {a b : ZMod l} (h : a ≠ b) : phase a - phase b ≠ 0 :=
  sub_ne_zero.2 (phase_injective.ne h)

/-- The conjugate of a phase is its inverse. -/
theorem conj_phase (a : ZMod l) : conj (phase a) = (phase a)⁻¹ :=
  (Complex.inv_eq_conj (norm_phase a)).symm

/-- The parameter as an exponential. -/
theorem root_eq_exp : root l = Complex.exp (2 * Real.pi * Complex.I / l) := by
  have h := ZMod.toCircle_intCast (N := l) 1
  simpa [root, phase] using h

/-- The parameter is the square of its square root. -/
theorem half_mul_half : half l * half l = root l := by
  rw [root_eq_exp, half, ← Complex.exp_add]
  congr 1
  ring

omit [NeZero l] in
/-- The square root of the parameter is not zero. -/
theorem half_ne_zero : half l ≠ 0 := Complex.exp_ne_zero _

omit [NeZero l] in
/-- The conjugate of the square root is its inverse. -/
theorem conj_half : conj (half l) = (half l)⁻¹ := by
  rw [half, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, neg_div]

/-- The parameter is not zero. -/
theorem root_ne_zero : root l ≠ 0 := phase_ne_zero 1

/-- The parameter differs from one once there are two residues. -/
theorem root_ne_one (hl : 2 ≤ l) : root l ≠ 1 := by
  have : Fact (1 < l) := ⟨hl⟩
  rw [← phase_zero (l := l)]
  exact phase_injective.ne one_ne_zero

/-- The phase less one has length twice the sine of half the angle. -/
theorem norm_phase_sub_one (a : ZMod l) :
    ‖phase a - 1‖ = 2 * Real.sin (Real.pi * a.val / l) := by
  have h : phase a = Complex.exp (Complex.I * ((2 * Real.pi * a.val / l : ℝ) : ℂ)) := by
    rw [phase, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show (2 * Real.pi * a.val / l) / 2 = Real.pi * a.val / l by ring, abs_of_nonneg]
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hv : (a.val : ℝ) ≤ l := by exact_mod_cast (ZMod.val_lt a).le
  refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
  rw [div_le_iff₀ hl]
  exact mul_le_mul_of_nonneg_left hv Real.pi_pos.le

/-- Among the phases other than one the parameter is nearest to one. -/
theorem norm_root_sub_one_le {d : ZMod l} (hd : d ≠ 0) : ‖root l - 1‖ ≤ ‖phase d - 1‖ := by
  have h1 : d.val ≠ 0 := fun h => hd ((ZMod.val_eq_zero d).1 h)
  have h2 : d.val < l := ZMod.val_lt d
  have hl : 2 ≤ l := by omega
  have : Fact (1 < l) := ⟨hl⟩
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  rw [root, norm_phase_sub_one, norm_phase_sub_one, ZMod.val_one, Nat.cast_one, mul_one]
  gcongr
  set θ := Real.pi / l
  have hθ : 0 < θ := by positivity
  have hπ : θ * l = Real.pi := div_mul_cancel₀ _ (by linarith)
  have hv1 : (1 : ℝ) ≤ d.val := by exact_mod_cast Nat.pos_of_ne_zero h1
  have hv2 : (d.val : ℝ) + 1 ≤ l := by exact_mod_cast h2
  rw [show Real.pi * d.val / l = θ * d.val by ring]
  have hlow : θ ≤ θ * d.val := le_mul_of_one_le_right hθ.le hv1
  have hhigh : θ * d.val + θ ≤ Real.pi := by
    rw [← hπ]
    nlinarith
  rcases le_total (θ * d.val) (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hlow
  · rw [← Real.sin_pi_sub (θ * d.val)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The diagonal coefficient has length at most one. -/
theorem norm_diag_le_one {a b : ZMod l} (h : a ≠ b) : ‖diag a b‖ ≤ 1 := by
  have hb : phase b - phase a = phase a * (phase (b - a) - 1) := by
    rw [mul_sub, ← phase_add, add_sub_cancel, mul_one]
  rw [diag, norm_div, norm_mul, norm_phase, mul_one, hb, norm_mul, norm_phase, one_mul]
  exact div_le_one_of_le₀ (norm_root_sub_one_le (sub_ne_zero.2 h.symm)) (norm_nonneg _)

/-- The two diagonal coefficients of a pair add up to `q - 1`. -/
theorem diag_add_diag {a b : ZMod l} (h : a ≠ b) : diag a b + diag b a = root l - 1 := by
  have h1 := phase_sub_ne_zero h.symm
  have h2 := phase_sub_ne_zero h
  unfold diag
  field_simp
  ring

/-- The adjoint of the diagonal coefficient is that of the inverse crossing. -/
theorem conj_diag {a b : ZMod l} (h : a ≠ b) :
    conj (diag a b) = (diag a b - (root l - 1)) / root l := by
  have h1 := phase_sub_ne_zero h.symm
  have h2 := phase_sub_ne_zero h
  have ha := phase_ne_zero a
  have hb := phase_ne_zero b
  have hq := root_ne_zero (l := l)
  have hqc : conj (root l) = (root l)⁻¹ := conj_phase 1
  rw [diag]
  simp only [map_div₀, map_mul, map_sub, map_one, hqc, conj_phase]
  field_simp
  ring

/-- The off-diagonal coefficient is symmetric. -/
theorem off_comm {a b : ZMod l} (h : a ≠ b) : off a b = off b a := by
  have hn : ‖diag a b‖ = ‖diag b a‖ := by
    have h' : diag b a = -(root l * conj (diag a b)) := by
      rw [conj_diag h, mul_div_cancel₀ _ root_ne_zero]
      linear_combination diag_add_diag h
    rw [h', norm_neg, norm_mul, Complex.norm_conj, root, norm_phase, one_mul]
  rw [off, off, hn]

/-- The square of the off-diagonal coefficient. -/
theorem off_mul_off {a b : ZMod l} (h : a ≠ b) :
    off a b * off a b = root l + (root l - 1) * diag a b - diag a b * diag a b := by
  have hs : (0 : ℝ) ≤ 1 - ‖diag a b‖ ^ 2 := by
    have := norm_diag_le_one h
    nlinarith [norm_nonneg (diag a b)]
  have hn : ((‖diag a b‖ ^ 2 : ℝ) : ℂ) = diag a b * conj (diag a b) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [off, mul_mul_mul_comm, half_mul_half, ← Complex.ofReal_mul, Real.mul_self_sqrt hs,
    Complex.ofReal_sub, Complex.ofReal_one, hn, conj_diag h]
  field_simp [root_ne_zero (l := l)]
  ring

/-- The adjoint of the off-diagonal coefficient is that of the inverse crossing. -/
theorem conj_off (a b : ZMod l) : conj (off a b) = off a b / root l := by
  rw [off, map_mul, Complex.conj_ofReal, conj_half, ← half_mul_half]
  field_simp [half_ne_zero (l := l)]

/-- A crossing of a residue and the next one is diagonal, with the value `q`. -/
theorem diag_add_one (hl : 2 ≤ l) (a : ZMod l) : diag a (a + 1) = root l := by
  rw [diag, phase_add_one]
  have := root_ne_one hl
  have := phase_ne_zero a
  field_simp [sub_ne_zero.2 (root_ne_one hl)]

/-- A crossing of a residue and the one before is diagonal, with the value `-1`. -/
theorem diag_add_one_left (hl : 2 ≤ l) (a : ZMod l) : diag (a + 1) a = -1 := by
  rw [diag, phase_add_one, show phase a - root l * phase a = (root l - 1) * -phase a by ring,
    mul_div_mul_left _ _ (sub_ne_zero.2 (root_ne_one hl)), div_neg, div_self (phase_ne_zero a)]

/-- Adjacent residues are not exchanged. -/
theorem off_eq_zero_of_adjacent (hl : 2 ≤ l) {a b : ZMod l} (h : b = a + 1 ∨ a = b + 1) :
    off a b = 0 := by
  have hd : ‖diag a b‖ = 1 := by
    rcases h with rfl | rfl
    · rw [diag_add_one hl, root, norm_phase]
    · rw [diag_add_one_left hl, norm_neg, norm_one]
  simp [off, hd]

/-- Residues that differ by at least two in both directions are exchanged. -/
theorem off_ne_zero {a b : ZMod l} (hab : a ≠ b) (h₁ : b ≠ a + 1) (h₂ : a ≠ b + 1) :
    off a b ≠ 0 := by
  intro h0
  have hsq := off_mul_off hab
  rw [h0, zero_mul] at hsq
  have hf : (diag a b - root l) * (diag a b + 1) = 0 := by linear_combination hsq
  have h3 := phase_sub_ne_zero hab.symm
  rcases mul_eq_zero.1 hf with h' | h'
  · apply h₁
    apply phase_injective
    rw [phase_add_one]
    rw [diag, sub_eq_zero, div_eq_iff h3] at h'
    linear_combination -h'
  · apply h₂
    apply phase_injective
    rw [phase_add_one]
    rw [diag, add_eq_zero_iff_eq_neg, div_eq_iff h3] at h'
    linear_combination -h'

variable {P : Type*} [DecidableEq P]

/-- The crossing of two positions on words of residues. -/
noncomputable def op (s t : P) : ((P → ZMod l) →₀ ℂ) →ₗ[ℂ] ((P → ZMod l) →₀ ℂ) :=
  xop diag off s t

/-- The quadratic relation on a word with two distinct residues. -/
theorem op_quadratic (s t : P) (f : P → ZMod l) (h : f s ≠ f t) :
    op s t (op s t (bas f)) = (root l - 1) • op s t (bas f) + root l • bas f := by
  refine xop_quadratic_bas _ _ _ _ s t f ?_ ?_
  · rw [← off_comm h, off_mul_off h]
    ring
  · rw [diag_add_diag h]
    ring

/-- The three identities between diagonal coefficients behind the braid relation. -/
theorem diag_identities {x y z : ZMod l} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    diag x y * diag y z + diag x z * diag y x = diag y z * diag x z ∧
      diag x y * diag x z = diag y z * diag x y + diag x z * diag z y := by
  have h1 := phase_sub_ne_zero hxy
  have h2 := phase_sub_ne_zero hxy.symm
  have h3 := phase_sub_ne_zero hyz
  have h4 := phase_sub_ne_zero hyz.symm
  have h5 := phase_sub_ne_zero hxz.symm
  constructor <;>
  · unfold diag
    field_simp
    ring

/-- The braid relation on a word with three distinct residues. -/
theorem op_braid {s t p : P} (hst : s ≠ t) (hsp : s ≠ p) (htp : t ≠ p) (f : P → ZMod l)
    (hxy : f s ≠ f t) (hyz : f t ≠ f p) (hxz : f s ≠ f p) :
    op s t (op t p (op s t (bas f))) = op t p (op s t (op t p (bas f))) := by
  obtain ⟨h1, h2⟩ := diag_identities hxy hyz hxz
  refine xop_braid_bas _ _ hst hsp htp f ?_ ?_ ?_
  · have e1 := off_mul_off hxy
    have e2 := off_mul_off hyz
    rw [← off_comm hxy, ← off_comm hyz]
    have key : diag (f s) (f t) * diag (f s) (f t) * diag (f t) (f p) +
        (root l + (root l - 1) * diag (f s) (f t) - diag (f s) (f t) * diag (f s) (f t)) *
          diag (f s) (f p) =
        diag (f t) (f p) * diag (f t) (f p) * diag (f s) (f t) +
        (root l + (root l - 1) * diag (f t) (f p) - diag (f t) (f p) * diag (f t) (f p)) *
          diag (f s) (f p) := by
      have h3 := phase_sub_ne_zero hxy.symm
      have h4 := phase_sub_ne_zero hyz.symm
      have h5 := phase_sub_ne_zero hxz.symm
      unfold diag
      field_simp
      ring
    linear_combination key + diag (f s) (f p) * e1 - diag (f s) (f p) * e2
  · linear_combination off (f s) (f t) * h1
  · linear_combination off (f t) (f p) * h2

end Bead

end HeckeAlgebraB
