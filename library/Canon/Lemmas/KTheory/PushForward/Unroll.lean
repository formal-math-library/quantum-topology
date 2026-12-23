/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.HalfPlanes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The plane as a half plane in polar coordinates

The map `t + i θ ↦ exp (t + i arctan θ)` of the plane onto a half plane is joined to the identity by
open embeddings.

## Main definitions

* `KTheory.HalfPlanes.unroll`: the isotopy.

## Main results

* `KTheory.HalfPlanes.isOpenEmbedding_unroll`: it consists of open embeddings.
* `KTheory.HalfPlanes.isOpenEmbedding_of_family`: the members of a family of open embeddings.
-/

noncomputable section

open Set Topology unitInterval

namespace KTheory.HalfPlanes

variable {S : Type*} [TopologicalSpace S]

/-- A map of the plane that is increasing in the real part, with parameters. -/
theorem isOpenEmbedding_re {g : ℝ × S → ℝ → ℝ} (hg : Continuous fun p : (ℝ × S) × ℝ => g p.1 p.2)
    (hm : ∀ s, StrictMono (g s)) :
    IsOpenEmbedding fun q : ℂ × S => ((⟨g (q.1.im, q.2) q.1.re, q.1.im⟩ : ℂ), q.2) := by
  let e : ℂ × S ≃ₜ ℝ × (ℝ × S) :=
    { toFun := fun q => (q.1.re, (q.1.im, q.2))
      invFun := fun p => (⟨p.1, p.2.1⟩, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_complex continuous_fst continuous_snd.fst).prodMk
        continuous_snd.snd }
  exact e.symm.isOpenEmbedding.comp ((isOpenEmbedding_of_strictMono hg hm).comp e.isOpenEmbedding)

/-- A map of the plane that is increasing in the imaginary part, with parameters. -/
theorem isOpenEmbedding_im {g : ℝ × S → ℝ → ℝ} (hg : Continuous fun p : (ℝ × S) × ℝ => g p.1 p.2)
    (hm : ∀ s, StrictMono (g s)) :
    IsOpenEmbedding fun q : ℂ × S => ((⟨q.1.re, g (q.1.re, q.2) q.1.im⟩ : ℂ), q.2) := by
  let e : ℂ × S ≃ₜ ℝ × (ℝ × S) :=
    { toFun := fun q => (q.1.im, (q.1.re, q.2))
      invFun := fun p => (⟨p.2.1, p.1⟩, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_complex continuous_snd.fst continuous_fst).prodMk
        continuous_snd.snd }
  exact e.symm.isOpenEmbedding.comp ((isOpenEmbedding_of_strictMono hg hm).comp e.isOpenEmbedding)

/-- The members of a family of open embeddings. -/
theorem isOpenEmbedding_of_family {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : S → X → Y} (hj : IsOpenEmbedding fun q : X × S => (j q.2 q.1, q.2)) (s : S) :
    IsOpenEmbedding (j s) := by
  have hi : Continuous fun x : X => (x, s) := by fun_prop
  refine .of_continuous_injective_isOpenMap (continuous_fst.comp (hj.continuous.comp hi))
    (fun x y h => congrArg Prod.fst (hj.injective (a₁ := (x, s)) (a₂ := (y, s))
      (Prod.ext h rfl))) fun U hU => ?_
  have h : j s '' U =
      (fun y => (y, s)) ⁻¹' ((fun q : X × S => (j q.2 q.1, q.2)) '' (U ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, s), ⟨hx, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨x, s'⟩, hx, h⟩
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨x, hx.1, h₁⟩
  rw [h]
  exact (hj.isOpenMap _ (hU.prod isOpen_univ)).preimage (by fun_prop)

/-- The logarithm of the length of `1 + i b`. -/
def logLength (b : ℝ) : ℝ :=
  Real.log (1 + b ^ 2) / 2

/-- It is continuous. -/
theorem continuous_logLength : Continuous logLength :=
  (Continuous.log (by fun_prop) fun b => by positivity).div_const 2

/-- The plane is joined to the half plane that `t + i θ ↦ exp (t + i arctan θ)` fills. -/
def unroll (s : I) (z : ℂ) : ℂ :=
  ⟨slide true s (z.re - s * logLength z.im), Real.exp (s * (z.re - s * logLength z.im)) * z.im⟩

/-- It begins with the identity. -/
theorem unroll_zero (z : ℂ) : unroll 0 z = z := by
  refine Complex.ext ?_ ?_ <;> simp [unroll, slide_zero]

/-- It ends with the exponential. -/
theorem unroll_one (z : ℂ) :
    unroll 1 z = (Real.exp z.re : ℂ) * Complex.exp (Real.arctan z.im * Complex.I) := by
  have h : 0 < 1 + z.im ^ 2 := by positivity
  have h' : Real.exp (z.re - logLength z.im) = Real.exp z.re * (1 / √(1 + z.im ^ 2)) := by
    rw [logLength, Real.exp_sub, ← Real.log_sqrt h.le, Real.exp_log (Real.sqrt_pos.2 h), one_div,
      div_eq_mul_inv]
  have hs : unroll 1 z = ⟨Real.exp (z.re - logLength z.im),
      Real.exp (z.re - logLength z.im) * z.im⟩ := by
    simp [unroll, slide_one, halfLine]
  rw [hs, h', Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
    Real.sin_arctan]
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul]
    simp [-one_div]
  · rw [Complex.im_ofReal_mul]
    simp [-one_div]
    ring

/-- It consists of open embeddings. -/
theorem isOpenEmbedding_unroll : IsOpenEmbedding fun q : ℂ × I => (unroll q.2 q.1, q.2) := by
  have hl := continuous_logLength
  have h₁ := isOpenEmbedding_re (S := I) (g := fun p a => a - p.2 * logLength p.1) (by fun_prop)
    fun p a b h => sub_lt_sub_right h _
  have h₂ := isOpenEmbedding_im (S := I) (g := fun p b => Real.exp (p.2 * p.1) * b) (by fun_prop)
    fun p a b h => mul_lt_mul_of_pos_left h (Real.exp_pos _)
  have h₃ := isOpenEmbedding_re (S := I) (g := fun p a => slide true p.2 a)
    ((continuous_slide true).comp (continuous_fst.snd.prodMk continuous_snd))
    fun p => strictMono_slide true p.2
  exact h₃.comp (h₂.comp h₁)

end KTheory.HalfPlanes
