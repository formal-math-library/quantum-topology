/-
Flattenings of the regular ideal tetrahedron and of a flat one, and a gluing of a lens space.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# Flattened tetrahedra of two shapes

The regular ideal tetrahedron has the shape `ω = exp (π i / 3)`, and its log-parameters are integer
multiples of `π i / 3`.  The flat tetrahedron of shape `2` solves the equations of the lens space
`L(4, 1)` less a point, glued from one tetrahedron.

## Main definitions

* `FurtherNotions.regular`, `FurtherNotions.conjugate`, `FurtherNotions.flat`: the flattened tetrahedra.
* `FurtherNotions.lens`: the lens space.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra FlattenedBloch
open TuraevViro.GluedTetrahedra.FigureEightCusp (ω ω_ne)
open scoped Real

namespace FurtherNotions

/-- A flattening of the regular ideal tetrahedron. -/
def regular (p q : ℤ) : Flattening :=
  ⟨⟨ω, ω_ne.1, ω_ne.2.1⟩, p, q⟩

theorem eq_regular {F : Flattening} (h : F.z.1 = ω) : F = regular F.p F.q := by
  obtain ⟨⟨z, hz⟩, p, q⟩ := F
  subst h
  rfl

theorem ω_eq_exp : ω = Complex.exp (π * Complex.I / 3) := by
  rw [show (π : ℂ) * Complex.I / 3 = ((π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;> simp [ω]

/-- The log-parameters of a flattened regular tetrahedron are multiples of `π i / 3`. -/
theorem logParam_regular (p q : ℤ) (j : Fin 3) : (regular p q).logParam j =
    ((![1 + 3 * p, 1 + 3 * q, -2 - 3 * p - 3 * q] j : ℤ) : ℂ) * (π * Complex.I / 3) := by
  have hπ := Real.pi_pos
  have l₀ : Complex.log ω = π * Complex.I / 3 := by
    rw [ω_eq_exp]
    exact Complex.log_exp (by simp; linarith) (by simp; linarith)
  have l₁ : Complex.log (1 - ω) = -(π : ℂ) * Complex.I / 3 := by
    have h : 1 - ω = Complex.exp (-(π : ℂ) * Complex.I / 3) := by
      rw [show -(π : ℂ) * Complex.I / 3 = ((-(π / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      apply Complex.ext <;> simp [ω]
      norm_num
    rw [h]
    exact Complex.log_exp (by simp; linarith) (by simp; linarith)
  fin_cases j <;> simp [Flattening.logParam, regular, l₀, l₁] <;> ring

/-- A flattening of the regular ideal tetrahedron with the other orientation. -/
def conjugate (p q : ℤ) : Flattening :=
  ⟨⟨1 - ω, sub_ne_zero.2 ω_ne.2.1.symm, fun h => ω_ne.1 (by linear_combination -h)⟩, p, q⟩

theorem logParam_conjugate (p q : ℤ) (j : Fin 3) : (conjugate p q).logParam j =
    ((![1 - 3 * p, 1 - 3 * q, -2 + 3 * p + 3 * q] j : ℤ) : ℂ) * (-(π * Complex.I / 3)) := by
  have h₀ := logParam_regular 0 0 0
  have h₁ := logParam_regular 0 0 1
  simp [Flattening.logParam, regular] at h₀ h₁
  fin_cases j <;> simp [Flattening.logParam, conjugate, h₀]
  · linear_combination -h₁
  · ring
  · linear_combination h₁

/-- A flattening of the flat tetrahedron of shape `2`. -/
def flat (p q : ℤ) : Flattening :=
  ⟨⟨2, two_ne_zero, by norm_num⟩, p, q⟩

theorem eq_flat {F : Flattening} (h : F.z.1 = 2) : F = flat F.p F.q := by
  obtain ⟨⟨z, hz⟩, p, q⟩ := F
  subst h
  rfl

/-- The log-parameters of the flat tetrahedron. -/
theorem logParam_flat (p q : ℤ) : (flat p q).logParam =
    ![Complex.log 2 + p * (π * Complex.I), (q - 1) * (π * Complex.I),
      -Complex.log 2 - (p + q - 1) * (π * Complex.I)] := by
  funext j
  have h : Complex.log (1 - 2) = π * Complex.I := by norm_num [Complex.log_neg_one]
  fin_cases j <;> simp [flat, Flattening.logParam, h] <;> ring

/-- The two pairs of faces of a tetrahedron: `0` with `1` and `2` with `3`. -/
def lensSide : Bool × Bool ≃ Unit × Fin 4 where
  toFun x := ((), if x.1 then if x.2 then 3 else 2 else if x.2 then 1 else 0)
  invFun y := ![(false, false), (false, true), (true, false), (true, true)] y.2
  left_inv := by decide
  right_inv := by decide

/-- The lens space `L(4, 1)` without a point: one ideal tetrahedron, with its face `0` glued to `1`
and `2` to `3` by the rotation `b ↦ b + 1` of the vertices. -/
abbrev lens : GluedTetrahedra (GluedSpace lensSide (fun _ => finRotate 4) fun _ _ => True) where
  Tet := Unit
  Face := Bool
  side := lensSide
  perm _ := finRotate 4
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing is an oriented ideal triangulation. -/
theorem isOrientedIdeal_lens : lens.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, by decide +kernel⟩

end FurtherNotions

end
