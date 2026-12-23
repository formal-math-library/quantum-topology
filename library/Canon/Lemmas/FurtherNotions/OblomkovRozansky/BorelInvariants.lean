/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Setting
import Mathlib.Analysis.Complex.Liouville

/-!
# Functions on `GL n` that are invariant under the Borel subgroup

A function on `GL n ℂ` that is holomorphic along holomorphic curves and invariant under right
multiplication by upper triangular matrices is constant: it is constant along the projective lines
in the flag variety.

## Main results

* `FurtherNotions.OblomkovRozansky.apply_eq_of_borel_invariant`: invariant functions are constant.
* `FurtherNotions.OblomkovRozansky.eq_zero_of_conj_strict`: a matrix whose conjugates are all strictly
  upper triangular vanishes.
-/

noncomputable section

open Matrix MatrixFactorization Filter Topology

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The matrix `1 + t E_{ij}`, `i ≠ j`, as an invertible matrix. -/
def elementaryUnit (i j : Fin n) (h : i ≠ j) (t : ℂ) : GL (Fin n) ℂ :=
  ⟨transvection i j t, transvection i j (-t),
    by rw [transvection_mul_transvection_same _ _ h]; simp,
    by rw [transvection_mul_transvection_same _ _ h]; simp⟩

/-- A curve of invertible matrices is holomorphic when its entries are. -/
def IsHolomorphicCurve (γ : ℂ → GL (Fin n) ℂ) : Prop :=
  ∀ i j, Differentiable ℂ fun t => (γ t).val i j

theorem IsHolomorphicCurve.mul {γ δ : ℂ → GL (Fin n) ℂ} (hγ : IsHolomorphicCurve γ)
    (hδ : IsHolomorphicCurve δ) : IsHolomorphicCurve fun t => γ t * δ t := fun i j => by
  simp only [Units.val_mul, Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ => (hγ i k).mul (hδ k j)

theorem isHolomorphicCurve_const (g : GL (Fin n) ℂ) : IsHolomorphicCurve fun _ => g := fun _ _ =>
  differentiable_const _

theorem isHolomorphicCurve_elementaryUnit (i j : Fin n) (h : i ≠ j) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : IsHolomorphicCurve fun t => elementaryUnit i j h (f t) :=
  fun p q => by
    simp only [elementaryUnit, transvection, Matrix.add_apply, Matrix.single_apply]
    split_ifs
    · exact (differentiable_const _).add hf
    · exact (differentiable_const _).add (differentiable_const _)

/-- For `t ≠ 0` the lower triangular matrix `1 + t E_{ij}`, `j < i`, is a product of
`(1 + (t⁻¹ - 1) E_{ji}) (1 + E_{ij})` and an upper triangular matrix. -/
theorem exists_borel_mul_eq {i j : Fin n} (h : j < i) {t : ℂ} (ht : t ≠ 0) :
    ∃ b : borelSubgroup n, elementaryUnit i j h.ne' t =
      elementaryUnit j i h.ne (t⁻¹ - 1) * elementaryUnit i j h.ne' 1 * b := by
  refine ⟨⟨(elementaryUnit i j h.ne' 1)⁻¹ * ((elementaryUnit j i h.ne (t⁻¹ - 1))⁻¹ *
    elementaryUnit i j h.ne' t), fun p q hpq => ?_⟩, by simp [mul_assoc]⟩
  have hqp : q < p := hpq
  show (transvection i j (-1) * (transvection j i (-(t⁻¹ - 1)) * transvection i j t) :
    Matrix (Fin n) (Fin n) ℂ) p q = 0
  by_cases hpi : p = i
  · subst hpi
    rw [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ h.ne',
      transvection_mul_apply_same]
    by_cases hqj : q = j
    · subst hqj
      simp [transvection, h.ne']
      field_simp
      ring
    · simp [transvection, hqp.ne', Ne.symm hqj]
  · rw [transvection_mul_apply_of_ne _ _ _ _ hpi]
    by_cases hpj : p = j
    · subst hpj
      rw [transvection_mul_apply_same]
      simp [transvection, hqp.ne', (hqp.trans h).ne', h.ne']
    · rw [transvection_mul_apply_of_ne _ _ _ _ hpj]
      simp [transvection, hqp.ne', Ne.symm hpi]

/-- A function that is holomorphic along holomorphic curves and invariant under right
multiplication by upper triangular matrices is invariant under `1 + t E_{ij}` with `j < i`. -/
theorem apply_mul_elementaryUnit {f : GL (Fin n) ℂ → ℂ}
    (hf : ∀ γ, IsHolomorphicCurve γ → Differentiable ℂ fun t => f (γ t))
    (hB : ∀ g (b : borelSubgroup n), f (g * b) = f g) {i j : Fin n} (h : j < i) (t : ℂ)
    (g : GL (Fin n) ℂ) : f (g * elementaryUnit i j h.ne' t) = f g := by
  have hF : Differentiable ℂ fun t => f (g * elementaryUnit i j h.ne' t) :=
    hf _ ((isHolomorphicCurve_const g).mul
      (isHolomorphicCurve_elementaryUnit i j h.ne' differentiable_id))
  have hH : Differentiable ℂ fun s =>
      f (g * (elementaryUnit j i h.ne (s - 1) * elementaryUnit i j h.ne' 1)) :=
    hf _ ((isHolomorphicCurve_const g).mul
      ((isHolomorphicCurve_elementaryUnit j i h.ne (differentiable_id.sub_const 1)).mul
        (isHolomorphicCurve_const _)))
  have hlim : Tendsto (fun t => f (g * elementaryUnit i j h.ne' t)) (cocompact ℂ)
      (𝓝 (f (g * (elementaryUnit j i h.ne (0 - 1) * elementaryUnit i j h.ne' 1)))) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine ((hH.continuous.tendsto 0).comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with t ht
    obtain ⟨b, hb⟩ := exists_borel_mul_eq h ht
    rw [hb, ← mul_assoc, hB]
    rfl
  rw [hF.apply_eq_of_tendsto_cocompact t hlim, ← hF.apply_eq_of_tendsto_cocompact 0 hlim]
  congr 1
  refine mul_eq_left.2 (Units.ext ?_)
  simp [elementaryUnit]

/-- A function on `GL n ℂ` that is holomorphic along holomorphic curves and invariant under right
multiplication by upper triangular matrices is constant. -/
theorem apply_eq_of_borel_invariant {f : GL (Fin n) ℂ → ℂ}
    (hf : ∀ γ, IsHolomorphicCurve γ → Differentiable ℂ fun t => f (γ t))
    (hB : ∀ g (b : borelSubgroup n), f (g * b) = f g) (g g' : GL (Fin n) ℂ) : f g = f g' := by
  suffices ∀ h g : GL (Fin n) ℂ, f (g * h) = f g by
    rw [← this (g⁻¹ * g') g, mul_inv_cancel_left]
  intro h
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ h : GL (Fin n) ℂ, h.val = M → ∀ g, f (g * h) = f g) h.val
    ((isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero (fun D _ h hh g => ?_) (fun t h hh g => ?_)
    (fun A B hA hB' ihA ihB h hh g => ?_) h rfl
  · exact hB g ⟨h, fun p q hpq => by rw [hh]; exact blockTriangular_diagonal D hpq⟩
  · rcases lt_or_gt_of_ne t.hij with hij | hij
    · refine hB g ⟨h, fun p q hpq => ?_⟩
      have : h = borelTransvection t.i t.j hij t.c := Units.ext hh
      rw [this]
      exact (borelTransvection t.i t.j hij t.c).2 hpq
    · have : h = elementaryUnit t.i t.j hij.ne' t.c := Units.ext hh
      rw [this]
      exact apply_mul_elementaryUnit hf hB hij t.c g
  · have : h = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB' :=
      Units.ext hh
    rw [this, ← mul_assoc, ihB _ rfl, ihA _ rfl]

/-- A matrix whose conjugates are all strictly upper triangular vanishes. -/
theorem eq_zero_of_conj_strict {N : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ (g : GL (Fin n) ℂ) (i j : Fin n), j ≤ i → ((g⁻¹).val * N * g.val) i j = 0) : N = 0 := by
  have h₁ : ∀ i j, j ≤ i → N i j = 0 := fun i j hij => by simpa using h 1 i j hij
  ext i j
  rcases le_or_gt j i with hij | hij
  · exact h₁ i j hij
  · have := h (elementaryUnit j i hij.ne' 1) j i hij.le
    rw [show (elementaryUnit j i hij.ne' 1).val = transvection j i 1 from rfl,
      show ((elementaryUnit j i hij.ne' 1)⁻¹).val = transvection j i (-1) from rfl,
      mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same,
      h₁ j i hij.le, h₁ i i le_rfl, h₁ j j le_rfl] at this
    simpa using this

end FurtherNotions.OblomkovRozansky
