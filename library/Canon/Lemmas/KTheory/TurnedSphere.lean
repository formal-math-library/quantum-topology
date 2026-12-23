/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Mathlib.Analysis.Complex.Circle

/-!
# The sphere with its rotations about an axis

The circle turns the unit sphere of `ℂ × ℝ` about an axis.  The stereographic projection identifies
the complement of a pole with the standard representation `ℂ`.

## Main definitions

* `KTheory.turnedSphere`: the sphere.
* `KTheory.stereographic`: the inverse of the stereographic projection.

## Main results

* `KTheory.isOpenEmbedding_stereographic`: it is an open embedding.
-/

noncomputable section

open Topology

namespace KTheory

/-- The unit sphere in `ℂ × ℝ`, which the circle turns about its axis. -/
def turnedSphere : SubMulAction Circle (ℂ × WithTrivialAction Circle ℝ) where
  carrier := {p | Complex.normSq p.1 + p.2.out ^ 2 = 1}
  smul_mem' g p hp := by
    have h : Complex.normSq (g • p.1) = Complex.normSq p.1 := by
      rw [Circle.smul_def, smul_eq_mul, map_mul, Circle.normSq_coe, one_mul]
    exact (congrArg (· + p.2.out ^ 2) h).trans hp

/-- The inverse of the stereographic projection from the south pole. -/
def stereographic : EquivariantMap Circle ℂ turnedSphere :=
  ⟨⟨fun v => ⟨((2 / (1 + Complex.normSq v) : ℝ) • v,
      .mk ((1 - Complex.normSq v) / (1 + Complex.normSq v))), by
        have h : (1 + Complex.normSq v) ≠ 0 := (by linarith [Complex.normSq_nonneg v] :
          0 < 1 + Complex.normSq v).ne'
        show Complex.normSq ((2 / (1 + Complex.normSq v) : ℝ) • v) +
          ((1 - Complex.normSq v) / (1 + Complex.normSq v)) ^ 2 = 1
        rw [Complex.real_smul, map_mul, Complex.normSq_ofReal]
        field_simp
        ring⟩, by
      have h : ∀ v, (1 + Complex.normSq v) ≠ 0 := fun v => (by linarith [Complex.normSq_nonneg v] :
        0 < 1 + Complex.normSq v).ne'
      have hc := Complex.continuous_normSq
      exact Continuous.subtype_mk (((continuous_const.div (continuous_const.add hc) h).smul
        continuous_id).prodMk ((continuous_const.sub hc).div (continuous_const.add hc) h)) _⟩,
    fun g v => by
      have h : Complex.normSq (g • v) = Complex.normSq v := by
        rw [Circle.smul_def, smul_eq_mul, map_mul, Circle.normSq_coe, one_mul]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · show (2 / (1 + Complex.normSq (g • v)) : ℝ) • g • v =
          g • (2 / (1 + Complex.normSq v) : ℝ) • v
        rw [h, smul_comm]
      · show (1 - Complex.normSq (g • v)) / (1 + Complex.normSq (g • v)) = _
        rw [h]
        rfl⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_stereographic : IsOpenEmbedding stereographic.1 := by
  have hp : ∀ v, 0 < 1 + Complex.normSq v := fun v => by linarith [Complex.normSq_nonneg v]
  let e : OpenPartialHomeomorph ℂ turnedSphere :=
    { toFun := stereographic.1
      invFun := fun p => ((1 + p.1.2.out)⁻¹ : ℝ) • p.1.1
      source := Set.univ
      target := {p | -1 < p.1.2.out}
      map_source' := fun v _ => by
        show -1 < (1 - Complex.normSq v) / (1 + Complex.normSq v)
        rw [lt_div_iff₀ (hp v)]
        linarith
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun v _ => by
        show ((1 + (1 - Complex.normSq v) / (1 + Complex.normSq v))⁻¹ : ℝ) •
          (2 / (1 + Complex.normSq v) : ℝ) • v = v
        have := (hp v).ne'
        rw [smul_smul]
        have h : (1 + (1 - Complex.normSq v) / (1 + Complex.normSq v))⁻¹ *
            (2 / (1 + Complex.normSq v)) = 1 := by
          field_simp
          ring
        rw [h, one_smul]
      right_inv' := fun p ht => by
        have hs : 0 < 1 + p.1.2.out := by linarith [show -1 < p.1.2.out from ht]
        have h1 := hs.ne'
        have hp : Complex.normSq p.1.1 + p.1.2.out ^ 2 = 1 := p.2
        have hn : Complex.normSq p.1.1 = (1 - p.1.2.out) * (1 + p.1.2.out) := by
          linear_combination hp
        have h : Complex.normSq (((1 + p.1.2.out)⁻¹ : ℝ) • p.1.1) =
            (1 - p.1.2.out) / (1 + p.1.2.out) := by
          rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, hn]
          field_simp
        have h' : 1 + (1 - p.1.2.out) / (1 + p.1.2.out) = 2 / (1 + p.1.2.out) := by
          field_simp
          ring
        refine Subtype.ext (Prod.ext ?_ ?_)
        · show (2 / (1 + Complex.normSq (((1 + p.1.2.out)⁻¹ : ℝ) • p.1.1)) : ℝ) •
            ((1 + p.1.2.out)⁻¹ : ℝ) • p.1.1 = p.1.1
          rw [h, h', smul_smul, show 2 / (2 / (1 + p.1.2.out)) * (1 + p.1.2.out)⁻¹ = 1 by
            field_simp, one_smul]
        · show (1 - Complex.normSq (((1 + p.1.2.out)⁻¹ : ℝ) • p.1.1)) /
            (1 + Complex.normSq (((1 + p.1.2.out)⁻¹ : ℝ) • p.1.1)) = p.1.2.out
          rw [h, h']
          field_simp
          ring
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
      continuousOn_toFun := stereographic.1.continuous.continuousOn
      continuousOn_invFun := by
        have hc : Continuous fun p : turnedSphere => 1 + p.1.2.out :=
          continuous_const.add (continuous_snd.comp continuous_subtype_val)
        exact (hc.continuousOn.inv₀ fun p hp => (by linarith [show -1 < p.1.2.out from hp] :
          0 < 1 + p.1.2.out).ne').smul (continuous_fst.comp continuous_subtype_val).continuousOn }
  exact e.isOpenEmbedding rfl

end KTheory
