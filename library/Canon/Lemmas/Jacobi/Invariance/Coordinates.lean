/-
The coordinates of a configuration, named by the half-edges.
-/
import Canon.Lemmas.Jacobi.Compactification.KnotForm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The coordinates of a configuration

The coordinates of a configuration of `t` vertices and `s` legs stand at the half-edges; reading
them off is a linear equivalence that keeps the Lebesgue measure.

## Main definitions

* `Jacobi.Invariance.configVec`

## Main results

* `Jacobi.Invariance.measurePreserving_configVec`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)

variable {t s : ℕ}

/-- The coordinates at the half-edges. -/
def configVecLinear : Config t s ≃ₗ[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ) where
  toFun c := Sum.elim (fun a => c.2 a.1 a.2) c.1
  invFun x := (fun l => x (Sum.inr l), fun i => (WithLp.equiv 2 _).symm fun k => x (Sum.inl (i, k)))
  map_add' c d := by funext a; rcases a with a | l <;> simp
  map_smul' r c := by funext a; rcases a with a | l <;> simp
  left_inv c := by ext <;> simp
  right_inv x := by funext a; rcases a with a | l <;> simp

/-- The coordinates at the half-edges, continuously. -/
def configVec : Config t s ≃L[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ) :=
  configVecLinear.toContinuousLinearEquiv

theorem configVec_inl (c : Config t s) (i : Fin t) (k : Fin 3) :
    configVec c (Sum.inl (i, k)) = c.2 i k := rfl

theorem configVec_inr (c : Config t s) (l : Fin s) : configVec c (Sum.inr l) = c.1 l := rfl

theorem configVec_configBasis (a : HalfEdge (Fin t) (Fin s)) :
    configVec (configBasis a : Config t s) = Pi.single a 1 := by
  funext b
  rw [Compactification.configBasis_eq]
  rcases a with ⟨i, k⟩ | l <;> rcases b with ⟨j, m⟩ | l' <;>
    simp [configVec_inl, configVec_inr, Pi.single_apply, Prod.ext_iff]
  · rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem measurePreserving_configVec :
    MeasurePreserving (configVec (t := t) (s := s)) := by
  refine ⟨configVec.continuous.measurable, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply configVec.continuous.measurable (MeasurableSet.univ_pi hS)]
  have hpre : configVec ⁻¹' univ.pi S = (univ.pi fun l => S (Sum.inr l)) ×ˢ
      (univ.pi fun i => (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹'
        univ.pi fun k => S (Sum.inl (i, k))) := by
    ext c
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    refine ⟨fun h => ⟨fun l => h (Sum.inr l), fun i k => h (Sum.inl (i, k))⟩, fun h a => ?_⟩
    rcases a with ⟨i, k⟩ | l
    exacts [h.2 i k, h.1 l]
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi,
    Fintype.prod_sum_type, Fintype.prod_prod_type, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun k => hS _).nullMeasurableSet, volume_pi_pi]

theorem measurableEmbedding_configVec :
    MeasurableEmbedding (configVec (t := t) (s := s)) :=
  configVec.toHomeomorph.measurableEmbedding

end Jacobi.Invariance
