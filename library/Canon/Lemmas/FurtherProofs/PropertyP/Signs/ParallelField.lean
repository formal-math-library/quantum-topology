/-
Parallel complex structures commute with the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# Parallel complex structures

The commutator of the deformation operator with left multiplication of the form part by a field `s`
of quaternions is given by the covariant derivatives of `s`, for the connection which the
Levi-Civita connection of the metric induces on self-dual forms.  So it vanishes if `s` is parallel.

## Main definitions

* `FurtherProofs.PropertyP.selfDualConnection he k`: this connection, in the direction of the
  field `k`, as an imaginary quaternion.

## Main results

* `FurtherProofs.PropertyP.leftCommutator_eq`: the commutator.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The connection on self-dual two-forms in the direction of the field `k`, for the metric in which
the frame is orthonormal.  The imaginary quaternions stand for self-dual forms, on which the
connection acts by the bracket. -/
def selfDualConnection (he : IsLocalFrameOn I E ∞ e univ) (k : Fin 4) (x : M) : ℍ[ℝ] :=
  let w := selfDual fun i j => frameLeviCivitaCoeff he k i j x / 2
  ⟨0, w 0, w 1, w 2⟩

/-- The commutator of the part of order zero with a left multiplication. -/
theorem deformationPotential_formLeft (he : IsLocalFrameOn I E ∞ e univ) (s : ℍ[ℝ]) (x : M)
    (a : FormSpace) :
    deformationPotential he 0 x (formLeft s a) = formLeft s (deformationPotential he 0 x a) +
      ∑ k, deformationSymbol k (formLeft ⁅selfDualConnection he k x, s⁆ a) := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x := fun i j k => by
    rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  have hc' : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  have h1 : ∀ k (b : FormSpace), deformationSymbol k b = WithLp.toLp 2
      ![b k, (if k = 0 then b 1 else 0) - (if k = 1 then b 0 else 0) +
          ((if k = 2 then b 3 else 0) - if k = 3 then b 2 else 0),
        (if k = 0 then b 2 else 0) - (if k = 2 then b 0 else 0) +
          ((if k = 3 then b 1 else 0) - if k = 1 then b 3 else 0),
        (if k = 0 then b 3 else 0) - (if k = 3 then b 0 else 0) +
          ((if k = 1 then b 2 else 0) - if k = 2 then b 1 else 0)] := fun k b => by
    ext i : 1
    fin_cases i <;> rfl
  have hl : ∀ (k : Fin 4) (v : ℍ[ℝ]), ⁅(0 : Fin 4 → M → ℍ[ℝ]) k x, v⁆ = 0 := fun k v => by
    simp [Ring.lie_def]
  have h2 : ∀ b : FormSpace, deformationPotential he 0 x b = WithLp.toLp 2
      ![∑ k, (∑ j, structureFunction he j k j x) • b k,
        -∑ k, (structureFunction he 0 1 k x + structureFunction he 2 3 k x) • b k,
        -∑ k, (structureFunction he 0 2 k x + structureFunction he 3 1 k x) • b k,
        -∑ k, (structureFunction he 0 3 k x + structureFunction he 1 2 k x) • b k] := fun b => by
    have h3 : ∀ i : Fin 3, deformationPotential he 0 x b i.succ =
        -∑ k, (structureFunction he 0 i.succ k x +
          structureFunction he (i + 1).succ (i + 2).succ k x) • b k := fun i => by
      simp only [deformationPotential_apply_succ, selfDual, hl, add_smul, Finset.sum_add_distrib]
      abel
    ext i : 1
    fin_cases i
    · simp only [Fin.zero_eta, deformationPotential_apply_zero, hl, add_zero]
      rfl
    exacts [h3 0, h3 1, h3 2]
  have h4 : ∀ k, ⁅selfDualConnection he k x, s⁆ = ⟨0,
      2 * ((selfDualConnection he k x).imJ * s.imK - (selfDualConnection he k x).imK * s.imJ),
      2 * ((selfDualConnection he k x).imK * s.imI - (selfDualConnection he k x).imI * s.imK),
      2 * ((selfDualConnection he k x).imI * s.imJ - (selfDualConnection he k x).imJ * s.imI)⟩ :=
    fun k => by
      rw [Ring.lie_def]
      ext <;> simp <;> ring
  have h5 : ∀ k, (selfDualConnection he k x).imI =
    (frameLeviCivitaCoeff he k 0 1 x + frameLeviCivitaCoeff he k 2 3 x) / 2 := fun k =>
      (add_div _ _ _).symm
  have h6 : ∀ k, (selfDualConnection he k x).imJ =
    (frameLeviCivitaCoeff he k 0 2 x + frameLeviCivitaCoeff he k 3 1 x) / 2 := fun k =>
      (add_div _ _ _).symm
  have h7 : ∀ k, (selfDualConnection he k x).imK =
    (frameLeviCivitaCoeff he k 0 3 x + frameLeviCivitaCoeff he k 1 2 x) / 2 := fun k =>
      (add_div _ _ _).symm
  simp only [h2, h1, h4, h5, h6, h7, frameLeviCivitaCoeff]
  ext i : 1
  simp only [Fin.sum_univ_four, hc', hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 2, hc 1 3]
  fin_cases i <;>
  · simp [formLeft]
    module

/-- **The commutator with a complex structure** is given by its covariant derivatives. -/
theorem leftCommutator_eq (he : IsLocalFrameOn I E ∞ e univ) (s : M → ℍ[ℝ]) (x : M) :
    leftCommutator he s x = ∑ k, (deformationSymbol k).comp
      (formLeft (frameDeriv e k s x + ⁅selfDualConnection he k x, s x⁆)) := by
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [leftCommutator, isBoundedLinearMap_formLeft.map_add, ContinuousLinearMap.comp_add,
    Finset.sum_add_distrib, add_apply, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    deformationPotential_formLeft, add_sub_cancel_left]

end FurtherProofs.PropertyP
