/-
The terms of layers of loops on a whole product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.End
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Slab

/-!
# The terms of layers of loops on a product end

The gradients of the functions of the holonomy round the loops of a layer in the slices of a product
end are a perturbation on the four-manifold: on the end the gradient at the connection of the slice,
multiplied by a function of the time which is equal to one far out.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_loopTerm`: the perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  [Fintype G] [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → N} {D K : Set F} {b : Fin 3 → F}
  {k : Fin 3} {r : ℝ} {W : F → ℝ} {ρ : ℝ → ℝ}

/-- **The terms of a layer of loops on a product end** are a perturbation of the four-manifold. -/
theorem IsProductEnd.exists_loopTerm (h : IsProductEnd G f e τ R j)
    (hτ : IsNeckTimeFunction G e τ) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hc : IsLoopCoordinates q f c D b k r) (hW : IsLoopWeight G c D (b k) K W) (a : ℕ →₀ ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : tsupport ρ ⊆ Ioi 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ P : Perturbation (I := I) e q,
      P.IsEndTerm ((hc.loopLayer hf ht' hW).oddTerm ht' a) τ R j ρ ∧ P.support = {x | 0 < τ x} ∧
        ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0 := by
  set χ : ℝ → ℝ := fun t => ρ t * halfCut (t - 3)
  have hχs : tsupport χ ⊆ Ioi 0 := tsupport_mul_subset_left.trans hρ0
  have hχc : HasCompactSupport χ := .intro (isCompact_Icc (a := 0) (b := 5)) fun t ht => by
    rcases le_or_gt t 0 with h0 | h0
    · exact mul_eq_zero_of_left
        (image_eq_zero_of_notMem_tsupport (f := ρ) fun h => (hρ0 h).not_ge h0) _
    · have h5 : 5 < t := not_le.1 fun h => ht ⟨h0.le, h⟩
      exact mul_eq_zero_of_right _ (halfCut_eq_zero (t := t - 3) (by linarith))
  obtain ⟨P, hP, -, hPs, -, hP0⟩ := h.exists_slabTerm he hf ht ht' hc hW a
    (hρ.mul (contDiff_halfCut.comp (contDiff_id.sub contDiff_const))) hχc hχs
  exact h.exists_isEndTerm hτ ht he hP (fun x hx => (hPs hx).1) hP0
    (fun t ht => (congrArg (ρ t * ·) (halfCut_eq_one (t := t - 3) (by linarith))).trans
      (mul_one _)) hρ1

end FurtherProofs.PropertyP
